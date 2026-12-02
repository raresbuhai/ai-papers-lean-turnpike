module

public import Turnpike.Decode.CertMat

/-!
# Polynomial-time certificate of the decoder

The decoding of the candidates (`digitsOf`, `bOf`, the system for the sites `pSys`, `pRhs`, and
`sitesFrom`), and the assembly (`decode_polytime_aux`, restated as `decode_polytime` in
`Turnpike/Decode/Main.lean`): on the input `(D, W)`, the decoder computes
`d = min |W| (sBound D)`, the monomials of degree at most `sBound D` and `sBound D + 1` in `d`
coordinates (polynomially many, `polyBounded_monos`), the data of the reduction systems, the
multiplication matrix, its characteristic polynomial, the integer roots (`intRoots`) and the
decoded site lists. Each step is a polynomial-time function of the previous ones.
-/

@[expose] public section

open Background

namespace Turnpike.Decode.Impl

open Turing.MultiTapeTM ComputableInPolyTime Turnpike

attribute [local fun_prop] ComputableInPolyTime.rat_add' ComputableInPolyTime.rat_sub'
  ComputableInPolyTime.rat_mul' ComputableInPolyTime.rat_div'
  ComputableInPolyTime.rat_neg' ComputableInPolyTime.rat_ofNat'
  ComputableInPolyTime.rat_ofUnary' ComputableInPolyTime.rat_pow'
  ComputableInPolyTime.rat_sum' ComputableInPolyTime.rat_floor'

/-! ### The candidates -/

/-- The site list decoded from a root, as a list with at most one entry. -/
def decodeList (D : List ℕ) (W : List (List (ℕ × ℚ))) (r : ℕ) : List (List ℕ) :=
  (LinAlg.chart ((kF D W).length + 1) (candList D).length (pSys D W (bOf D W r))
    (pRhs D W)).elim [] fun c ↦ [sitesFrom D c.1]

theorem filterMap_decodeRoot (D : List ℕ) (W : List (List (ℕ × ℚ))) (l : List ℕ) :
    l.filterMap (decodeRoot D W) = l.flatMap (decodeList D W) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    rw [List.filterMap_cons, List.flatMap_cons, ← ih, decodeRoot, decodeList]
    cases LinAlg.chart ((kF D W).length + 1) (candList D).length (pSys D W (bOf D W r))
      (pRhs D W) <;> rfl

theorem digitsOf_polytime : ComputableInPolyTime
    (fun p : List ℕ × List (List (ℕ × ℚ)) × ℕ ↦ digitsOf p.1 p.2.1 p.2.2)
    (encPair encD (encPair encW encNat)) encQVec := by
  unfold digitsOf
  have hD : ComputableInPolyTime (fun q : (List ℕ × List (List (ℕ × ℚ)) × ℕ) × ℕ ↦ q.1.1)
      (encPair (encPair encD (encPair encW encNat)) encUnary) encD := (fst _ _).comp (fst _ _)
  have hr : ComputableInPolyTime (fun q : (List ℕ × List (List (ℕ × ℚ)) × ℕ) × ℕ ↦ q.1.2.2)
      (encPair (encPair encD (encPair encW encNat)) encUnary) encNat :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hi : ComputableInPolyTime (fun q : (List ℕ × List (List (ℕ × ℚ)) × ℕ) × ℕ ↦ q.2)
      (encPair (encPair encD (encPair encW encNat)) encUnary) encUnary := snd _ _
  have hb := base_polytime' hD
  have hpow := binary_pow' hb hi
  have hdig := binary_mod' (binary_div' hr hpow) hb
  have hH := rat_ofNat' (hBound_polytime' hD)
  have hf := rat_sub' (rat_ofNat' hdig) hH
  have hlist : ComputableInPolyTime (fun p : List ℕ × List (List (ℕ × ℚ)) × ℕ ↦
      List.range (wExps p.2.1).length) (encPair encD (encPair encW encNat)) (encList encUnary) := by
    fun_prop
  exact mapWithInput hlist hf

theorem bOf_polytime : ComputableInPolyTime
    (fun p : List ℕ × List (List (ℕ × ℚ)) × ℕ ↦ bOf p.1 p.2.1 p.2.2)
    (encPair encD (encPair encW encNat)) encSp := by
  unfold bOf
  have h := digitsOf_polytime
  have hz := zip encNat encQ
  fun_prop

theorem pRow_polytime : ComputableInPolyTime
    (fun p : List ℕ × List (ℕ × ℚ) × ℕ ↦ pRow p.1 p.2.1 p.2.2)
    (encPair encD (encPair encSp encNat)) encQVec := by
  unfold pRow
  have hD : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℚ) × ℕ) × ℕ ↦ q.1.1)
      (encPair (encPair encD (encPair encSp encNat)) encNat) encD := (fst _ _).comp (fst _ _)
  have hb : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℚ) × ℕ) × ℕ ↦ q.1.2.1)
      (encPair (encPair encD (encPair encSp encNat)) encNat) encSp :=
    (fst _ _).comp ((snd _ _).comp (fst _ _))
  have hk : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℚ) × ℕ) × ℕ ↦ q.1.2.2)
      (encPair (encPair encD (encPair encSp encNat)) encNat) encNat :=
    (snd _ _).comp ((snd _ _).comp (fst _ _))
  have hj : ComputableInPolyTime (fun q : (List ℕ × List (ℕ × ℚ) × ℕ) × ℕ ↦ q.2)
      (encPair (encPair encD (encPair encSp encNat)) encNat) encNat := snd _ _
  have hkj := binary_sub' hk hj
  have h2 : ComputableInPolyTime (fun _ : (List ℕ × List (ℕ × ℚ) × ℕ) × ℕ ↦ (2 : ℚ))
      (encPair (encPair encD (encPair encSp encNat)) encNat) encQ := const _
  have he := rat_sub' (rat_mul' (rat_sub' (rat_ofNat' hj) (rat_div' (rat_ofNat' hkj) h2))
    (hCoef_polytime' hD hkj)) (rat_div' (sparseCoeff_polytime' hb hkj) h2)
  have hf := ite_decide (binary_le' hj hk) he (const 0)
  have hlist : ComputableInPolyTime (fun p : List ℕ × List (ℕ × ℚ) × ℕ ↦ candList p.1)
      (encPair encD (encPair encSp encNat)) (encList encNat) := by
    fun_prop
  exact mapWithInput hlist hf

theorem pSys_polytime : ComputableInPolyTime
    (fun p : List ℕ × List (List (ℕ × ℚ)) × List (ℕ × ℚ) ↦ pSys p.1 p.2.1 p.2.2)
    (encPair encD (encPair encW encSp)) encQMat := by
  unfold pSys
  have h := pRow_polytime
  fun_prop

theorem pRhs_polytime : ComputableInPolyTime
    (fun p : List ℕ × List (List (ℕ × ℚ)) ↦ pRhs p.1 p.2) (encPair encD encW) encQVec := by
  unfold pRhs
  fun_prop

theorem sitesFrom_polytime : ComputableInPolyTime
    (fun p : List ℕ × QVec ↦ sitesFrom p.1 p.2) (encPair encD encQVec) (encList encNat) := by
  unfold sitesFrom
  have hmin := ComputableInPolyTime.binary_min_unary
  have hz := zip encNat encQ
  have hcount : ComputableInPolyTime (fun q : (List ℕ × QVec) × (ℕ × ℚ) ↦
      min ⌊q.2.2⌋.toNat (numPoints q.1.1))
      (encPair (encPair encD encQVec) (encPair encNat encQ)) encUnary := by
    have h1 : ComputableInPolyTime (fun q : (List ℕ × QVec) × (ℕ × ℚ) ↦
        numPoints q.1.1) (encPair (encPair encD encQVec) (encPair encNat encQ)) encUnary := by
      fun_prop
    have h2 : ComputableInPolyTime (fun q : (List ℕ × QVec) × (ℕ × ℚ) ↦
        ⌊q.2.2⌋.toNat) (encPair (encPair encD encQVec) (encPair encNat encQ)) encNat := by
      have := ComputableInPolyTime.intBin_toNat
      fun_prop
    have h := comp₂ hmin h1 h2
    simpa only [min_comm] using h
  have hval : ComputableInPolyTime (fun q : (List ℕ × QVec) × (ℕ × ℚ) ↦ q.2.1)
      (encPair (encPair encD encQVec) (encPair encNat encQ)) encNat := (fst _ _).comp (snd _ _)
  have hrep := replicate hcount hval
  have hlist : ComputableInPolyTime (fun p : List ℕ × QVec ↦ (candList p.1).zip p.2)
      (encPair encD encQVec) (encList (encPair encNat encQ)) := by
    fun_prop
  exact flatMapWithInput hlist hrep

theorem decodeList_polytime : ComputableInPolyTime
    (fun p : List ℕ × List (List (ℕ × ℚ)) × ℕ ↦ decodeList p.1 p.2.1 p.2.2)
    (encPair encD (encPair encW encNat)) (encList (encList encNat)) := by
  unfold decodeList
  have hD : ComputableInPolyTime (fun p : List ℕ × List (List (ℕ × ℚ)) × ℕ ↦ p.1)
      (encPair encD (encPair encW encNat)) encD := fst _ _
  have hW : ComputableInPolyTime (fun p : List ℕ × List (List (ℕ × ℚ)) × ℕ ↦ p.2.1)
      (encPair encD (encPair encW encNat)) encW := (fst _ _).comp (snd _ _)
  have hr : ComputableInPolyTime (fun p : List ℕ × List (List (ℕ × ℚ)) × ℕ ↦ p.2.2)
      (encPair encD (encPair encW encNat)) encNat := (snd _ _).comp (snd _ _)
  have hb := comp₃ bOf_polytime hD hW hr
  have hA := comp₃ pSys_polytime hD hW hb
  have hrhs := comp₂ pRhs_polytime hD hW
  have hrows : ComputableInPolyTime (fun p : List ℕ × List (List (ℕ × ℚ)) × ℕ ↦
      (kF p.1 p.2.1).length + 1) (encPair encD (encPair encW encNat)) encUnary := by
    fun_prop
  have hcols : ComputableInPolyTime (fun p : List ℕ × List (List (ℕ × ℚ)) × ℕ ↦
      (candList p.1).length) (encPair encD (encPair encW encNat)) encUnary := by
    fun_prop
  have hch := chart_polytime' hrows hcols hA hrhs
  have hs := sitesFrom_polytime
  have hbody : ComputableInPolyTime
      (fun q : (List ℕ × List (List (ℕ × ℚ)) × ℕ) × LinAlg.ChartData ↦ [sitesFrom q.1.1 q.2.1])
      (encPair (encPair encD (encPair encW encNat))
        (encPair encQVec (encPair (encList encQVec) (encList encUnary))))
        (encList (encList encNat)) := by
    fun_prop
  exact optionElimWithInput hch (const []) hbody

/-! ### The assembly -/

section Assembly

variable (x : List ℕ × List (List (ℕ × ℚ)))

/-- The monomials of degree at most `sBound D`. -/
def monsX : List (List ℕ) := monos (dim x.1 x.2) (sBound x.1)

/-- The monomials of degree at most `sBound D + 1`. -/
def monsDX : List (List ℕ) := monos (dim x.1 x.2) (sBound x.1 + 1)

/-- The columns. -/
def colsX : List (List Term) := colsOf (dim x.1 x.2) x.1 x.2 (monsX x) (monsDX x)

/-- The keys. -/
def keysX : List Key := keysOf (monsDX x) (colsX x)

/-- The data of the reduction systems. -/
def sdX : SysData := (keysX x, colsX x, sysMatOf (keysX x) (colsX x))

/-- The coefficients of `λ`. -/
def lcX : QVec := (List.range (dim x.1 x.2)).map (lamCoef x.1 x.2)

/-- The multiplication matrix. -/
def mX : QMat :=
  mMatOf (monsX x).length (dim x.1 x.2) (lam0 x.1 x.2) (lcX x)
    (colsDataWith (monsX x) (dim x.1 x.2) (sdX x))

/-- The integer roots. -/
noncomputable def rootsX : List ℕ :=
  intRoots (charCoefs (monsX x).length (mX x)) (base x.1 ^ (wExps x.2).length)

/-- The decoder after the cap test, as a composition of certified steps. -/
noncomputable def coreOf : List (List ℕ) := (rootsX x).flatMap (decodeList x.1 x.2)

theorem core_eq : core (dim x.1 x.2) (sBound x.1) x.1 x.2 = coreOf x := by
  rw [core, coreOf, filterMap_decodeRoot, mMat_eq]
  rfl

end Assembly

theorem fst_polytime : ComputableInPolyTime (fun x : List ℕ × List (List (ℕ × ℚ)) ↦ x.1) encIn
    encD := fst _ _

theorem snd_polytime : ComputableInPolyTime (fun x : List ℕ × List (List (ℕ × ℚ)) ↦ x.2) encIn
    encW := snd _ _

theorem dim_polytime : ComputableInPolyTime (fun x : List ℕ × List (List (ℕ × ℚ)) ↦
    dim x.1 x.2) encIn encUnary := by
  unfold dim
  have := length_list encSp
  have := fst_polytime
  have := snd_polytime
  fun_prop

theorem monsX_polytime : ComputableInPolyTime monsX encIn encMonos := by
  have h := monos_polytime' dim_polytime (sBound_polytime' fst_polytime)
    (by simpa only [Nat.add_zero] using polyBounded_monos 0 (by norm_num))
  exact h

theorem monsDX_polytime : ComputableInPolyTime monsDX encIn encMonos := by
  have hs1 : ComputableInPolyTime (fun x : List ℕ × List (List (ℕ × ℚ)) ↦ sBound x.1 + 1)
      encIn encUnary := by
    have := sBound_polytime' fst_polytime
    fun_prop
  have h := monos_polytime' dim_polytime hs1 (polyBounded_monos 1 le_rfl)
  exact h

theorem colsX_polytime : ComputableInPolyTime colsX encIn encRows := by
  have h := colsOf_polytime' dim_polytime fst_polytime snd_polytime monsX_polytime monsDX_polytime
  exact h

theorem keysX_polytime : ComputableInPolyTime keysX encIn (encList encKey) := by
  have h := keysOf_polytime' monsDX_polytime colsX_polytime
  exact h

theorem sdX_polytime : ComputableInPolyTime sdX encIn encSys := by
  have h := keysX_polytime.prod
    (colsX_polytime.prod (sysMatOf_polytime' keysX_polytime colsX_polytime))
  exact h

/-- Mapping a function of the input over a list, for an abstract function (instantiating it later
avoids unfolding it during the elaboration of the composition). -/
theorem map_input_polytime {β : Type} {encB : β ↪ List Bool}
    {f : List ℕ → List (List (ℕ × ℚ)) → ℕ → β} {L : List ℕ × List (List (ℕ × ℚ)) → List ℕ}
    {encE : ℕ ↪ List Bool}
    (hL : ComputableInPolyTime L encIn (encList encE))
    (hf : ComputableInPolyTime (fun q : (List ℕ × List (List (ℕ × ℚ))) × ℕ ↦
      f q.1.1 q.1.2 q.2) (encPair encIn encE) encB) :
    ComputableInPolyTime (fun x ↦ (L x).map (f x.1 x.2)) encIn (encList encB) := by
  have h := mapWithInput (f := fun x l ↦ f x.1 x.2 l) hL hf
  exact h

/-- Concatenating lists computed from the input and the entries, for an abstract function. -/
theorem flatMap_input_polytime {β : Type} {encB : β ↪ List Bool}
    {f : List ℕ → List (List (ℕ × ℚ)) → ℕ → List β} {L : List ℕ × List (List (ℕ × ℚ)) → List ℕ}
    {encE : ℕ ↪ List Bool}
    (hL : ComputableInPolyTime L encIn (encList encE))
    (hf : ComputableInPolyTime (fun q : (List ℕ × List (List (ℕ × ℚ))) × ℕ ↦
      f q.1.1 q.1.2 q.2) (encPair encIn encE) (encList encB)) :
    ComputableInPolyTime (fun x ↦ (L x).flatMap (f x.1 x.2)) encIn (encList encB) := by
  have h := flatMapWithInput (f := fun x l ↦ f x.1 x.2 l) hL hf
  exact h

theorem lcX_polytime : ComputableInPolyTime lcX encIn encQVec := by
  have pD : ComputableInPolyTime (fun q : (List ℕ × List (List (ℕ × ℚ))) × ℕ ↦ q.1.1)
      (encPair encIn encUnary) encD := (fst encD encW).comp (fst encIn encUnary)
  have pW : ComputableInPolyTime (fun q : (List ℕ × List (List (ℕ × ℚ))) × ℕ ↦ q.1.2)
      (encPair encIn encUnary) encW := (snd encD encW).comp (fst encIn encUnary)
  have h1 := comp₃ lamCoef_polytime pD pW (snd encIn encUnary)
  have h := map_input_polytime (f := lamCoef) (range.comp dim_polytime) h1
  exact h

theorem mX_polytime : ComputableInPolyTime mX encIn encQMat := by
  have hN := comp₁ (length_list encMono) monsX_polytime
  have hcd := comp₃ colsDataWith_polytime monsX_polytime dim_polytime sdX_polytime
  have h := comp₅ mMatOf_polytime hN dim_polytime (comp₂ lam0_polytime fst_polytime snd_polytime)
    lcX_polytime hcd
  exact h

theorem rootsX_polytime : ComputableInPolyTime rootsX encIn (encList encNat) := by
  have hN := comp₁ (length_list encMono) monsX_polytime
  have hco := comp₂ charCoefs_polytime hN mX_polytime
  have hΛ : ComputableInPolyTime (fun x : List ℕ × List (List (ℕ × ℚ)) ↦
      base x.1 ^ (wExps x.2).length) encIn encNat := by
    have := fst_polytime
    have := snd_polytime
    fun_prop
  have h := comp₂ intRoots_polytime hco hΛ
  exact h

theorem coreOf_polytime : ComputableInPolyTime coreOf encIn (encList (encList encNat)) := by
  have pD : ComputableInPolyTime (fun q : (List ℕ × List (List (ℕ × ℚ))) × ℕ ↦ q.1.1)
      (encPair encIn encNat) encD := (fst encD encW).comp (fst encIn encNat)
  have pW : ComputableInPolyTime (fun q : (List ℕ × List (List (ℕ × ℚ))) × ℕ ↦ q.1.2)
      (encPair encIn encNat) encW := (snd encD encW).comp (fst encIn encNat)
  have hdec := comp₃ decodeList_polytime pD pW (snd encIn encNat)
  have h := flatMap_input_polytime (f := decodeList) rootsX_polytime hdec
  exact h

/-- **The decoder runs in polynomial time.** -/
theorem decode_polytime_aux :
    ComputableInPolyTime (fun p : List ℕ × List (List (ℕ × ℚ)) ↦ decode p.1 p.2)
      (encPair (encList encNat) (encList (encList (encPair encNat encQ))))
      (encList (encList encNat)) := by
  have hc := coreOf_polytime
  have htest : ComputableInPolyTime (fun x : List ℕ × List (List (ℕ × ℚ)) ↦
      decide (x.2.length ≤ sBound x.1)) encIn encBool := by
    have := length_list encSp
    fun_prop
  have h := ite' htest hc (const [])
  refine h.of_enc_eq fun x ↦ congrArg _ ?_
  by_cases hx : x.2.length ≤ sBound x.1
  · simp [decode, hx, core_eq]
  · simp [decode, hx]

end Turnpike.Decode.Impl
