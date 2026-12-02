module

public import Turnpike.Decode.CertRows

/-!
# Polynomial-time certificates: the multiplication matrix and its characteristic polynomial

The columns of multiplication by the coordinates (`tcolWith`, `colsDataWith`), the packing
(`lamCoef`, `lam0`, `base`), the matrix (`mMatOf`), the values of the characteristic polynomial
(determinants, `charVals`) and its coefficients (`charCoefs`, by a chart of the Vandermonde system).
-/

@[expose] public section

open Background

namespace Turnpike.Decode.Impl

open Turing.MultiTapeTM ComputableInPolyTime Turnpike

attribute [local fun_prop] ComputableInPolyTime.rat_add' ComputableInPolyTime.rat_sub'
  ComputableInPolyTime.rat_mul' ComputableInPolyTime.rat_div'
  ComputableInPolyTime.rat_neg' ComputableInPolyTime.rat_ofNat'
  ComputableInPolyTime.rat_ofUnary' ComputableInPolyTime.rat_pow'
  ComputableInPolyTime.rat_sum'

/-! ### The functions of the lists of monomials -/

/-- `tcol` from the monomials and the data of the systems. -/
def tcolWith (mons : List (List ℕ)) (d : ℕ) (S : SysData) (β : List ℕ) (l : ℕ) : QVec :=
  if incr d β l ∈ mons then mons.map fun β' ↦ if β' = incr d β l then 1 else 0
  else redWith S mons.length (incr d β l)

/-- `colsData` from the monomials and the data of the systems. -/
def colsDataWith (mons : List (List ℕ)) (d : ℕ) (S : SysData) : List (List QVec) :=
  mons.map fun β ↦ (List.range d).map (tcolWith mons d S β)

theorem tcol_eq (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) (β : List ℕ) (l : ℕ) :
    tcol d s D W β l = tcolWith (monos d s) d (sysData d s D W) β l := by
  rw [tcol, tcolWith, red_eq]

theorem colsData_eq (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) :
    colsData d s D W = colsDataWith (monos d s) d (sysData d s D W) := by
  rw [colsData, colsDataWith]
  refine List.map_congr_left fun β _ ↦ List.map_congr_left fun l _ ↦ tcol_eq _ _ _ _ _ _

theorem mMat_eq (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) :
    mMat d s D W = mMatOf (monos d s).length d (lam0 D W) ((List.range d).map (lamCoef D W))
      (colsDataWith (monos d s) d (sysData d s D W)) := by
  rw [mMat, colsData_eq]

theorem charCoefs_eq (N : ℕ) (M : QMat) :
    charCoefs N M = (LinAlg.chart (N + 1) (N + 1) (vand N) (charVals N M)).elim [] fun c ↦ c.1 := by
  rw [charCoefs]
  cases LinAlg.chart (N + 1) (N + 1) (vand N) (charVals N M) <;> rfl

/-! ### Uncurried certificates -/

theorem tcolWith_polytime : ComputableInPolyTime
    (fun p : List (List ℕ) × ℕ × SysData × List ℕ × ℕ ↦
      tcolWith p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (encPair encMonos (encPair encUnary (encPair encSys (encPair encMono encUnary)))) encQVec := by
  unfold tcolWith
  fun_prop

theorem colsDataWith_polytime : ComputableInPolyTime
    (fun p : List (List ℕ) × ℕ × SysData ↦ colsDataWith p.1 p.2.1 p.2.2)
    (encPair encMonos (encPair encUnary encSys)) (encList (encList encQVec)) := by
  have h := tcolWith_polytime
  unfold colsDataWith
  fun_prop

theorem hBound_polytime : ComputableInPolyTime hBound encD encNat := by
  unfold hBound
  have h1 := Setup.numPoints_bin_polytime
  have h2 : ComputableInPolyTime (fun D : List ℕ ↦ D.length) encD encNat :=
    (ComputableInPolyTime.length_list_binary encNat)
  fun_prop

@[fun_prop]
theorem hBound_polytime' {α : Type} {input : α ↪ List Bool} {D : α → List ℕ}
    (hD : ComputableInPolyTime D input encD) :
    ComputableInPolyTime (fun x ↦ hBound (D x)) input encNat := by
  have h := comp₁ hBound_polytime hD
  exact h

theorem base_polytime : ComputableInPolyTime base encD encNat := by
  unfold base
  fun_prop

@[fun_prop]
theorem base_polytime' {α : Type} {input : α ↪ List Bool} {D : α → List ℕ}
    (hD : ComputableInPolyTime D input encD) :
    ComputableInPolyTime (fun x ↦ base (D x)) input encNat := by
  have h := comp₁ base_polytime hD
  exact h

theorem lamCoef_polytime : ComputableInPolyTime
    (fun p : List ℕ × List (List (ℕ × ℚ)) × ℕ ↦ lamCoef p.1 p.2.1 p.2.2)
    (encPair encD (encPair encW encUnary)) encQ := by
  unfold lamCoef
  fun_prop

theorem lam0_polytime : ComputableInPolyTime
    (fun p : List ℕ × List (List (ℕ × ℚ)) ↦ lam0 p.1 p.2) (encPair encD encW) encQ := by
  unfold lam0
  fun_prop

set_option maxHeartbeats 800000 in
-- the search through the nested maps and lookups needs more than the default
theorem mMatOf_polytime : ComputableInPolyTime
    (fun p : ℕ × ℕ × ℚ × QVec × List (List QVec) ↦ mMatOf p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encQ (encPair encQVec
      (encList (encList encQVec)))))) encQMat := by
  unfold mMatOf
  fun_prop

theorem shiftMat_polytime : ComputableInPolyTime
    (fun p : ℕ × QMat × ℚ ↦ shiftMat p.1 p.2.1 p.2.2) (encPair encUnary (encPair encQMat encQ))
      encQMat := by
  unfold shiftMat
  fun_prop

theorem charVals_polytime : ComputableInPolyTime
    (fun p : ℕ × QMat ↦ charVals p.1 p.2) (encPair encUnary encQMat) encQVec := by
  unfold charVals
  have hdet := LinAlg.det_polytime
  have hsh := shiftMat_polytime
  have hN : ComputableInPolyTime (fun q : (ℕ × QMat) × ℕ ↦ q.1.1)
      (encPair (encPair encUnary encQMat) encUnary) encUnary := (fst _ _).comp (fst _ _)
  have hM : ComputableInPolyTime (fun q : (ℕ × QMat) × ℕ ↦ q.1.2)
      (encPair (encPair encUnary encQMat) encUnary) encQMat := (snd _ _).comp (fst _ _)
  have hk : ComputableInPolyTime (fun q : (ℕ × QMat) × ℕ ↦ ((q.2 : ℕ) : ℚ))
      (encPair (encPair encUnary encQMat) encUnary) encQ := rat_ofUnary.comp (snd _ _)
  have hs := comp₃ hsh hN hM hk
  have hd := comp₂ hdet hN hs
  have hr : ComputableInPolyTime (fun p : ℕ × QMat ↦ List.range (p.1 + 1))
      (encPair encUnary encQMat) (encList encUnary) := by
    fun_prop
  exact mapWithInput hr hd

theorem vand_polytime : ComputableInPolyTime vand encUnary encQMat := by
  unfold vand
  fun_prop

theorem charCoefs_polytime : ComputableInPolyTime
    (fun p : ℕ × QMat ↦ charCoefs p.1 p.2) (encPair encUnary encQMat) encQVec := by
  rw [show (fun p : ℕ × QMat ↦ charCoefs p.1 p.2) = fun p ↦
    (LinAlg.chart (p.1 + 1) (p.1 + 1) (vand p.1) (charVals p.1 p.2)).elim [] fun c ↦ c.1 from
    funext fun p ↦ charCoefs_eq p.1 p.2]
  have hN : ComputableInPolyTime (fun p : ℕ × QMat ↦ p.1 + 1) (encPair encUnary encQMat)
      encUnary := by fun_prop
  have hv := comp₁ vand_polytime (fst encUnary encQMat)
  have hc := charVals_polytime
  have hch := chart_polytime' hN hN hv hc
  have hbody : ComputableInPolyTime (fun q : (ℕ × QMat) × LinAlg.ChartData ↦ q.2.1)
      (encPair (encPair encUnary encQMat)
        (encPair encQVec (encPair (encList encQVec) (encList encUnary)))) encQVec := by
    fun_prop
  exact optionElimWithInput hch (const []) hbody

end Turnpike.Decode.Impl
