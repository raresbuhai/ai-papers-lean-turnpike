module

public import Turnpike.Decode.CertMonos

/-!
# Polynomial-time certificates: the reduction systems

The rows, the generators, the columns, the keys and the matrix of the reduction systems, and the
reductions (`redWith`), all as functions of the lists of monomials (`gensOf`, `colsOf`, `keysOf`,
`sysMatOf`), whose size the certificate of `monos` controls. The algorithm's definitions are these
functions at `monos d s` and `monos d (s + 1)` (`gens_eq`, `cols_eq`, `keys_eq`, `sysMat_eq`,
`red_eq`).
-/

@[expose] public section

open Background

namespace Turnpike.Decode.Impl

open Turing.MultiTapeTM ComputableInPolyTime Turnpike

attribute [local fun_prop] ComputableInPolyTime.rat_add' ComputableInPolyTime.rat_sub'
  ComputableInPolyTime.rat_mul' ComputableInPolyTime.rat_div'
  ComputableInPolyTime.rat_neg' ComputableInPolyTime.rat_ofNat'

/-! ### The functions of the lists of monomials -/

/-- `gens` with the lists of monomials as arguments. -/
def gensOf (d : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) (mons monsD : List (List ℕ)) :
    List (List Term) :=
  (monsD.flatMap fun β ↦ (kG D).map fun k ↦ shiftT β (gRow d D k)) ++
    (mons.flatMap fun β ↦ (candList D).flatMap fun i ↦
      (kF D W).map fun k ↦ shiftT β (mulP i (fRow d D W k)))

/-- `monoCols` with the list of monomials as argument. -/
def monoColsOf (mons : List (List ℕ)) : List (List Term) := mons.map fun β ↦ [((β, []), 1)]

/-- `cols` with the lists of monomials as arguments. -/
def colsOf (d : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) (mons monsD : List (List ℕ)) :
    List (List Term) :=
  monoColsOf mons ++ gensOf d D W mons monsD

/-- `keys` from the monomials of degree at most `s + 1` and the columns. -/
def keysOf (monsD : List (List ℕ)) (cs : List (List Term)) : List Key :=
  dd (monsD.map (fun β ↦ (β, [])) ++ cs.flatMap fun g ↦ g.map Prod.fst)

/-- `sysMat` from the keys and the columns. -/
def sysMatOf (ks : List Key) (cs : List (List Term)) : QMat :=
  ks.map fun κ ↦ cs.map fun g ↦ coefAt g κ

/-- The data of the reduction systems: keys, columns and matrix. -/
abbrev SysData : Type := List Key × List (List Term) × QMat

/-- Its encoding. -/
abbrev encSys : SysData ↪ List Bool := encPair (encList encKey) (encPair encRows encQMat)

/-- The reduction of `t^μ` from the data of the systems, with `N` monomials. -/
def redWith (S : SysData) (N : ℕ) (μ : List ℕ) : QVec :=
  (LinAlg.chart S.1.length S.2.1.length S.2.2
    (S.1.map fun κ ↦ if κ = (μ, []) then 1 else 0)).elim [] fun c ↦ c.1.take N

/-- The data of the reduction systems of the decoder. -/
def sysData (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) : SysData :=
  (keys d s D W, cols d s D W, sysMat d s D W)

theorem gens_eq (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) :
    gens d s D W = gensOf d D W (monos d s) (monos d (s + 1)) := rfl

theorem cols_eq (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) :
    cols d s D W = colsOf d D W (monos d s) (monos d (s + 1)) := rfl

theorem keys_eq (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) :
    keys d s D W = keysOf (monos d (s + 1)) (cols d s D W) := rfl

theorem sysMat_eq (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) :
    sysMat d s D W = sysMatOf (keys d s D W) (cols d s D W) := rfl

theorem red_eq (d s : ℕ) (D : List ℕ) (W : List (List (ℕ × ℚ))) (μ : List ℕ) :
    red d s D W μ = redWith (sysData d s D W) (monos d s).length μ := by
  have : redWith (sysData d s D W) (monos d s).length μ =
      (LinAlg.chart (keys d s D W).length (cols d s D W).length (sysMat d s D W)
        (rhsOf d s D W μ)).elim [] fun c ↦ c.1.take (monos d s).length := rfl
  rw [this, red]
  cases LinAlg.chart (keys d s D W).length (cols d s D W).length (sysMat d s D W)
    (rhsOf d s D W μ) <;> rfl

/-! ### Uncurried certificates -/

theorem gRow_polytime : ComputableInPolyTime (fun p : ℕ × List ℕ × ℕ ↦ gRow p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encD encNat)) encRow := by
  unfold gRow
  fun_prop

set_option maxHeartbeats 400000 in
-- the search through the nested maps and rational operations needs more than the default
theorem fRow_polytime : ComputableInPolyTime
    (fun p : ℕ × List ℕ × List (List (ℕ × ℚ)) × ℕ ↦ fRow p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encUnary (encPair encD (encPair encW encNat))) encRow := by
  unfold fRow
  fun_prop

theorem shiftT_polytime : ComputableInPolyTime (fun p : List ℕ × List Term ↦ shiftT p.1 p.2)
    (encPair encMono encRow) encRow := by
  unfold shiftT
  fun_prop

theorem mulP_polytime : ComputableInPolyTime (fun p : ℕ × List Term ↦ mulP p.1 p.2)
    (encPair encNat encRow) encRow := by
  unfold mulP
  fun_prop

variable {α : Type} {input : α ↪ List Bool}

@[fun_prop]
theorem gRow_polytime' {d k : α → ℕ} {D : α → List ℕ}
    (hd : ComputableInPolyTime d input encUnary)
    (hD : ComputableInPolyTime D input encD)
    (hk : ComputableInPolyTime k input encNat) :
    ComputableInPolyTime (fun x ↦ gRow (d x) (D x) (k x)) input encRow := by
  have h := comp₃ gRow_polytime hd hD hk
  exact h

@[fun_prop]
theorem fRow_polytime' {d k : α → ℕ} {D : α → List ℕ} {W : α → List (List (ℕ × ℚ))}
    (hd : ComputableInPolyTime d input encUnary)
    (hD : ComputableInPolyTime D input encD) (hW : ComputableInPolyTime W input encW)
    (hk : ComputableInPolyTime k input encNat) :
    ComputableInPolyTime (fun x ↦ fRow (d x) (D x) (W x) (k x)) input encRow := by
  have h := comp₄ fRow_polytime hd hD hW hk
  exact h

@[fun_prop]
theorem shiftT_polytime' {β : α → List ℕ} {g : α → List Term}
    (hβ : ComputableInPolyTime β input encMono)
    (hg : ComputableInPolyTime g input encRow) :
    ComputableInPolyTime (fun x ↦ shiftT (β x) (g x)) input encRow := by
  have h := comp₂ shiftT_polytime hβ hg
  exact h

@[fun_prop]
theorem mulP_polytime' {i : α → ℕ} {g : α → List Term}
    (hi : ComputableInPolyTime i input encNat)
    (hg : ComputableInPolyTime g input encRow) :
    ComputableInPolyTime (fun x ↦ mulP (i x) (g x)) input encRow := by
  have h := comp₂ mulP_polytime hi hg
  exact h

/-- The encoding of the arguments of `gensOf` and `colsOf`. -/
abbrev encGensIn : ℕ × List ℕ × List (List (ℕ × ℚ)) × List (List ℕ) × List (List ℕ) ↪ List Bool :=
  encPair encUnary (encPair encD (encPair encW (encPair encMonos encMonos)))

theorem colsOf_polytime : ComputableInPolyTime
    (fun p : ℕ × List ℕ × List (List (ℕ × ℚ)) × List (List ℕ) × List (List ℕ) ↦
      colsOf p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) encGensIn encRows := by
  unfold colsOf gensOf monoColsOf
  fun_prop

theorem keysOf_polytime : ComputableInPolyTime
    (fun p : List (List ℕ) × List (List Term) ↦ keysOf p.1 p.2) (encPair encMonos encRows)
      (encList encKey) := by
  have h : ComputableInPolyTime
      (fun p : List (List ℕ) × List (List Term) ↦ keysOf p.1 p.2) (encPair encMonos encRows)
        (encList encKey) := by
    unfold keysOf dd
    polytime
  exact h

theorem sysMatOf_polytime : ComputableInPolyTime
    (fun p : List Key × List (List Term) ↦ sysMatOf p.1 p.2) (encPair (encList encKey) encRows)
      encQMat := by
  unfold sysMatOf
  fun_prop

theorem chart_polytime' {r c : α → ℕ} {A : α → QMat} {b : α → QVec}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hA : ComputableInPolyTime A input encQMat)
    (hb : ComputableInPolyTime b input encQVec) :
    ComputableInPolyTime (fun x ↦ LinAlg.chart (r x) (c x) (A x) (b x)) input encChart := by
  have h := comp₄ LinAlg.chart_polytime hr hc hA hb
  exact h

theorem redWith_polytime : ComputableInPolyTime (fun p : SysData × ℕ × List ℕ ↦
    redWith p.1 p.2.1 p.2.2) (encPair encSys (encPair encUnary encMono)) encQVec := by
  unfold redWith
  have hS : ComputableInPolyTime (fun p : SysData × ℕ × List ℕ ↦ p.1)
      (encPair encSys (encPair encUnary encMono)) encSys := fst _ _
  have hk : ComputableInPolyTime (fun p : SysData × ℕ × List ℕ ↦ p.1.1)
      (encPair encSys (encPair encUnary encMono)) (encList encKey) := (fst _ _).comp hS
  have hc : ComputableInPolyTime (fun p : SysData × ℕ × List ℕ ↦ p.1.2.1)
      (encPair encSys (encPair encUnary encMono)) encRows := (fst _ _).comp ((snd _ _).comp hS)
  have hA : ComputableInPolyTime (fun p : SysData × ℕ × List ℕ ↦ p.1.2.2)
      (encPair encSys (encPair encUnary encMono)) encQMat := (snd _ _).comp ((snd _ _).comp hS)
  have hN : ComputableInPolyTime (fun p : SysData × ℕ × List ℕ ↦ p.2.1)
      (encPair encSys (encPair encUnary encMono)) encUnary := (fst _ _).comp (snd _ _)
  have hμ : ComputableInPolyTime (fun p : SysData × ℕ × List ℕ ↦ p.2.2)
      (encPair encSys (encPair encUnary encMono)) encMono := (snd _ _).comp (snd _ _)
  have hb : ComputableInPolyTime (fun p : SysData × ℕ × List ℕ ↦
      p.1.1.map fun κ ↦ if κ = (p.2.2, []) then (1 : ℚ) else 0)
      (encPair encSys (encPair encUnary encMono)) encQVec := by
    fun_prop
  have hch := chart_polytime' (length_list _ |>.comp hk) (length_list _ |>.comp hc) hA hb
  have hbody : ComputableInPolyTime (fun q : (SysData × ℕ × List ℕ) × LinAlg.ChartData ↦
      q.2.1.take q.1.2.1) (encPair (encPair encSys (encPair encUnary encMono))
        (encPair encQVec (encPair (encList encQVec) (encList encUnary)))) encQVec := by
    fun_prop
  exact optionElimWithInput hch (const []) hbody

@[fun_prop]
theorem colsOf_polytime' {d : α → ℕ} {D : α → List ℕ} {W : α → List (List (ℕ × ℚ))}
    {mons monsD : α → List (List ℕ)} (hd : ComputableInPolyTime d input encUnary)
    (hD : ComputableInPolyTime D input encD) (hW : ComputableInPolyTime W input encW)
    (hm : ComputableInPolyTime mons input encMonos)
    (hm' : ComputableInPolyTime monsD input encMonos) :
    ComputableInPolyTime (fun x ↦ colsOf (d x) (D x) (W x) (mons x) (monsD x)) input
      encRows := by
  have h := comp₅ colsOf_polytime hd hD hW hm hm'
  exact h

@[fun_prop]
theorem keysOf_polytime' {monsD : α → List (List ℕ)} {cs : α → List (List Term)}
    (hm : ComputableInPolyTime monsD input encMonos)
    (hc : ComputableInPolyTime cs input encRows) :
    ComputableInPolyTime (fun x ↦ keysOf (monsD x) (cs x)) input (encList encKey) := by
  have h := comp₂ keysOf_polytime hm hc
  exact h

@[fun_prop]
theorem sysMatOf_polytime' {ks : α → List Key} {cs : α → List (List Term)}
    (hk : ComputableInPolyTime ks input (encList encKey))
    (hc : ComputableInPolyTime cs input encRows) :
    ComputableInPolyTime (fun x ↦ sysMatOf (ks x) (cs x)) input encQMat := by
  have h := comp₂ sysMatOf_polytime hk hc
  exact h

@[fun_prop]
theorem redWith_polytime' {S : α → SysData} {N : α → ℕ} {μ : α → List ℕ}
    (hS : ComputableInPolyTime S input encSys)
    (hN : ComputableInPolyTime N input encUnary)
    (hμ : ComputableInPolyTime μ input encMono) :
    ComputableInPolyTime (fun x ↦ redWith (S x) (N x) (μ x)) input encQVec := by
  have h := comp₃ redWith_polytime hS hN hμ
  exact h

end Turnpike.Decode.Impl
