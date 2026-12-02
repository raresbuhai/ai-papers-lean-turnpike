module

public import Turnpike.Restrict.PolyAlg

/-!
# Polynomial-time certificates for the lattice step and the rounds

Certificates for the lattice step (`metricGram`, `keep`, `kstar`, `newVec`, `lllBasis`, the
guard `okBasis`) and for one round of the loop (`next`, `result`, `step`), jointly in the input
`(m, T₀, eqs)` and the current basis.
-/

@[expose] public section

open Background

namespace Turnpike.Restrict

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- The input `(m, T₀, eqs)`. -/
abbrev encInput : ℕ × ℕ × MatSys ↪ List Bool := encPair encUnary (encPair encUnary encMatSys)

/-! ### The lattice step -/

theorem metricGram_polytime :
    ComputableInPolyTime (fun p : ℕ × ℚ × ZMat × QMat ↦ metricGram p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encQ (encPair encZMat encQMat))) encQMat := by
  unfold metricGram; fun_prop

@[fun_prop]
theorem metricGram' {m : α → ℕ} {δ : α → ℚ} {D : α → ZMat} {Y : α → QMat}
    (hm : ComputableInPolyTime m input encUnary)
    (hδ : ComputableInPolyTime δ input encQ)
    (hD : ComputableInPolyTime D input encZMat)
    (hY : ComputableInPolyTime Y input encQMat) :
    ComputableInPolyTime (fun x ↦ metricGram (m x) (δ x) (D x) (Y x)) input encQMat := by
  have h := metricGram_polytime.comp (hm.prod (hδ.prod (hD.prod hY))); exact h

theorem keep_polytime :
    ComputableInPolyTime (fun p : (ℕ × QVec × ℚ) × ℕ ↦ keep p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair encQVec encQ)) encUnary) encBool := by
  unfold keep; fun_prop

@[fun_prop]
theorem keep' {d : α → ℕ} {g : α → QVec} {R : α → ℚ} {j : α → ℕ}
    (hd : ComputableInPolyTime d input encUnary)
    (hg : ComputableInPolyTime g input encQVec)
    (hR : ComputableInPolyTime R input encQ)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x ↦ keep (d x) (g x) (R x) (j x)) input encBool := by
  have h := keep_polytime.comp ((hd.prod (hg.prod hR)).prod hj); exact h

theorem kstar_polytime :
    ComputableInPolyTime (fun p : ℕ × QVec × ℚ ↦ kstar p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encQVec encQ)) encUnary := by
  unfold kstar; fun_prop

@[fun_prop]
theorem kstar' {d : α → ℕ} {g : α → QVec} {R : α → ℚ}
    (hd : ComputableInPolyTime d input encUnary)
    (hg : ComputableInPolyTime g input encQVec)
    (hR : ComputableInPolyTime R input encQ) :
    ComputableInPolyTime (fun x ↦ kstar (d x) (g x) (R x)) input encUnary := by
  have h := kstar_polytime.comp (hd.prod (hg.prod hR)); exact h

theorem newVec_polytime :
    ComputableInPolyTime (fun p : ℕ × ZMat × ZMat × ℕ ↦ newVec p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encZMat (encPair encZMat encUnary))) (encList encIntBin) := by
  unfold newVec; fun_prop

@[fun_prop]
theorem newVec' {m : α → ℕ} {D T : α → ZMat} {j : α → ℕ}
    (hm : ComputableInPolyTime m input encUnary)
    (hD : ComputableInPolyTime D input encZMat)
    (hT : ComputableInPolyTime T input encZMat)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x ↦ newVec (m x) (D x) (T x) (j x)) input
      (encList encIntBin) := by
  have h := newVec_polytime.comp (hm.prod (hD.prod (hT.prod hj))); exact h

theorem lllBasis_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ZMat × QMat ↦ lllBasis p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encZMat encQMat))) encZMat := by
  unfold lllBasis lllBasisOf; fun_prop

@[fun_prop]
theorem lllBasis' {m T : α → ℕ} {D : α → ZMat} {Y : α → QMat}
    (hm : ComputableInPolyTime m input encUnary)
    (hT : ComputableInPolyTime T input encUnary)
    (hD : ComputableInPolyTime D input encZMat)
    (hY : ComputableInPolyTime Y input encQMat) :
    ComputableInPolyTime (fun x ↦ lllBasis (m x) (T x) (D x) (Y x)) input encZMat := by
  have h := lllBasis_polytime.comp (hm.prod (hT.prod (hD.prod hY))); exact h

theorem okBasis_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ZMat ↦ okBasis p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encZMat)) encBool := by
  unfold okBasis; fun_prop

@[fun_prop]
theorem okBasis' {m T : α → ℕ} {D : α → ZMat}
    (hm : ComputableInPolyTime m input encUnary)
    (hT : ComputableInPolyTime T input encUnary)
    (hD : ComputableInPolyTime D input encZMat) :
    ComputableInPolyTime (fun x ↦ okBasis (m x) (T x) (D x)) input encBool := by
  have h := okBasis_polytime.comp (hm.prod (hT.prod hD)); exact h

theorem guardB_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ZMat ↦ guardB p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary encZMat)) (encOption encZMat) := by
  unfold guardB; fun_prop

@[fun_prop]
theorem guardB' {m T : α → ℕ} {D : α → ZMat}
    (hm : ComputableInPolyTime m input encUnary)
    (hT : ComputableInPolyTime T input encUnary)
    (hD : ComputableInPolyTime D input encZMat) :
    ComputableInPolyTime (fun x ↦ guardB (m x) (T x) (D x)) input (encOption encZMat) := by
  have h := guardB_polytime.comp (hm.prod (hT.prod hD)); exact h

/-! ### Rounds -/

/-- `Option.map` of a function that may read the input. -/
@[fun_prop]
theorem optionMap' {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {o : α → Option β} {f : α → β → γ} (ho : ComputableInPolyTime o input (encOption encB))
    (hf : ComputableInPolyTime (fun p : α × β ↦ f p.1 p.2) (encPair input encB) encC) :
    ComputableInPolyTime (fun x ↦ (o x).map (f x)) input (encOption encC) := by
  have h := optionElimWithInput (fallback := fun _ ↦ (none : Option γ))
    (body := fun x b ↦ some (f x b)) ho (const none) ((optionSome encC).comp hf)
  have heq : (fun x ↦ (o x).map (f x)) = fun x ↦ (o x).elim none fun b ↦ some (f x b) := by
    funext x; cases o x <;> rfl
  rw [heq]; exact h

theorem dualNext_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ZMat × QMat × LinAlg.ChartData ↦
      dualNext p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encZMat (encPair encQMat encChart))))
      (encOption encZMat) := by
  unfold dualNext; fun_prop

@[fun_prop]
theorem dualNext' {m T : α → ℕ} {D : α → ZMat} {P : α → QMat} {ch : α → LinAlg.ChartData}
    (hm : ComputableInPolyTime m input encUnary)
    (hT : ComputableInPolyTime T input encUnary)
    (hD : ComputableInPolyTime D input encZMat)
    (hP : ComputableInPolyTime P input encQMat)
    (hch : ComputableInPolyTime ch input encChart) :
    ComputableInPolyTime (fun x ↦ dualNext (m x) (T x) (D x) (P x) (ch x)) input
      (encOption encZMat) := by
  have h := dualNext_polytime.comp (hm.prod (hT.prod (hD.prod (hP.prod hch)))); exact h

theorem next_polytime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × MatSys) × ZMat ↦
      next p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair encInput encZMat) (encOption encZMat) := by
  unfold next nextWith; fun_prop

theorem result_polytime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × MatSys) × ZMat ↦
      result p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair encInput encZMat)
      (encOption (encPair encZMat encQMat)) := by
  unfold result resultWith; fun_prop

theorem step_polytime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × MatSys) × ZMat ↦
      step p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair encInput encZMat) encZMat := by
  unfold step
  have h := optionGetDWithInput next_polytime (snd encInput encZMat)
  exact h

theorem idBasis_polytime : ComputableInPolyTime idBasis encUnary encZMat := by
  unfold idBasis; fun_prop

end Turnpike.Restrict
