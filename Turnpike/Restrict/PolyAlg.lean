module

public import Turnpike.Restrict.PolyOps

/-!
# Polynomial-time certificates for the parts of the algorithm

Certificates for every function of `Turnpike/Restrict/Algorithm.lean` except the loop, each
as an uncurried certificate and a `fun_prop` composition rule. They are compositional: `fun_prop`
over the list helpers (`Turnpike/Restrict/PolyOps.lean`), the rational arithmetic of
`Background/Arith/API.lean`, and the interfaces `LinAlg.chart`, `LinAlg.psdTest`, `LLL.lll`; the two
ellipsoid searches use `Ellipsoid.ellipsoid_polytime`, whose oracles are certified jointly in the
instance and the query.
-/

@[expose] public section

open Background

namespace Turnpike.Restrict

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- Affine charts. -/
abbrev encChart : LinAlg.ChartData ↪ List Bool :=
  encPair encQVec (encPair (encList encQVec) (encList encUnary))

/-- Sparse matrix equations. -/
abbrev encMatEq : MatEq ↪ List Bool :=
  encPair (encList (encPair (encPair encUnary encUnary) encQ)) encQ

/-- Rows with right-hand sides. -/
abbrev encRows : List (QVec × ℚ) ↪ List Bool := encList (encPair encQVec encQ)

/-! ### Constants -/

theorem bigS_polytime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ bigS p.1 p.2)
    (encPair encUnary encUnary) encQ := by
  unfold bigS; fun_prop

@[fun_prop]
theorem bigS' {m T : α → ℕ} (hm : ComputableInPolyTime m input encUnary)
    (hT : ComputableInPolyTime T input encUnary) :
    ComputableInPolyTime (fun x ↦ bigS (m x) (T x)) input encQ := by
  have h := bigS_polytime.comp (hm.prod hT); exact h

theorem delta_polytime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ delta p.1 p.2)
    (encPair encUnary encUnary) encQ := by
  unfold delta; fun_prop

@[fun_prop]
theorem delta' {m T : α → ℕ} (hm : ComputableInPolyTime m input encUnary)
    (hT : ComputableInPolyTime T input encUnary) :
    ComputableInPolyTime (fun x ↦ delta (m x) (T x)) input encQ := by
  have h := delta_polytime.comp (hm.prod hT); exact h

theorem aC_polytime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ aC p.1 p.2)
    (encPair encUnary encUnary) encQ := by
  unfold aC; fun_prop

@[fun_prop]
theorem aC' {m T : α → ℕ} (hm : ComputableInPolyTime m input encUnary)
    (hT : ComputableInPolyTime T input encUnary) :
    ComputableInPolyTime (fun x ↦ aC (m x) (T x)) input encQ := by
  have h := aC_polytime.comp (hm.prod hT); exact h

theorem gammaC_polytime : ComputableInPolyTime (fun p : ℕ × ℕ ↦ gammaC p.1 p.2)
    (encPair encUnary encUnary) encQ := by
  unfold gammaC; fun_prop

@[fun_prop]
theorem gammaC' {m T : α → ℕ} (hm : ComputableInPolyTime m input encUnary)
    (hT : ComputableInPolyTime T input encUnary) :
    ComputableInPolyTime (fun x ↦ gammaC (m x) (T x)) input encQ := by
  have h := gammaC_polytime.comp (hm.prod hT); exact h

/-! ### The projector -/

@[fun_prop]
theorem bq' {D : α → ZMat} {k i : α → ℕ} (hD : ComputableInPolyTime D input encZMat)
    (hk : ComputableInPolyTime k input encUnary)
    (hi : ComputableInPolyTime i input encUnary) :
    ComputableInPolyTime (fun x ↦ bq (D x) (k x) (i x)) input encQ := by
  unfold bq; fun_prop

theorem gram_polytime : ComputableInPolyTime (fun p : ℕ × ZMat ↦ gram p.1 p.2)
    (encPair encUnary encZMat) encQMat := by
  unfold gram; fun_prop

@[fun_prop]
theorem gram' {m : α → ℕ} {D : α → ZMat} (hm : ComputableInPolyTime m input encUnary)
    (hD : ComputableInPolyTime D input encZMat) :
    ComputableInPolyTime (fun x ↦ gram (m x) (D x)) input encQMat := by
  have h := gram_polytime.comp (hm.prod hD); exact h

theorem solveCol_polytime :
    ComputableInPolyTime (fun p : ZMat × QMat × ℕ ↦ solveCol p.1 p.2.1 p.2.2)
      (encPair encZMat (encPair encQMat encUnary)) encQVec := by
  unfold solveCol; fun_prop

@[fun_prop]
theorem solveCol' {D : α → ZMat} {A : α → QMat} {j : α → ℕ}
    (hD : ComputableInPolyTime D input encZMat)
    (hA : ComputableInPolyTime A input encQMat)
    (hj : ComputableInPolyTime j input encUnary) :
    ComputableInPolyTime (fun x ↦ solveCol (D x) (A x) (j x)) input encQVec := by
  have h := solveCol_polytime.comp (hD.prod (hA.prod hj)); exact h

theorem proj_polytime : ComputableInPolyTime (fun p : ℕ × ZMat ↦ proj p.1 p.2)
    (encPair encUnary encZMat) encQMat := by
  unfold proj projOf projCols; fun_prop

@[fun_prop]
theorem proj' {m : α → ℕ} {D : α → ZMat} (hm : ComputableInPolyTime m input encUnary)
    (hD : ComputableInPolyTime D input encZMat) :
    ComputableInPolyTime (fun x ↦ proj (m x) (D x)) input encQMat := by
  have h := proj_polytime.comp (hm.prod hD); exact h

/-! ### The systems -/

theorem homSys_polytime : ComputableInPolyTime (fun p : ℕ × QMat ↦ homSys p.1 p.2)
    (encPair encUnary encQMat) encRows := by
  unfold homSys symRow supRow pairs; fun_prop

@[fun_prop]
theorem homSys' {m : α → ℕ} {P : α → QMat} (hm : ComputableInPolyTime m input encUnary)
    (hP : ComputableInPolyTime P input encQMat) :
    ComputableInPolyTime (fun x ↦ homSys (m x) (P x)) input encRows := by
  have h := homSys_polytime.comp (hm.prod hP); exact h

theorem eqRow_polytime : ComputableInPolyTime (fun p : ℕ × MatEq ↦ eqRow p.1 p.2)
    (encPair encUnary encMatEq) encQVec := by
  unfold eqRow; fun_prop

@[fun_prop]
theorem eqRow' {m : α → ℕ} {e : α → MatEq} (hm : ComputableInPolyTime m input encUnary)
    (he : ComputableInPolyTime e input encMatEq) :
    ComputableInPolyTime (fun x ↦ eqRow (m x) (e x)) input encQVec := by
  have h := eqRow_polytime.comp (hm.prod he); exact h

@[fun_prop]
theorem trRow' {m : α → ℕ} (hm : ComputableInPolyTime m input encUnary) :
    ComputableInPolyTime (fun x ↦ trRow (m x)) input encQVec := by
  unfold trRow; fun_prop

theorem primalSys_polytime :
    ComputableInPolyTime (fun p : (ℕ × ℕ × MatSys) × QMat ↦
      primalSys p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair (encPair encUnary (encPair encUnary encMatSys)) encQMat) encRows := by
  unfold primalSys; fun_prop

@[fun_prop]
theorem primalSys' {m T : α → ℕ} {eqs : α → MatSys} {P : α → QMat}
    (hm : ComputableInPolyTime m input encUnary)
    (hT : ComputableInPolyTime T input encUnary)
    (heqs : ComputableInPolyTime eqs input encMatSys)
    (hP : ComputableInPolyTime P input encQMat) :
    ComputableInPolyTime (fun x ↦ primalSys (m x) (T x) (eqs x) (P x)) input encRows := by
  have h := primalSys_polytime.comp ((hm.prod (hT.prod heqs)).prod hP); exact h

theorem dualSys_polytime :
    ComputableInPolyTime (fun p : ℕ × QMat × List QVec ↦ dualSys p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encQMat (encList encQVec))) encRows := by
  unfold dualSys; fun_prop

@[fun_prop]
theorem dualSys' {m : α → ℕ} {P : α → QMat} {dirs : α → List QVec}
    (hm : ComputableInPolyTime m input encUnary)
    (hP : ComputableInPolyTime P input encQMat)
    (hd : ComputableInPolyTime dirs input (encList encQVec)) :
    ComputableInPolyTime (fun x ↦ dualSys (m x) (P x) (dirs x)) input encRows := by
  have h := dualSys_polytime.comp (hm.prod (hP.prod hd)); exact h

theorem solveSys_polytime :
    ComputableInPolyTime (fun p : ℕ × List (QVec × ℚ) ↦ solveSys p.1 p.2)
      (encPair encUnary encRows) (encOption encChart) := by
  unfold solveSys; fun_prop

@[fun_prop]
theorem solveSys' {m : α → ℕ} {sys : α → List (QVec × ℚ)}
    (hm : ComputableInPolyTime m input encUnary)
    (hs : ComputableInPolyTime sys input encRows) :
    ComputableInPolyTime (fun x ↦ solveSys (m x) (sys x)) input (encOption encChart) := by
  have h := solveSys_polytime.comp (hm.prod hs); exact h

/-! ### The oracles and the searches -/

theorem pt_polytime :
    ComputableInPolyTime (fun p : QVec × List QVec × QVec × ℕ ↦ pt p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encQVec (encPair (encList encQVec) (encPair encQVec encUnary))) encQ := by
  unfold pt; fun_prop

@[fun_prop]
theorem pt' {x₀ : α → QVec} {dirs : α → List QVec} {c : α → QVec} {f : α → ℕ}
    (hx : ComputableInPolyTime x₀ input encQVec)
    (hd : ComputableInPolyTime dirs input (encList encQVec))
    (hc : ComputableInPolyTime c input encQVec)
    (hf : ComputableInPolyTime f input encUnary) :
    ComputableInPolyTime (fun x ↦ pt (x₀ x) (dirs x) (c x) (f x)) input encQ := by
  have h := pt_polytime.comp (hx.prod (hd.prod (hc.prod hf))); exact h

theorem ptM_polytime :
    ComputableInPolyTime (fun p : ℕ × QVec × List QVec × QVec ↦ ptM p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encUnary (encPair encQVec (encPair (encList encQVec) encQVec))) encQMat := by
  unfold ptM; fun_prop

@[fun_prop]
theorem ptM' {m : α → ℕ} {x₀ : α → QVec} {dirs : α → List QVec} {c : α → QVec}
    (hm : ComputableInPolyTime m input encUnary)
    (hx : ComputableInPolyTime x₀ input encQVec)
    (hd : ComputableInPolyTime dirs input (encList encQVec))
    (hc : ComputableInPolyTime c input encQVec) :
    ComputableInPolyTime (fun x ↦ ptM (m x) (x₀ x) (dirs x) (c x)) input encQMat := by
  have h := ptM_polytime.comp (hm.prod (hx.prod (hd.prod hc))); exact h

theorem quadF_polytime :
    ComputableInPolyTime (fun p : ℕ × QVec × QVec ↦ quadF p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encQVec encQVec)) encQ := by
  unfold quadF; fun_prop

@[fun_prop]
theorem quadF' {m : α → ℕ} {v u : α → QVec} (hm : ComputableInPolyTime m input encUnary)
    (hv : ComputableInPolyTime v input encQVec)
    (hu : ComputableInPolyTime u input encQVec) :
    ComputableInPolyTime (fun x ↦ quadF (m x) (v x) (u x)) input encQ := by
  have h := quadF_polytime.comp (hm.prod (hv.prod hu)); exact h

theorem cutOr_polytime :
    ComputableInPolyTime cutOr encQVec (encOption (encOption encQVec)) := by
  unfold cutOr; fun_prop

@[fun_prop]
theorem cutOr' {g : α → QVec} (hg : ComputableInPolyTime g input encQVec) :
    ComputableInPolyTime (fun x ↦ cutOr (g x)) input (encOption (encOption encQVec)) := by
  have h := cutOr_polytime.comp hg; exact h

theorem l1_polytime : ComputableInPolyTime (fun p : ℕ × QVec ↦ l1 p.1 p.2)
    (encPair encUnary encQVec) encQ := by
  unfold l1; fun_prop

@[fun_prop]
theorem l1' {n : α → ℕ} {v : α → QVec} (hn : ComputableInPolyTime n input encUnary)
    (hv : ComputableInPolyTime v input encQVec) :
    ComputableInPolyTime (fun x ↦ l1 (n x) (v x)) input encQ := by
  have h := l1_polytime.comp (hn.prod hv); exact h

theorem chartK_polytime : ComputableInPolyTime (fun p : ℕ × List QVec ↦ chartK p.1 p.2)
    (encPair encUnary (encList encQVec)) encQ := by
  unfold chartK; fun_prop

@[fun_prop]
theorem chartK' {m : α → ℕ} {dirs : α → List QVec}
    (hm : ComputableInPolyTime m input encUnary)
    (hd : ComputableInPolyTime dirs input (encList encQVec)) :
    ComputableInPolyTime (fun x ↦ chartK (m x) (dirs x)) input encQ := by
  have h := chartK_polytime.comp (hm.prod hd); exact h

theorem primalOracle_polytime :
    ComputableInPolyTime (fun p : (ℕ × ℚ × QMat × QVec × List QVec) × QVec ↦
      primalOracle p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encPair (encPair encUnary (encPair encQ (encPair encQMat (encPair encQVec
        (encList encQVec))))) encQVec) (encOption (encOption encQVec)) := by
  unfold primalOracle; fun_prop

/-- The primal search. -/
theorem primalPoint_polytime :
    ComputableInPolyTime (fun q : ℕ × ℕ × QMat × LinAlg.ChartData ↦
      primalPoint q.1 q.2.1 q.2.2.1 q.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encQMat encChart))) (encOption encQVec) := by
  have hd : ComputableInPolyTime (fun q : ℕ × ℕ × QMat × LinAlg.ChartData ↦ q.2.2.2.2.1.length)
      (encPair encUnary (encPair encUnary (encPair encQMat encChart))) encUnary :=
    (by fun_prop)
  have hR : ComputableInPolyTime (fun q : ℕ × ℕ × QMat × LinAlg.ChartData ↦
      (q.2.2.2.2.1.length * (q.2.1 : ℚ) + 1))
      (encPair encUnary (encPair encUnary (encPair encQMat encChart))) encQ :=
    (by fun_prop)
  have hρ : ComputableInPolyTime (fun q : ℕ × ℕ × QMat × LinAlg.ChartData ↦
      aC q.1 q.2.1 / (2 * chartK q.1 q.2.2.2.2.1))
      (encPair encUnary (encPair encUnary (encPair encQMat encChart))) encQ :=
    (by fun_prop)
  have hO : ComputableInPolyTime (fun p : (ℕ × ℕ × QMat × LinAlg.ChartData) × QVec ↦
      primalOracle p.1.1 (aC p.1.1 p.1.2.1) p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2.1 p.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encQMat encChart))) encQVec)
      (encOption (encOption encQVec)) := by
    have h := primalOracle_polytime.comp (encIn := encPair (encPair encUnary
      (encPair encUnary (encPair encQMat encChart))) encQVec)
      (g := fun p : (ℕ × ℕ × QMat × LinAlg.ChartData) × QVec ↦
        ((p.1.1, aC p.1.1 p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2.1), p.2)) (by fun_prop)
    exact h
  have h := (Ellipsoid.ellipsoid_polytime (d := fun q : ℕ × ℕ × QMat × LinAlg.ChartData ↦
    q.2.2.2.2.1.length) (R := fun q ↦ (q.2.2.2.2.1.length * (q.2.1 : ℚ) + 1))
    (ρ := fun q ↦ aC q.1 q.2.1 / (2 * chartK q.1 q.2.2.2.2.1))
    (O := fun q ↦ primalOracle q.1 (aC q.1 q.2.1) q.2.2.1 q.2.2.2.1 q.2.2.2.2.1) hd hR hρ hO)
  exact h

@[fun_prop]
theorem primalPoint' {m T : α → ℕ} {P : α → QMat} {ch : α → LinAlg.ChartData}
    (hm : ComputableInPolyTime m input encUnary)
    (hT : ComputableInPolyTime T input encUnary)
    (hP : ComputableInPolyTime P input encQMat)
    (hch : ComputableInPolyTime ch input encChart) :
    ComputableInPolyTime (fun x ↦ primalPoint (m x) (T x) (P x) (ch x)) input
      (encOption encQVec) := by
  have h := primalPoint_polytime.comp (hm.prod (hT.prod (hP.prod hch))); exact h

theorem dualOracle_polytime :
    ComputableInPolyTime (fun p : (ℕ × ℚ × QVec × QVec × List QVec) × QVec ↦
      dualOracle p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2 p.2)
      (encPair (encPair encUnary (encPair encQ (encPair encQVec (encPair encQVec
        (encList encQVec))))) encQVec) (encOption (encOption encQVec)) := by
  unfold dualOracle; fun_prop

theorem dualRho_polytime :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ × QVec × List QVec ↦
      dualRho p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encQVec (encList encQVec)))))
      encQ := by
  unfold dualRho; fun_prop

@[fun_prop]
theorem dualRho' {m T d : α → ℕ} {x₀ : α → QVec} {dirs : α → List QVec}
    (hm : ComputableInPolyTime m input encUnary)
    (hT : ComputableInPolyTime T input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hx : ComputableInPolyTime x₀ input encQVec)
    (hdirs : ComputableInPolyTime dirs input (encList encQVec)) :
    ComputableInPolyTime (fun x ↦ dualRho (m x) (T x) (d x) (x₀ x) (dirs x)) input encQ := by
  have h := dualRho_polytime.comp (hm.prod (hT.prod (hd.prod (hx.prod hdirs)))); exact h

/-- The dual search. -/
theorem dualPoint_polytime :
    ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × QVec × LinAlg.ChartData ↦
      dualPoint q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encQVec encChart))))
      (encOption encQVec) := by
  have hd : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × QVec × LinAlg.ChartData ↦
      q.2.2.2.2.2.1.length)
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encQVec encChart))))
      encUnary := (by fun_prop)
  have hR : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × QVec × LinAlg.ChartData ↦
      ((q.2.2.2.2.2.1.length : ℚ) + 1))
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encQVec encChart))))
      encQ := (by fun_prop)
  have hρ : ComputableInPolyTime (fun q : ℕ × ℕ × ℕ × QVec × LinAlg.ChartData ↦
      dualRho q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.2.1)
      (encPair encUnary (encPair encUnary (encPair encUnary (encPair encQVec encChart))))
      encQ := (by fun_prop)
  have hO : ComputableInPolyTime (fun p : (ℕ × ℕ × ℕ × QVec × LinAlg.ChartData) × QVec ↦
      dualOracle p.1.1 (delta p.1.1 p.1.2.1) p.1.2.2.2.1 p.1.2.2.2.2.1 p.1.2.2.2.2.2.1 p.2)
      (encPair (encPair encUnary (encPair encUnary (encPair encUnary (encPair encQVec encChart))))
        encQVec) (encOption (encOption encQVec)) := by
    have h := dualOracle_polytime.comp (encIn := encPair (encPair encUnary (encPair encUnary
      (encPair encUnary (encPair encQVec encChart)))) encQVec)
      (g := fun p : (ℕ × ℕ × ℕ × QVec × LinAlg.ChartData) × QVec ↦
        ((p.1.1, delta p.1.1 p.1.2.1, p.1.2.2.2.1, p.1.2.2.2.2.1, p.1.2.2.2.2.2.1), p.2))
      (by fun_prop)
    exact h
  have h := (Ellipsoid.ellipsoid_polytime (d := fun q : ℕ × ℕ × ℕ × QVec × LinAlg.ChartData ↦
    q.2.2.2.2.2.1.length) (R := fun q ↦ ((q.2.2.2.2.2.1.length : ℚ) + 1))
    (ρ := fun q ↦ dualRho q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.2.1)
    (O := fun q ↦ dualOracle q.1 (delta q.1 q.2.1) q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1)
    hd hR hρ hO)
  exact h

@[fun_prop]
theorem dualPoint' {m T d : α → ℕ} {x₀ : α → QVec} {dch : α → LinAlg.ChartData}
    (hm : ComputableInPolyTime m input encUnary)
    (hT : ComputableInPolyTime T input encUnary)
    (hd : ComputableInPolyTime d input encUnary)
    (hx : ComputableInPolyTime x₀ input encQVec)
    (hch : ComputableInPolyTime dch input encChart) :
    ComputableInPolyTime (fun x ↦ dualPoint (m x) (T x) (d x) (x₀ x) (dch x)) input
      (encOption encQVec) := by
  have h := dualPoint_polytime.comp (hm.prod (hT.prod (hd.prod (hx.prod hch)))); exact h

end Turnpike.Restrict
