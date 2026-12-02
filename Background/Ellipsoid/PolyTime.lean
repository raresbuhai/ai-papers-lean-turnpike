module

public import Background.Ellipsoid.Size

/-!
# The method runs in polynomial time

The run is the iteration of a round (`step_polytime`, polynomial-time jointly in the instance and
the state) for `steps d R ρ` rounds (unary, polynomial in the input), from the initial state,
followed by reading off the answer. The iteration rule of cslib-frontier (`iterateWith_spec`) asks
for a polynomial bound on every state reached, which is `length_encState_le` under the size
invariant `SizeInv` (true for every oracle, `sizeInv_step`).
-/

@[expose] public section

namespace Background.Ellipsoid.Impl

open Turing.MultiTapeTM ComputableInPolyTime

/-- **Polynomial time**, for an oracle that is computable in polynomial time jointly in the
instance and the query. -/
theorem ellipsoid_polytime' {α : Type} {encα : α ↪ List Bool} {d : α → ℕ} {R ρ : α → ℚ}
    {O : α → QVec → Option (Option QVec)} (hd : ComputableInPolyTime d encα encUnary)
    (hR : ComputableInPolyTime R encα encQ) (hρ : ComputableInPolyTime ρ encα encQ)
    (hO : ComputableInPolyTime (fun p : α × QVec ↦ O p.1 p.2) (encPair encα encQVec)
      (encOption (encOption encQVec))) :
    ComputableInPolyTime (fun a ↦ ellipsoid (d a) (R a) (ρ a) (O a)) encα
      (encOption encQVec) := by
  have hd' := hd
  have hR' := hR
  have hρ' := hρ
  have hp : ComputableInPolyTime (fun a ↦ gridExp (d a) (ρ a)) encα encUnary :=
    gridExp' hd' hρ'
  have hk : ComputableInPolyTime (fun a ↦ sqrtExp (d a)) encα encUnary := sqrtExp' hd'
  have hstep := step_polytime hd' hp hk hO
  have hcount := steps' hd' hR' hρ'
  have hinit := init' hd' hR' hρ'
  have hsize : PolyBounded (fun a ↦ (encα a).length) fun a ↦
      16 * (d a + 1) ^ 2 * (2 * steps (d a) (R a) (ρ a) + 2 * radExp (R a) +
        gridExp (d a) (ρ a) + 5) := by
    have hdB := hd.polyBounded
    have hTB := (hcount).polyBounded
    have hAB := ((radExp' hR')).polyBounded
    have hpB := (hp).polyBounded
    have h1 := (PolyBounded.const (size := fun a ↦ (encα a).length) 16).mul
      ((hdB.add (.const 1)).pow 2)
    have h2 := ((((PolyBounded.const 2).mul hTB).add ((PolyBounded.const 2).mul hAB)).add
      hpB).add (PolyBounded.const (size := fun a ↦ (encα a).length) 5)
    exact h1.mul h2
  have hp10 : ∀ a, 3 * d a + 10 ≤ gridExp (d a) (ρ a) := fun a ↦ by rw [gridExp]; omega
  have hiter := (iterateWith_spec (encIn := encα) (encState := encState) (par := fun a ↦ a)
    (encPar := encα) (count := fun a ↦ steps (d a) (R a) (ρ a))
    (init := fun a ↦ init (d a) (R a) (ρ a))
    (step := fun a s ↦ step (d a) (gridExp (d a) (ρ a)) (sqrtExp (d a)) (O a) s)
    id' hcount hinit hstep
    (fun a t s ↦ SizeInv (d a) (gridExp (d a) (ρ a)) (radExp (R a)) t s)
    (fun a ↦ sizeInv_init (R a) (ρ a))
    (fun a _ _ _ h ↦ sizeInv_step (hp10 a) h) hsize
    (fun _ _ _ hi h ↦ length_encState_le h hi)).1
  have hfin := finish_polytime.comp (hd'.prod (hp.prod hiter))
  have e : (fun a ↦ ellipsoid (d a) (R a) (ρ a) (O a)) =
      (fun x : ℕ × ℕ × State ↦ finish x.1 x.2.1 x.2.2) ∘ fun a ↦ (d a, gridExp (d a) (ρ a),
        (fun s ↦ step (d a) (gridExp (d a) (ρ a)) (sqrtExp (d a)) (O a) s)^[steps (d a) (R a)
          (ρ a)] (init (d a) (R a) (ρ a))) := rfl
  rw [e]
  exact hfin

end Background.Ellipsoid.Impl
