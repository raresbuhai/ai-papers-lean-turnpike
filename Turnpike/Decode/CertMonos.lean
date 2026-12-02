module

public import Turnpike.Decode.CertBasic

/-!
# Polynomial-time certificate of the enumeration of monomials

The loop of `monos d m` has `d` steps; after `i` steps its state lists the pairs `(β, m - |β|)`
with `β` of length `i` and degree at most `m`. Weighting a pair by `2^{m - |β|}`, a step at most
doubles the total weight (`weight_monoStep`), so the state has at most `2^{m + i}` entries
(`length_iterate_monoStep_le`), each with an encoding of length at most `5m + 2i + 1`. Hence
`monos_polytime'`: the enumeration is polynomial-time whenever `2^{m + d}` is polynomially bounded
in the input. For the decoder, `2^{sBound D} ≤ 256 n^8` (`two_pow_sBound_le`) gives the bound
(`polyBounded_monos`).
-/

@[expose] public section

namespace Turnpike.Decode.Impl

open Turing.MultiTapeTM ComputableInPolyTime Turnpike

/-! ### Sizes -/

theorem length_encList_le {β : Type} (enc : β ↪ List Bool) {l : List β} {B : ℕ}
    (h : ∀ a ∈ l, (enc a).length ≤ B) : (encList enc l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih fun b hb ↦ h b (List.mem_cons_of_mem _ hb)
    nlinarith

theorem length_encMono (β : List ℕ) : (encMono β).length = 2 * β.sum + β.length := by
  induction β with
  | nil => rfl
  | cons b β ih =>
    rw [encList_cons, List.length_append, length_frame, encUnary_apply, List.length_replicate,
      List.sum_cons, List.length_cons]
    change 2 * b + 1 + (encMono β).length = _
    rw [ih]
    ring

theorem geom_two_le (t : ℕ) : ((List.range (t + 1)).map fun k ↦ 2 ^ (t - k)).sum ≤ 2 * 2 ^ t := by
  rw [sum_list_range]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ']
    have : ∑ k ∈ Finset.range (t + 1), 2 ^ (t + 1 - (k + 1)) = ∑ k ∈ Finset.range (t + 1),
        2 ^ (t - k) := Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_sub_add_right]
    rw [this, Nat.sub_zero, pow_succ]
    omega

theorem weight_monoStep (L : List (List ℕ × ℕ)) :
    ((monoStep L).map fun q ↦ 2 ^ q.2).sum ≤ 2 * (L.map fun q ↦ 2 ^ q.2).sum := by
  induction L with
  | nil => simp [monoStep]
  | cons p L ih =>
    have h : monoStep (p :: L) =
        (List.range (p.2 + 1)).map (fun k ↦ (k :: p.1, p.2 - k)) ++ monoStep L := by
      simp [monoStep]
    rw [h, List.map_append, List.sum_append, List.map_map, List.map_cons, List.sum_cons]
    have := geom_two_le p.2
    simp only [Function.comp_def] at this ⊢
    omega

theorem length_iterate_monoStep_le (i m : ℕ) : (monoStep^[i] [([], m)]).length ≤ 2 ^ (m + i) := by
  have hw : ∀ i, ((monoStep^[i] [([], m)]).map fun q ↦ 2 ^ q.2).sum ≤ 2 ^ (m + i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc, pow_succ]
      have := weight_monoStep (monoStep^[i] [([], m)])
      omega
  refine le_trans ?_ (hw i)
  have : ∀ L : List (List ℕ × ℕ), L.length ≤ (L.map fun q ↦ 2 ^ q.2).sum := by
    intro L
    induction L with
    | nil => simp
    | cons q L ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := Nat.one_le_two_pow (n := q.2)
      omega
  exact this _

theorem length_enc_iterate_monoStep_le {i m : ℕ} :
    (encList (encPair encMono encUnary) (monoStep^[i] [([], m)])).length ≤
      2 ^ (m + i) * (10 * m + 4 * i + 3) := by
  have hq : ∀ q ∈ monoStep^[i] [([], m)],
      (encPair encMono encUnary q).length ≤ 5 * m + 2 * i + 1 := by
    intro q hq
    obtain ⟨h1, h2, h3⟩ := mem_iterate_monoStep.1 hq
    rw [length_encPair, length_encMono, encUnary_apply, List.length_replicate]
    omega
  refine (length_encList_le _ hq).trans ?_
  have := length_iterate_monoStep_le i m
  calc (monoStep^[i] [([], m)]).length * (2 * (5 * m + 2 * i + 1) + 1)
      ≤ 2 ^ (m + i) * (2 * (5 * m + 2 * i + 1) + 1) := Nat.mul_le_mul_right _ this
    _ = 2 ^ (m + i) * (10 * m + 4 * i + 3) := by ring

/-! ### The certificate -/

variable {α : Type} {input : α ↪ List Bool}

theorem monoStep_polytime : ComputableInPolyTime monoStep (encList (encPair encMono encUnary))
    (encList (encPair encMono encUnary)) := by
  unfold monoStep
  fun_prop

/-- The enumeration of monomials, when `2^{m + d}` is polynomially bounded. -/
theorem monos_polytime' {d m : α → ℕ} (hd : ComputableInPolyTime d input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (hb : PolyBounded (fun x ↦ (input x).length)
      fun x ↦ 2 ^ (m x + d x) * (10 * m x + 4 * d x + 3)) :
    ComputableInPolyTime (fun x ↦ monos (d x) (m x)) input encMonos := by
  have hinit : ComputableInPolyTime (fun x ↦ [(([] : List ℕ), m x)]) input
      (encList (encPair encMono encUnary)) := by
    fun_prop
  have hit := iterate hd hinit monoStep_polytime hb fun x i hi ↦
    length_enc_iterate_monoStep_le.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega)
      (by omega)) (by omega))
  unfold monos
  fun_prop

/-! ### The bound for the decoder -/

theorem two_pow_sBound_le (D : List ℕ) : 2 ^ sBound D ≤ 256 * numPoints D ^ 8 := by
  have hn : numPoints D ≠ 0 := by rw [numPoints]; omega
  have h := Nat.pow_log_le_self 2 hn
  rw [sBound, mul_comm, pow_mul]
  calc (2 ^ (Nat.log 2 (numPoints D) + 1)) ^ 8 ≤ (2 * numPoints D) ^ 8 := by
        refine Nat.pow_le_pow_left ?_ 8
        rw [pow_succ]
        omega
    _ = 256 * numPoints D ^ 8 := by ring

theorem numPoints_le_length (D : List ℕ) (W : List (List (ℕ × ℚ))) :
    numPoints D ≤ 2 * (encIn (D, W)).length + 1 := by
  have h1 : D.length ≤ (encList encNat D).length := by
    have : ∀ l : List ℕ, l.length ≤ (encList encNat l).length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        rw [encList_cons, List.length_append, length_frame, List.length_cons]
        omega
    exact this D
  have h2 : (encList encNat D).length ≤ (encIn (D, W)).length :=
    length_le_encPair_left encD encW (D, W)
  have h3 := Nat.sqrt_le_self (2 * D.length)
  rw [numPoints]
  omega

theorem two_pow_sBound_le' (D : List ℕ) (W : List (List (ℕ × ℚ))) :
    2 ^ sBound D ≤ 256 * (2 * (encIn (D, W)).length + 1) ^ 8 :=
  (two_pow_sBound_le D).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (numPoints_le_length D W) 8))

/-- The bound for the monomials of degree at most `sBound D + e` (`e ≤ 1`) in `dim D W`
coordinates. -/
theorem polyBounded_monos (e : ℕ) (he : e ≤ 1) :
    PolyBounded (fun x : List ℕ × List (List (ℕ × ℚ)) ↦ (encIn x).length)
      fun x ↦ 2 ^ ((sBound x.1 + e) + dim x.1 x.2) *
        (10 * (sBound x.1 + e) + 4 * dim x.1 x.2 + 3) := by
  refine PolyBounded.of_forall_le (2 * 27 * 256 ^ 3 * 3 ^ 24) 24 fun x ↦ ?_
  set s := sBound x.1
  set B := 2 ^ s
  have hd : dim x.1 x.2 ≤ s := min_le_right _ _
  have hsB : s < B := Nat.lt_two_pow_self
  have hB : B ≤ 256 * (2 * (encIn x).length + 1) ^ 8 := two_pow_sBound_le' x.1 x.2
  have h1 : 2 ^ ((s + e) + dim x.1 x.2) ≤ 2 * B ^ 2 := by
    calc 2 ^ ((s + e) + dim x.1 x.2) ≤ 2 ^ (2 * s + 1) := Nat.pow_le_pow_right (by omega)
          (by omega)
      _ = 2 * B ^ 2 := by rw [pow_succ, pow_mul']; ring
  have h2 : 10 * (s + e) + 4 * dim x.1 x.2 + 3 ≤ 27 * B := by omega
  have hN : 2 * (encIn x).length + 1 ≤ 3 * ((encIn x).length + 1) := by omega
  calc 2 ^ ((s + e) + dim x.1 x.2) * (10 * (s + e) + 4 * dim x.1 x.2 + 3)
      ≤ 2 * B ^ 2 * (27 * B) := Nat.mul_le_mul h1 h2
    _ = 2 * 27 * B ^ 3 := by ring
    _ ≤ 2 * 27 * (256 * (2 * (encIn x).length + 1) ^ 8) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB 3)
    _ ≤ 2 * 27 * (256 * (3 * ((encIn x).length + 1)) ^ 8) ^ 3 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left hN 8)) 3)
    _ = 2 * 27 * 256 ^ 3 * 3 ^ 24 * ((encIn x).length + 1) ^ 24 := by ring

end Turnpike.Decode.Impl
