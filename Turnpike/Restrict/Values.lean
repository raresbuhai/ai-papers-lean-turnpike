module

public import Turnpike.Restrict.Algorithm
public import Turnpike.Restrict.Quad
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# What the list computations compute

Value lemmas for the list helpers of the restriction algorithm (`vec`, `tab`, `sumR`, `flat`, …),
and the meaning of the linear systems: a flattened `m × m` matrix (`unflat`, entry `(i, j)` at
position `m i + j`) solves `primalSys` exactly when it lies in `𝒜` and is supported on the range
of `P` (`primalSys_iff`), and solves `dualSys` exactly when it is symmetric, supported, of trace
one and orthogonal to the given directions (`dualSys_iff`). A row is paired with a flattened
matrix by `rowVal`, which is the trace pairing with the row read as a matrix (`rowVal_eq_frob`).
-/

@[expose] public section

open Background

namespace Turnpike.Restrict

open Matrix

/-! ### Lists -/

@[simp] theorem length_vec (n : ℕ) (f : ℕ → ℚ) : (vec n f).length = n := by simp [vec]

theorem atv_vec {n : ℕ} (f : ℕ → ℚ) {i : ℕ} (hi : i < n) : atv (vec n f) i = f i := by
  simp [atv, vec, List.getD_eq_getElem?_getD, hi]

theorem getD_vec {n : ℕ} (f : ℕ → ℚ) {i : ℕ} (hi : i < n) : (vec n f).getD i 0 = f i :=
  atv_vec f hi

theorem vecOf_vec (n : ℕ) (f : ℕ → ℚ) : vecOf n (vec n f) = fun i : Fin n ↦ f i :=
  funext fun i ↦ atv_vec f i.isLt

theorem sumR_eq (n : ℕ) (f : ℕ → ℚ) : sumR n f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]; rfl

theorem sumZ_eq (n : ℕ) (f : ℕ → ℤ) : sumZ n f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]; rfl

@[simp] theorem length_tab (r c : ℕ) (g : ℕ → ℕ → ℚ) : (tab r c g).length = r := by simp [tab]

theorem getD_tab {r c : ℕ} (g : ℕ → ℕ → ℚ) {i : ℕ} (hi : i < r) :
    (tab r c g).getD i [] = vec c (g i) := by
  simp [tab, List.getD_eq_getElem?_getD, hi]

theorem ent_tab {r c : ℕ} (g : ℕ → ℕ → ℚ) {i j : ℕ} (hi : i < r) (hj : j < c) :
    ent (tab r c g) i j = g i j := by
  rw [ent, getD_tab g hi, getD_vec _ hj]

theorem matOf_tab (r c : ℕ) (g : ℕ → ℕ → ℚ) :
    matOf r c (tab r c g) = Matrix.of fun (i : Fin r) (j : Fin c) ↦ g i j :=
  funext fun i ↦ funext fun j ↦ ent_tab g i.isLt j.isLt

@[simp] theorem length_vecZ (n : ℕ) (f : ℕ → ℤ) : (vecZ n f).length = n := by simp [vecZ]

theorem getD_vecZ {n : ℕ} (f : ℕ → ℤ) {i : ℕ} (hi : i < n) : (vecZ n f).getD i 0 = f i := by
  simp [vecZ, List.getD_eq_getElem?_getD, hi]

theorem getD_flatMap_vec (m : ℕ) (g : ℕ → ℕ → ℚ) :
    ∀ (k i j : ℕ), i < k → j < m →
      ((List.range k).flatMap fun i ↦ vec m (g i)).getD (m * i + j) 0 = g i j
  | 0, i, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, j, hi, hj => by
    have hlen : ((List.range k).flatMap fun i ↦ vec m (g i)).length = m * k := by
      simp [List.length_flatMap, mul_comm]
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [List.getD_append _ _ _ _ (by rw [hlen]; nlinarith)]
      exact getD_flatMap_vec m g k i j hi hj
    · rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen,
        show m * i + j - m * i = j by omega]
      simpa using getD_vec (g i) hj

@[simp] theorem length_flat (m : ℕ) (g : ℕ → ℕ → ℚ) : (flat m g).length = m * m := by
  simp [flat, List.length_flatMap]

theorem getD_flat {m : ℕ} (g : ℕ → ℕ → ℚ) {i j : ℕ} (hi : i < m) (hj : j < m) :
    (flat m g).getD (m * i + j) 0 = g i j :=
  getD_flatMap_vec m g m i j hi hj

theorem mem_pairs {m : ℕ} {ab : ℕ × ℕ} : ab ∈ pairs m ↔ ab.1 < m ∧ ab.2 < m := by
  obtain ⟨a, b⟩ := ab
  simp [pairs]

theorem getD_map_fst {β : Type*} (l : List (List ℚ × β)) {i : ℕ} (hi : i < l.length) :
    (l.map Prod.fst).getD i [] = l[i].1 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

theorem getD_map_snd (l : List (List ℚ × ℚ)) {i : ℕ} (hi : i < l.length) :
    (l.map Prod.snd).getD i 0 = l[i].2 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map]

/-! ### Flattened matrices and rows -/

variable {K : Type*} [Field K]

/-- The `m × m` matrix of a flattened vector (entry `(i, j)` at position `m i + j`). -/
def unflat (m : ℕ) (x : Fin (m * m) → K) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ x (finProdFinEquiv (i, j))

omit [Field K] in
@[simp] theorem unflat_apply {m : ℕ} (x : Fin (m * m) → K) (i j : Fin m) :
    unflat m x i j = x (finProdFinEquiv (i, j)) := rfl

/-- The flattened vector of a matrix. -/
def flatOf {m : ℕ} (G : Matrix (Fin m) (Fin m) K) : Fin (m * m) → K :=
  fun f ↦ G (finProdFinEquiv.symm f).1 (finProdFinEquiv.symm f).2

omit [Field K] in
@[simp] theorem unflat_flatOf {m : ℕ} (G : Matrix (Fin m) (Fin m) K) : unflat m (flatOf G) = G := by
  funext i j; simp [unflat, flatOf]

/-- A list read as an `m × m` matrix (entry `(i, j)` at position `m i + j`). -/
def dirM (m : ℕ) (v : QVec) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j ↦ ((v.getD (m * i + j) 0 : ℚ) : K)

@[simp] theorem dirM_apply {m : ℕ} (v : QVec) (i j : Fin m) :
    dirM (K := K) m v i j = ((v.getD (m * i + j) 0 : ℚ) : K) := rfl

/-- The value of the row `v` at the vector `x`. -/
def rowVal {c : ℕ} (v : QVec) (x : Fin c → K) : K :=
  ∑ f : Fin c, ((v.getD f 0 : ℚ) : K) * x f

theorem finProdFinEquiv_val {m : ℕ} (i j : Fin m) :
    ((finProdFinEquiv (i, j) : Fin (m * m)) : ℕ) = m * i + j := by
  rw [finProdFinEquiv_apply_val]; ring

/-- A row paired with a flattened matrix is the trace pairing with the row as a matrix. -/
theorem rowVal_eq_frob {m : ℕ} (v : QVec) (x : Fin (m * m) → K) :
    rowVal v x = frob (dirM m v) (unflat m x) := by
  rw [rowVal, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, frob]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [dirM_apply, unflat_apply, finProdFinEquiv_val]

theorem dirM_flat {m : ℕ} (g : ℕ → ℕ → ℚ) (i j : Fin m) :
    dirM m (flat m g) i j = ((g i j : ℚ) : K) := by
  rw [dirM_apply, getD_flat g i.isLt j.isLt]

theorem rowVal_flat {m : ℕ} (g : ℕ → ℕ → ℚ) (x : Fin (m * m) → K) :
    rowVal (flat m g) x = ∑ i : Fin m, ∑ j : Fin m, ((g i j : ℚ) : K) * unflat m x i j := by
  rw [rowVal_eq_frob, frob]
  simp only [dirM_flat]

/-- The `ℓ¹` norm of the first `m²` entries is the entrywise `ℓ¹` norm of the matrix. -/
theorem l1_eq {m : ℕ} (v : QVec) :
    l1 (m * m) v = ∑ i : Fin m, ∑ j : Fin m, |dirM (K := ℚ) m v i j| := by
  rw [l1, sumR_eq, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [atv, dirM_apply, finProdFinEquiv_val, Rat.cast_id]

theorem cast_dirM {m : ℕ} (v : QVec) : (dirM (K := ℚ) m v).map (Rat.cast : ℚ → K) = dirM m v := by
  funext i j; simp [dirM]

/-! ### Linear systems -/

/-- The rows of `sys` as a linear system in the sense of `LinAlg.Solves`. -/
theorem solves_iff [CharZero K] (c : ℕ) (sys : List (QVec × ℚ)) (x : Fin c → K) :
    LinAlg.Solves sys.length c (sys.map Prod.fst) (sys.map Prod.snd) x ↔
      ∀ q ∈ sys, rowVal q.1 x = q.2 := by
  unfold LinAlg.Solves
  rw [funext_iff]
  constructor
  · intro h q hq
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
    have := h ⟨i, hi⟩
    simpa only [mulVec, dotProduct, map_apply, matOf, vecOf, getD_map_fst sys hi,
      getD_map_snd sys hi, rowVal] using this
  · intro h i
    have := h sys[(i : ℕ)] (List.getElem_mem _)
    simpa only [mulVec, dotProduct, map_apply, matOf, vecOf, getD_map_fst sys i.isLt,
      getD_map_snd sys i.isLt, rowVal] using this

/-- The pairing `∑ g_ij G_ij` with the table `g`. -/
theorem sum_ite_mul {m : ℕ} (G : Matrix (Fin m) (Fin m) K) (a b : Fin m) :
    ∑ i : Fin m, ∑ j : Fin m, ((if (i : ℕ) = a ∧ (j : ℕ) = b then (1 : ℚ) else 0 : ℚ) : K) *
      G i j = G a b := by
  simp only [Fin.val_inj, apply_ite (Rat.cast : ℚ → K), Rat.cast_one, Rat.cast_zero, ite_mul,
    one_mul, zero_mul, ite_and]
  rw [Finset.sum_eq_single a (fun i _ hi ↦ by simp [hi]) (by simp)]
  simp

theorem rowVal_symRow [CharZero K] {m : ℕ} (x : Fin (m * m) → K) (a b : Fin m) :
    rowVal (symRow m a b) x = unflat m x a b - unflat m x b a := by
  rw [symRow, rowVal_flat]
  simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, sum_ite_mul]

theorem rowVal_supRow [CharZero K] {m : ℕ} (P : QMat) (x : Fin (m * m) → K) (a b : Fin m) :
    rowVal (supRow m P a b) x =
      unflat m x a b - ((matOf m m P).map (Rat.cast : ℚ → K) * unflat m x) a b := by
  rw [supRow, rowVal_flat]
  simp only [Rat.cast_sub, sub_mul, Finset.sum_sub_distrib, sum_ite_mul]
  rw [Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single b (fun j _ hj ↦ by simp [Fin.val_ne_of_ne hj]) (by simp)]
  simp [matOf, ent]

theorem rowVal_trRow {m : ℕ} (x : Fin (m * m) → K) : rowVal (trRow m) x = (unflat m x).trace := by
  rw [trRow, rowVal_flat, trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Fin.val_ne_of_ne (Ne.symm hj)]) (by simp)]
  simp

theorem sum_ite_c_mul {m : ℕ} (G : Matrix (Fin m) (Fin m) K) (a b : ℕ) (c : ℚ) :
    ∑ i : Fin m, ∑ j : Fin m, ((if a = (i : ℕ) ∧ b = (j : ℕ) then c else 0 : ℚ) : K) * G i j =
      (c : K) * entryD G a b := by
  simp only [entryD]
  split_ifs with h
  · have := sum_ite_mul G ⟨a, h.1⟩ ⟨b, h.2⟩
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : a = (i : ℕ) ∧ b = (j : ℕ)
    · rw [ite_eq_left hij, ite_eq_left ⟨hij.1.symm, hij.2.symm⟩]; simp
    · rw [ite_eq_right hij, ite_eq_right fun h' ↦ hij ⟨h'.1.symm, h'.2.symm⟩]; simp
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [ite_eq_right, Rat.cast_zero, zero_mul]
    rintro ⟨rfl, rfl⟩
    exact h ⟨i.isLt, j.isLt⟩

theorem rowVal_eqRow [CharZero K] {m : ℕ} (e : MatEq) (x : Fin (m * m) → K) :
    rowVal (eqRow m e) x = (e.1.map fun q ↦ (q.2 : K) * entryD (unflat m x) q.1.1 q.1.2).sum := by
  rw [eqRow, rowVal_flat]
  induction e.1 with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul, Finset.sum_add_distrib, ih,
      sum_ite_c_mul]

/-- Symmetry and support. -/
theorem homSys_iff [CharZero K] {m : ℕ} (P : QMat) (x : Fin (m * m) → K) :
    (∀ q ∈ homSys m P, rowVal q.1 x = q.2) ↔
      (unflat m x)ᵀ = unflat m x ∧
        (matOf m m P).map (Rat.cast : ℚ → K) * unflat m x = unflat m x := by
  simp only [homSys, List.mem_append, List.mem_map]
  constructor
  · intro h
    refine ⟨funext fun a ↦ funext fun b ↦ ?_, funext fun a ↦ funext fun b ↦ ?_⟩
    · have := h _ (Or.inl ⟨((b : ℕ), (a : ℕ)), mem_pairs.2 ⟨b.isLt, a.isLt⟩, rfl⟩)
      rw [rowVal_symRow x b a, Rat.cast_zero] at this
      simpa [transpose_apply, sub_eq_zero] using this
    · have := h _ (Or.inr ⟨((a : ℕ), (b : ℕ)), mem_pairs.2 ⟨a.isLt, b.isLt⟩, rfl⟩)
      rw [rowVal_supRow P x a b, Rat.cast_zero, sub_eq_zero] at this
      exact this.symm
  · rintro ⟨hs, hP⟩ q (⟨ab, hab, rfl⟩ | ⟨ab, hab, rfl⟩)
    · obtain ⟨ha, hb⟩ := mem_pairs.1 hab
      have := rowVal_symRow x ⟨ab.1, ha⟩ ⟨ab.2, hb⟩
      simp only at this ⊢
      rw [this, Rat.cast_zero, sub_eq_zero]
      exact (congrFun (congrFun hs _) _).symm
    · obtain ⟨ha, hb⟩ := mem_pairs.1 hab
      have := rowVal_supRow P x ⟨ab.1, ha⟩ ⟨ab.2, hb⟩
      simp only at this ⊢
      rw [this, hP, Rat.cast_zero, sub_self]

/-- **The primal system**: the flattened `G` solves it exactly when `G ∈ 𝒜` and `P G = G`. -/
theorem primalSys_iff [CharZero K] {m T₀ : ℕ} {eqs : MatSys} (P : QMat) (x : Fin (m * m) → K) :
    (∀ q ∈ primalSys m T₀ eqs P, rowVal q.1 x = q.2) ↔
      InAff m T₀ eqs (unflat m x) ∧
        (matOf m m P).map (Rat.cast : ℚ → K) * unflat m x = unflat m x := by
  have h := homSys_iff P x
  simp only [primalSys, List.mem_append, List.mem_cons, List.mem_map] at h ⊢
  constructor
  · intro hq
    have h1 := h.1 fun q hq' ↦ hq q (Or.inl hq')
    have htr := hq _ (Or.inr (Or.inl rfl))
    rw [rowVal_trRow, Rat.cast_natCast] at htr
    refine ⟨⟨h1.1, htr, fun e he ↦ ?_⟩, h1.2⟩
    have := hq _ (Or.inr (Or.inr ⟨e, he, rfl⟩))
    rw [rowVal_eqRow] at this
    exact this
  · rintro ⟨⟨hs, htr, heqs⟩, hP⟩ q (hq | rfl | ⟨e, he, rfl⟩)
    · exact h.2 ⟨hs, hP⟩ q hq
    · rw [rowVal_trRow, htr, Rat.cast_natCast]
    · rw [rowVal_eqRow]; exact heqs e he

/-- **The dual system**: symmetric, supported, trace one, and orthogonal to `dirs`. -/
theorem dualSys_iff [CharZero K] {m : ℕ} (P : QMat) (dirs : List QVec) (x : Fin (m * m) → K) :
    (∀ q ∈ dualSys m P dirs, rowVal q.1 x = q.2) ↔
      ((unflat m x)ᵀ = unflat m x ∧
        (matOf m m P).map (Rat.cast : ℚ → K) * unflat m x = unflat m x) ∧
      (unflat m x).trace = 1 ∧ ∀ v ∈ dirs, rowVal v x = 0 := by
  have h := homSys_iff P x
  simp only [dualSys, List.mem_append, List.mem_cons, List.mem_map] at h ⊢
  constructor
  · intro hq
    refine ⟨h.1 fun q hq' ↦ hq q (Or.inl hq'), ?_, fun v hv ↦ ?_⟩
    · have := hq _ (Or.inr (Or.inl rfl))
      rwa [rowVal_trRow, Rat.cast_one] at this
    · have := hq _ (Or.inr (Or.inr ⟨v, hv, rfl⟩))
      rwa [Rat.cast_zero] at this
  · rintro ⟨hh, htr, hv⟩ q (hq | rfl | ⟨v, hv', rfl⟩)
    · exact h.2 hh q hq
    · rw [rowVal_trRow, htr, Rat.cast_one]
    · rw [Rat.cast_zero]; exact hv v hv'

end Turnpike.Restrict
