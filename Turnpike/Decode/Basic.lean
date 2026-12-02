module

public import Turnpike.Defs
public import Background.Arith.Data
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.Degrees
public import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# Lists of monomials and sparse polynomials in the coordinates and the sites

The decoder works with polynomials in the coordinates `t = (t_0, …, t_{d - 1})` and in the site
variables `p_j`, stored as lists of terms `((β, π), c)`: the exponent vector `β` of `t` (a list of
length `d`), the sorted list `π` of the indices of the site variables (with repetition), and the
coefficient `c`. This file provides:

* `dd`: removal of duplicates;
* `monos d D`: the exponent vectors of length `d` and degree at most `D`, without repetition
  (`mem_monos`, `nodup_monos`), built by `d` steps of prepending an exponent;
* `keyFin`: the monomial of a key, as a finitely supported exponent function on the variables
  `Fin d ⊕ ℕ` (coordinates on the left, sites on the right); it is injective on keys with `β` of
  length `d` and `π` sorted (`keyFin_inj`);
* `denot`: the polynomial of a list of terms, over any field of characteristic zero, and
  `coefAt`: the total coefficient of a key in a list of terms. A list is the combination of the
  monomials of its keys with these coefficients (`denot_eq_sum_keys`), and the coefficient of the
  monomial of a key is `coefAt` (`coeff_denot`).
-/

@[expose] public section

open Background

namespace Turnpike.Decode.Impl

open MvPolynomial

/-! ### Removing duplicates -/

/-- The list without repetitions (first occurrences kept). -/
def dd {α : Type} [DecidableEq α] (l : List α) : List α := l.eraseDupsBy fun a b ↦ decide (a = b)

@[simp]
theorem mem_dd {α : Type} [DecidableEq α] {l : List α} {a : α} : a ∈ dd l ↔ a ∈ l :=
  List.mem_eraseDupsBy_eq

theorem nodup_dd {α : Type} [DecidableEq α] (l : List α) : (dd l).Nodup :=
  List.nodup_eraseDupsBy_eq l

/-! ### Exponent vectors -/

/-- One step of the enumeration of exponent vectors, each with its remaining degree: prepend every
admissible exponent. -/
def monoStep (L : List (List ℕ × ℕ)) : List (List ℕ × ℕ) :=
  L.flatMap fun p ↦ (List.range (p.2 + 1)).map fun k ↦ (k :: p.1, p.2 - k)

/-- The exponent vectors of length `d` and degree at most `D`. -/
def monos (d D : ℕ) : List (List ℕ) := (monoStep^[d] [([], D)]).map Prod.fst

theorem mem_monoStep {L : List (List ℕ × ℕ)} {q : List ℕ × ℕ} :
    q ∈ monoStep L ↔ ∃ p ∈ L, ∃ k ≤ p.2, q = (k :: p.1, p.2 - k) := by
  simp only [monoStep, List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨p, hp, k, hk, rfl⟩
    exact ⟨p, hp, k, by omega, rfl⟩
  · rintro ⟨p, hp, k, hk, rfl⟩
    exact ⟨p, hp, k, by omega, rfl⟩

theorem mem_iterate_monoStep {d D : ℕ} {q : List ℕ × ℕ} :
    q ∈ monoStep^[d] [([], D)] ↔ q.1.length = d ∧ q.1.sum ≤ D ∧ q.2 = D - q.1.sum := by
  induction d generalizing q with
  | zero =>
    simp only [Function.iterate_zero, id_eq, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      simp
    · obtain ⟨β, r⟩ := q
      rintro ⟨h1, -, h3⟩
      simp only at h1 h3
      subst h1
      simp [h3]
  | succ d ih =>
    rw [Function.iterate_succ_apply', mem_monoStep]
    constructor
    · rintro ⟨p, hp, k, hk, rfl⟩
      rw [ih] at hp
      refine ⟨by simp [hp.1], by simp only [List.sum_cons]; omega, by
        simp only [List.sum_cons]; omega⟩
    · obtain ⟨β, r⟩ := q
      rintro ⟨hl, hs, hr⟩
      obtain ⟨k, β', rfl⟩ : ∃ k β', β = k :: β' := by
        cases β with
        | nil => simp at hl
        | cons k β' => exact ⟨k, β', rfl⟩
      simp only [List.length_cons, add_left_inj, List.sum_cons] at hl hs hr
      refine ⟨(β', D - β'.sum), ih.2 ⟨hl, by simp only; omega, rfl⟩, k, ?_, ?_⟩
      · simp only
        omega
      · simp only [Prod.mk.injEq, true_and]
        omega

theorem mem_monos {d D : ℕ} {β : List ℕ} : β ∈ monos d D ↔ β.length = d ∧ β.sum ≤ D := by
  simp only [monos, List.mem_map, mem_iterate_monoStep]
  constructor
  · rintro ⟨q, ⟨h1, h2, -⟩, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(β, D - β.sum), ⟨h1, h2, rfl⟩, rfl⟩

theorem nodup_monos (d D : ℕ) : (monos d D).Nodup := by
  rw [monos]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', monoStep, List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun p _ ↦ ?_, ?_⟩
    · rw [List.map_map]
      exact List.nodup_range.map fun a b h ↦ by simpa using h
    · have hp := List.Nodup.of_map Prod.fst ih
      refine hp.pairwise_of_forall_ne fun p hp' q hq' hne ↦ ?_
      simp only [Function.onFun, List.disjoint_left, List.mem_map, List.mem_range]
      rintro _ ⟨_, ⟨k, -, rfl⟩, rfl⟩ ⟨_, ⟨k', -, rfl⟩, h⟩
      simp only [List.cons.injEq] at h
      refine hne (Prod.ext h.2.symm ?_)
      have h1 := (mem_iterate_monoStep.1 hp').2.2
      have h2 := (mem_iterate_monoStep.1 hq').2.2
      rw [h1, h2, h.2]

/-- The exponent vector of a monomial in `d` variables. -/
noncomputable def toFin (d : ℕ) (β : List ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun l ↦ β.getD l 0

@[simp]
theorem toFin_apply (d : ℕ) (β : List ℕ) (l : Fin d) : toFin d β l = β.getD l 0 := rfl

theorem toFin_ofFn {d : ℕ} (μ : Fin d →₀ ℕ) : toFin d (List.ofFn fun l ↦ μ l) = μ := by
  ext l
  simp [toFin_apply, List.getD_eq_getElem?_getD]

theorem sum_toFin {d : ℕ} {β : List ℕ} (hβ : β.length = d) :
    (toFin d β).sum (fun _ e ↦ e) = β.sum := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  subst hβ
  simp only [toFin_apply]
  rw [← List.sum_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp [List.getD_eq_getElem?_getD]

theorem toFin_inj {d : ℕ} {β γ : List ℕ} (hβ : β.length = d) (hγ : γ.length = d)
    (h : toFin d β = toFin d γ) : β = γ := by
  refine List.ext_getElem (by rw [hβ, hγ]) fun i h₁ h₂ ↦ ?_
  have := congrArg (fun f ↦ f ⟨i, hβ ▸ h₁⟩) h
  simpa [toFin_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁,
    List.getElem?_eq_getElem h₂] using this

/-- Every exponent function of degree at most `D` comes from a listed vector. -/
theorem exists_mem_monos {d D : ℕ} (μ : Fin d →₀ ℕ) (hμ : μ.sum (fun _ e ↦ e) ≤ D) :
    ∃ β ∈ monos d D, toFin d β = μ := by
  refine ⟨List.ofFn fun l ↦ μ l, mem_monos.2 ⟨by simp, ?_⟩, toFin_ofFn μ⟩
  rw [List.sum_ofFn]
  rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hμ

/-- Componentwise sum of exponent vectors. -/
def tAdd (β γ : List ℕ) : List ℕ := List.zipWith (· + ·) β γ

/-- The zero vector of length `d`. -/
def zeroVec (d : ℕ) : List ℕ := List.replicate d 0

/-- The `l`-th unit vector of length `d`. -/
def unitVec (d l : ℕ) : List ℕ := (List.range d).map fun m ↦ if m = l then 1 else 0

@[simp] theorem length_zeroVec (d : ℕ) : (zeroVec d).length = d := by simp [zeroVec]

@[simp] theorem length_unitVec (d l : ℕ) : (unitVec d l).length = d := by simp [unitVec]

theorem length_tAdd {β γ : List ℕ} {d : ℕ} (hβ : β.length = d) (hγ : γ.length = d) :
    (tAdd β γ).length = d := by
  simp [tAdd, hβ, hγ]

theorem getD_tAdd {β γ : List ℕ} (h : β.length = γ.length) (i : ℕ) :
    (tAdd β γ).getD i 0 = β.getD i 0 + γ.getD i 0 := by
  simp only [tAdd, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
  rcases lt_or_ge i β.length with hi | hi
  · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi)]
    rfl
  · rw [List.getElem?_eq_none hi, List.getElem?_eq_none (h ▸ hi)]
    rfl

theorem getD_zeroVec (d i : ℕ) : (zeroVec d).getD i 0 = 0 := by
  simp [zeroVec, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

theorem getD_unitVec (d l i : ℕ) : (unitVec d l).getD i 0 = if i < d ∧ i = l then 1 else 0 := by
  simp only [unitVec, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < d
  · simp [hi]
  · simp [hi]

theorem sum_tAdd {β γ : List ℕ} (h : β.length = γ.length) : (tAdd β γ).sum = β.sum + γ.sum := by
  induction β generalizing γ with
  | nil =>
    cases γ with
    | nil => rfl
    | cons _ _ => simp at h
  | cons b β ih =>
    cases γ with
    | nil => simp at h
    | cons c γ =>
      simp only [List.length_cons, add_left_inj] at h
      simp only [tAdd, List.zipWith_cons_cons, List.sum_cons] at ih ⊢
      rw [ih h]
      ring

theorem sum_unitVec {d l : ℕ} (hl : l < d) : (unitVec d l).sum = 1 := by
  rw [unitVec, ← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Finset.sum_ite_eq']
  simp [hl]

theorem sum_zeroVec (d : ℕ) : (zeroVec d).sum = 0 := by simp [zeroVec]

/-! ### Keys and their monomials -/

/-- A key: the exponents of the coordinates and the sorted indices of the site variables. -/
abbrev Key : Type := List ℕ × List ℕ

/-- A term of a sparse polynomial in the coordinates and the sites. -/
abbrev Term : Type := Key × ℚ

/-- The monomial of a key, as an exponent function on `Fin d ⊕ ℕ`. -/
noncomputable def keyFin (d : ℕ) (κ : Key) : Fin d ⊕ ℕ →₀ ℕ :=
  Finsupp.mapDomain Sum.inl (toFin d κ.1) + (κ.2.map fun j ↦ Finsupp.single (Sum.inr j) 1).sum

theorem keyFin_inl (d : ℕ) (κ : Key) (l : Fin d) : keyFin d κ (Sum.inl l) = κ.1.getD l 0 := by
  rw [keyFin, Finsupp.add_apply,
    Finsupp.mapDomain_apply_of_injective Sum.inl_injective (toFin d κ.1) l, toFin_apply]
  suffices h : ∀ π : List ℕ, (π.map fun j ↦ Finsupp.single (Sum.inr j) 1).sum
      (Sum.inl l : Fin d ⊕ ℕ) = 0 by rw [h, add_zero]
  intro π
  induction π with
  | nil => rfl
  | cons j π ih => simp [ih]

theorem keyFin_inr (d : ℕ) (κ : Key) (j : ℕ) : keyFin d κ (Sum.inr j) = κ.2.count j := by
  rw [keyFin, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range, zero_add]
  · induction κ.2 with
    | nil => rfl
    | cons i π ih =>
      simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.count_cons,
        Finsupp.single_apply, Sum.inr.injEq, beq_iff_eq]
      split_ifs <;> simp_all [eq_comm, add_comm]
  · simp

/-- A key is valid when its exponent vector has length `d` and its site list is sorted. -/
def ValidKey (d : ℕ) (κ : Key) : Prop := κ.1.length = d ∧ κ.2.Pairwise (· ≤ ·)

theorem keyFin_inj {d : ℕ} {κ κ' : Key} (hκ : ValidKey d κ) (hκ' : ValidKey d κ')
    (h : keyFin d κ = keyFin d κ') : κ = κ' := by
  obtain ⟨β, π⟩ := κ
  obtain ⟨β', π'⟩ := κ'
  have h1 : β = β' := by
    refine toFin_inj hκ.1 hκ'.1 (Finsupp.ext fun l ↦ ?_)
    have := congrArg (fun f ↦ f (Sum.inl l)) h
    simpa only [keyFin_inl, toFin_apply] using this
  have h2 : π = π' := by
    refine List.Perm.eq_of_pairwise' hκ.2 hκ'.2 (List.perm_iff_count.2 fun j ↦ ?_)
    have := congrArg (fun f ↦ f (Sum.inr j)) h
    simpa only [keyFin_inr] using this
  rw [h1, h2]

theorem keyFin_tAdd {d : ℕ} {β γ : List ℕ} (hβ : β.length = d) (hγ : γ.length = d)
    (π : List ℕ) : keyFin d (tAdd β γ, π) = keyFin d (β, []) + keyFin d (γ, π) := by
  ext (l | j)
  · simp only [Finsupp.add_apply, keyFin_inl, getD_tAdd (hβ.trans hγ.symm)]
  · simp [Finsupp.add_apply, keyFin_inr]

theorem keyFin_orderedInsert (d : ℕ) (β : List ℕ) (i : ℕ) (π : List ℕ) :
    keyFin d (β, π.orderedInsert (· ≤ ·) i) = keyFin d (β, π) + Finsupp.single (Sum.inr i) 1 := by
  rw [keyFin, keyFin, add_assoc]
  congr 1
  rw [((List.perm_orderedInsert _ i π).map _).sum_eq, List.map_cons, List.sum_cons, add_comm]

/-- A sum over a list without repetitions of a function supported on one of its entries. -/
theorem sum_map_ite_of_nodup {α M : Type*} [DecidableEq α] [AddCommMonoid M] {l : List α}
    (hl : l.Nodup) {a : α} (ha : a ∈ l) (f : α → M) :
    (l.map fun x ↦ if a = x then f x else 0).sum = f a := by
  rw [← List.sum_toFinset _ hl, Finset.sum_ite_eq, ite_eq_left (List.mem_toFinset.2 ha)]

/-! ### Sparse polynomials -/

section Denot

variable (K : Type*) [Field K] (d : ℕ)

/-- The polynomial of a list of terms. -/
noncomputable def denot (g : List Term) : MvPolynomial (Fin d ⊕ ℕ) K :=
  (g.map fun t ↦ monomial (keyFin d t.1) ((t.2 : ℚ) : K)).sum

/-- The total coefficient of the key `κ` in a list of terms. -/
def coefAt (g : List Term) (κ : Key) : ℚ := ((g.filter fun t ↦ decide (t.1 = κ)).map Prod.snd).sum

variable {K d}

@[simp] theorem denot_nil : denot K d [] = 0 := rfl

theorem denot_cons (t : Term) (g : List Term) :
    denot K d (t :: g) = monomial (keyFin d t.1) ((t.2 : ℚ) : K) + denot K d g := by
  simp [denot]

theorem denot_append (g g' : List Term) : denot K d (g ++ g') = denot K d g + denot K d g' := by
  simp [denot]

theorem coefAt_cons (t : Term) (g : List Term) (κ : Key) :
    coefAt (t :: g) κ = (if t.1 = κ then t.2 else 0) + coefAt g κ := by
  simp only [coefAt, List.filter_cons]
  split_ifs with h <;> simp_all

theorem coefAt_append (g g' : List Term) (κ : Key) :
    coefAt (g ++ g') κ = coefAt g κ + coefAt g' κ := by
  simp [coefAt]

variable [CharZero K]

/-- The coefficient of the monomial of `κ` is `coefAt`, when no other key of the list has the same
monomial. -/
theorem coeff_denot {g : List Term} {κ : Key}
    (h : ∀ t ∈ g, keyFin d t.1 = keyFin d κ → t.1 = κ) :
    (denot K d g).coeff (keyFin d κ) = ((coefAt g κ : ℚ) : K) := by
  induction g with
  | nil => simp [coefAt]
  | cons t g ih =>
    rw [denot_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial, coefAt_cons,
      Rat.cast_add, ih fun t' ht' ↦ h t' (List.mem_cons_of_mem _ ht')]
    congr 1
    by_cases ht : t.1 = κ
    · simp [ht]
    · have : keyFin d t.1 ≠ keyFin d κ := fun he ↦ ht (h t List.mem_cons_self he)
      simp [ht, this]

/-- A list of terms is the combination of the monomials of a list of keys covering it, without
repetition, with coefficients `coefAt`. -/
theorem denot_eq_sum_keys {g : List Term} {keys : List Key} (hk : keys.Nodup)
    (hg : ∀ t ∈ g, t.1 ∈ keys) :
    denot K d g = (keys.map fun κ ↦ monomial (keyFin d κ) ((coefAt g κ : ℚ) : K)).sum := by
  induction g with
  | nil => simp [coefAt]
  | cons t g ih =>
    rw [denot_cons, ih fun t' ht' ↦ hg t' (List.mem_cons_of_mem _ ht')]
    simp only [coefAt_cons, Rat.cast_add, map_add, List.sum_map_add]
    congr 1
    have hmem := hg t List.mem_cons_self
    have hfun : (fun κ ↦ monomial (keyFin d κ) (((if t.1 = κ then t.2 else 0 : ℚ)) : K)) =
        fun κ ↦ if t.1 = κ then monomial (keyFin d t.1) ((t.2 : ℚ) : K) else 0 := by
      funext κ
      split_ifs with hκ <;> simp [hκ]
    rw [hfun, sum_map_ite_of_nodup hk hmem]

end Denot

/-! ### Sparse univariate polynomials -/

theorem sparseCoeff_cons {R : Type*} [AddCommMonoid R] (p : ℕ × R) (l : List (ℕ × R)) (e : ℕ) :
    sparseCoeff (p :: l) e = (if p.1 = e then p.2 else 0) + sparseCoeff l e := by
  unfold sparseCoeff
  by_cases h : p.1 = e <;> simp [h]

/-- The coefficients of a sparse polynomial. -/
theorem coeff_sparsePoly {R : Type*} [Semiring R] (l : List (ℕ × R)) (e : ℕ) :
    (sparsePoly l).coeff e = sparseCoeff l e := by
  induction l with
  | nil => simp [sparsePoly, sparseCoeff]
  | cons p l ih =>
    have h : sparsePoly (p :: l) = Polynomial.C p.2 * Polynomial.X ^ p.1 + sparsePoly l := by
      simp [sparsePoly]
    rw [h, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ih, sparseCoeff_cons]
    by_cases hp : p.1 = e
    · simp [hp]
    · simp [hp, Ne.symm hp]

/-- A sparse coefficient at an exponent that is not listed is zero. -/
theorem sparseCoeff_eq_zero {R : Type*} [AddCommMonoid R] {l : List (ℕ × R)} {e : ℕ}
    (h : e ∉ l.map Prod.fst) : sparseCoeff l e = 0 := by
  unfold sparseCoeff
  rw [List.filter_eq_nil_iff.2 (fun p hp ↦ by
    simp only [decide_eq_true_eq]
    rintro rfl
    exact h (List.mem_map_of_mem hp))]
  rfl

end Turnpike.Decode.Impl
