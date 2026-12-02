module

public import Turnpike.Setup.LiftVec
public import Background.Arith.Data
public import Mathlib.Data.List.GetD

/-!
# The system (4.1) as sparse equations (Lemma 4.1, first part)

The matrix `G` of the algorithm is `|C|² × |C|²` with natural-number indices, numbered by
`idxEquiv`: the flat index `p` stands for `(c[p / |C|], c[p % |C|])`, `c` the candidate sites in
increasing order (`rowSite`, `colSite`). Each condition of `𝒜` is a linear equation in the entries
of `G` whose coefficient at `(p, q)` depends only on the four sites of `p` and `q`; `eqOf c κ r`
lists the equation `∑_{p, q} κ(u, v, s, t) G_{pq} = r` over all index pairs, and
`holds_eqOf` reads it as the same sum over `I × I`.

The system `sysOf c L hs` consists of the following equations, where `E` lists the exponents
`u + t` (`u, t ∈ C`) and the exponents of `h` (`expList`), so that every coefficient of `N_G`,
`J_G`, `b_G` and `h` outside `E` vanishes:

* `[z^a w^b] N_G = h_a h_b` and `[z^a w^b] J_G = [z^a] b_G · h_b` for `a, b ∈ E`;
* `[z^a] b_G = 0` for `a ∈ E` with `h_a = 0`;
* `[z^a] b_G = [z^{2L - a}] b_G` for `a ∈ E` with `a ≤ 2L`;
* `[z^0] b_G = [z^{2L}] b_G = 0`.

Here `hs` is the sparse list `hSparse D` of `h` (`sparseCoeff_hSparse_eq`). Symmetry and the
trace are imposed by `InAff` itself. `inAff_sysOf_iff` shows that these equations cut out exactly
`𝒜` over any field of characteristic zero, using `inSlice_iff_exps` (it suffices to compare
coefficients on `E`).
-/

@[expose] public section

open Background

namespace Turnpike.Setup

open Polynomial Finset Matrix

/-! ### Flat indices -/

namespace Impl

/-- The first site of a flat index. -/
def rowSite (c : List ℕ) (p : ℕ) : ℕ := c.getD (p / c.length) 0

/-- The second site of a flat index. -/
def colSite (c : List ℕ) (p : ℕ) : ℕ := c.getD (p % c.length) 0

/-- All pairs of flat indices `(p, q)`, `p, q < |c|²`. -/
def flatPairs (c : List ℕ) : List (ℕ × ℕ) :=
  (List.range (c.length * c.length)).flatMap fun p ↦
    (List.range (c.length * c.length)).map fun q ↦ (p, q)

/-- The equation `∑_{p, q} κ(u, v, s, t) G_{pq} = r`, where `(u, v)` and `(s, t)` are the sites of
`p` and `q`. -/
def eqOf (c : List ℕ) (κ : ℕ → ℕ → ℕ → ℕ → ℚ) (r : ℚ) : MatEq :=
  ((flatPairs c).map fun pq ↦
    (pq, κ (rowSite c pq.1) (colSite c pq.1) (rowSite c pq.2) (colSite c pq.2)), r)

/-! ### The equations -/

/-- The coefficient of `G_{ij}` in `[z^a w^b] N_G`. -/
def ngCoef (a b u v s t : ℕ) : ℚ := if u + t = a ∧ v + s = b then 1 else 0

/-- The coefficient of `G_{ij}` in `[z^a] b_G`. -/
def bCoef (a u v s t : ℕ) : ℚ := if v = 0 ∧ s = 0 ∧ u + t = a then (u : ℚ) - t else 0

/-- The coefficient of `G_{ij}` in `[z^a w^b] J_G - hb · [z^a] b_G`. -/
def jgCoef (hb : ℚ) (a b u v s t : ℕ) : ℚ :=
  (if u + t = a ∧ v + s = b then (u : ℚ) - t else 0) - hb * bCoef a u v s t

/-- The exponents that can carry a nonzero coefficient: sums of two sites, and the exponents of
the sparse list `hs` of `h`. -/
def expList (c : List ℕ) (hs : List (ℕ × ℤ)) : List ℕ :=
  (c.flatMap fun u ↦ c.map fun t ↦ u + t) ++ hs.map Prod.fst

/-- The sparse list of `h`: `(L, n)` and `(L + d, 1)`, `(L - d, 1)` for each distance `d`. -/
def hSparse (D : List ℕ) : List (ℕ × ℤ) :=
  (diam D, (numPoints D : ℤ)) :: D.flatMap fun d ↦ [(diam D + d, 1), (diam D - d, 1)]

/-- The system (4.1) on `|c|² × |c|²` matrices, for sites `c`, diameter `L` and the sparse list
`hs` of `h`. -/
def sysOf (c : List ℕ) (L : ℕ) (hs : List (ℕ × ℤ)) : MatSys :=
  ((expList c hs).flatMap fun a ↦ (expList c hs).map fun b ↦
    eqOf c (ngCoef a b) (((sparseCoeff hs a : ℤ) : ℚ) * ((sparseCoeff hs b : ℤ) : ℚ))) ++
  ((expList c hs).flatMap fun a ↦ (expList c hs).map fun b ↦
    eqOf c (jgCoef ((sparseCoeff hs b : ℤ) : ℚ) a b) 0) ++
  ((expList c hs).map fun a ↦
    eqOf c (fun u v s t ↦ if sparseCoeff hs a = 0 then bCoef a u v s t else 0) 0) ++
  ((expList c hs).map fun a ↦
    eqOf c (fun u v s t ↦ if a ≤ 2 * L then bCoef a u v s t - bCoef (2 * L - a) u v s t
      else 0) 0) ++
  [eqOf c (bCoef 0) 0, eqOf c (bCoef (2 * L)) 0]

end Impl

open Impl

/-! ### Reading flat indices -/

variable {D : List ℕ}

theorem length_candList (D : List ℕ) : (candList D).length = (candSet D).card :=
  Finset.length_sort _

theorem getD_candList (D : List ℕ) (k : Fin (candSet D).card) :
    (candList D).getD k 0 = ((candSet D).orderIsoOfFin rfl k : ℕ) := by
  rw [List.getD_eq_getElem _ _ (by rw [length_candList]; exact k.isLt)]
  rfl

theorem idxEquiv_val (i : Idx D) : ((idxEquiv D i : ℕ)) =
    (((candSet D).orderIsoOfFin rfl).symm i.2 : ℕ) +
      (candSet D).card * (((candSet D).orderIsoOfFin rfl).symm i.1 : ℕ) :=
  rfl

theorem rowSite_idxEquiv (i : Idx D) : rowSite (candList D) (idxEquiv D i) = i.1 := by
  rw [rowSite, idxEquiv_val, length_candList, Nat.add_mul_div_left _ _
    (Fin.pos (((candSet D).orderIsoOfFin rfl).symm i.1)),
    Nat.div_eq_of_lt (((candSet D).orderIsoOfFin rfl).symm i.2).isLt, zero_add, getD_candList]
  simp

theorem colSite_idxEquiv (i : Idx D) : colSite (candList D) (idxEquiv D i) = i.2 := by
  rw [colSite, idxEquiv_val, length_candList, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (((candSet D).orderIsoOfFin rfl).symm i.2).isLt, getD_candList]
  simp

theorem sum_map_flatMap {α β M : Type*} [AddCommMonoid M] (l : List α) (g : α → List β)
    (F : β → M) : (((l.flatMap g).map F).sum) = (l.map fun a ↦ ((g a).map F).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

theorem sum_range_list {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
  rw [sum_eq_multiset_sum]
  rfl

/-- A sum over all pairs of flat indices, as a sum over `I × I`. -/
theorem sum_flatPairs {K : Type*} [AddCommMonoid K]
    (F : ℕ → ℕ → K) : ((flatPairs (candList D)).map fun pq ↦ F pq.1 pq.2).sum =
      ∑ i : Idx D, ∑ j : Idx D, F (idxEquiv D i) (idxEquiv D j) := by
  rw [flatPairs, sum_map_flatMap, length_candList]
  simp only [List.map_map, Function.comp_def, sum_range_list]
  rw [sum_range, ← Equiv.sum_comp (idxEquiv D)]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_range, ← Equiv.sum_comp (idxEquiv D)]

/-- The equation `eqOf c κ r`, read as a sum over `I × I`. -/
theorem holds_eqOf {K : Type*} [Field K]
    (κ : ℕ → ℕ → ℕ → ℕ → ℚ) (r : ℚ)
    (G : Matrix (Fin ((candSet D).card * (candSet D).card))
      (Fin ((candSet D).card * (candSet D).card)) K) :
    (eqOf (candList D) κ r).Holds G ↔
      ∑ i : Idx D, ∑ j : Idx D, (κ i.1 i.2 j.1 j.2 : K) *
        G.submatrix (idxEquiv D) (idxEquiv D) i j = (r : K) := by
  unfold MatEq.Holds eqOf
  simp only [List.map_map, Function.comp_def]
  rw [sum_flatPairs (fun p q ↦ (κ (rowSite (candList D) p) (colSite (candList D) p)
    (rowSite (candList D) q) (colSite (candList D) q) : K) * entryD G p q)]
  simp only [rowSite_idxEquiv, colSite_idxEquiv, submatrix_apply]
  refine Eq.congr_left (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_)
  rw [entryD, dite_eq_left ⟨(idxEquiv D i).isLt, (idxEquiv D j).isLt⟩]

/-! ### The sparse list of `h` -/

theorem sparseCoeff_nil {R : Type*} [AddCommMonoid R] (e : ℕ) :
    sparseCoeff ([] : List (ℕ × R)) e = 0 := rfl

theorem sparseCoeff_cons {R : Type*} [AddCommMonoid R] (p : ℕ × R) (l : List (ℕ × R)) (e : ℕ) :
    sparseCoeff (p :: l) e = (if p.1 = e then p.2 else 0) + sparseCoeff l e := by
  unfold sparseCoeff
  rw [List.filter_cons]
  by_cases h : p.1 = e <;> simp [h]

theorem sparseCoeff_append {R : Type*} [AddCommMonoid R] (l l' : List (ℕ × R)) (e : ℕ) :
    sparseCoeff (l ++ l') e = sparseCoeff l e + sparseCoeff l' e := by
  simp [sparseCoeff, List.filter_append]

theorem sparseCoeff_hSparse_eq (D : List ℕ) (e : ℕ) :
    sparseCoeff (hSparse D) e = (hPoly D).coeff e := by
  rw [coeff_hPoly, hSparse, sparseCoeff_cons]
  congr 1
  · simp only [eq_comm]
  · generalize diam D = L
    induction D with
    | nil => rfl
    | cons d D ih =>
      rw [List.flatMap_cons, sparseCoeff_append, ih, List.map_cons, List.sum_cons,
        sparseCoeff_cons, sparseCoeff_cons, sparseCoeff_nil]
      simp only [eq_comm (a := e)]
      ring

/-- The exponents of `h` appear in its sparse list. -/
theorem mem_map_fst_of_sparseCoeff_ne_zero {R : Type*} [AddCommMonoid R] {l : List (ℕ × R)}
    {e : ℕ} (h : sparseCoeff l e ≠ 0) : e ∈ l.map Prod.fst := by
  by_contra hmem
  apply h
  unfold sparseCoeff
  rw [List.filter_eq_nil_iff.2 fun p hp ↦ ?_]
  · rfl
  · simp only [decide_eq_true_eq]
    rintro rfl
    exact hmem (List.mem_map_of_mem hp)

/-! ### The coefficients of the equations -/

variable {K : Type*} [Field K] [CharZero K]

theorem sum_bCoef (G : Matrix (Idx D) (Idx D) K) (a : ℕ) :
    ∑ i : Idx D, ∑ j : Idx D, (bCoef a i.1 i.2 j.1 j.2 : K) * G i j = (bGPoly D G).coeff a := by
  rw [coeff_bGPoly]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  unfold bCoef
  split_ifs <;> push_cast <;> simp

omit [CharZero K] in
theorem sum_ngCoef (G : Matrix (Idx D) (Idx D) K) (a b : ℕ) :
    ∑ i : Idx D, ∑ j : Idx D, (ngCoef a b i.1 i.2 j.1 j.2 : K) * G i j = NG D G a b := by
  rw [NG]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  unfold ngCoef
  split_ifs <;> simp

theorem sum_jgCoef (G : Matrix (Idx D) (Idx D) K) (hb : ℚ) (a b : ℕ) :
    ∑ i : Idx D, ∑ j : Idx D, (jgCoef hb a b i.1 i.2 j.1 j.2 : K) * G i j =
      JG D G a b - (hb : K) * (bGPoly D G).coeff a := by
  rw [← sum_bCoef, JG, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  unfold jgCoef
  split_ifs <;> push_cast <;> ring

/-! ### Exponent lists -/

theorem add_mem_expList {u t : ℕ} (hu : u ∈ candSet D) (ht : t ∈ candSet D) :
    u + t ∈ expList (candList D) (hSparse D) := by
  have hu' : u ∈ candList D := (Finset.mem_sort _).2 hu
  have ht' : t ∈ candList D := (Finset.mem_sort _).2 ht
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨u, hu', List.mem_map.2 ⟨t, ht', rfl⟩⟩)

theorem mem_expList_of_coeff_ne_zero {a : ℕ} (h : (hPoly D).coeff a ≠ 0) :
    a ∈ expList (candList D) (hSparse D) :=
  List.mem_append_right _ (mem_map_fst_of_sparseCoeff_ne_zero (by rwa [sparseCoeff_hSparse_eq]))

theorem coeff_hPoly_eq_zero_of_not_mem {a : ℕ} (h : a ∉ expList (candList D) (hSparse D)) :
    (hPoly D).coeff a = 0 := by
  by_contra h'
  exact h (mem_expList_of_coeff_ne_zero h')

omit [CharZero K] in
theorem NG_eq_zero_of_not_mem (G : Matrix (Idx D) (Idx D) K) {a b : ℕ}
    (h : a ∉ expList (candList D) (hSparse D) ∨ b ∉ expList (candList D) (hSparse D)) :
    NG D G a b = 0 := by
  rw [NG]
  refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ite_eq_right fun hc ↦ ?_
  rcases h with h | h
  · exact h (hc.1 ▸ add_mem_expList i.1.property j.2.property)
  · exact h (hc.2 ▸ add_mem_expList i.2.property j.1.property)

omit [CharZero K] in
theorem JG_eq_zero_of_not_mem (G : Matrix (Idx D) (Idx D) K) {a b : ℕ}
    (h : a ∉ expList (candList D) (hSparse D) ∨ b ∉ expList (candList D) (hSparse D)) :
    JG D G a b = 0 := by
  rw [JG]
  refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ite_eq_right fun hc ↦ ?_
  rcases h with h | h
  · exact h (hc.1 ▸ add_mem_expList i.1.property j.2.property)
  · exact h (hc.2 ▸ add_mem_expList i.2.property j.1.property)

omit [CharZero K] in
theorem coeff_bGPoly_eq_zero_of_not_mem (G : Matrix (Idx D) (Idx D) K) {a : ℕ}
    (h : a ∉ expList (candList D) (hSparse D)) : (bGPoly D G).coeff a = 0 := by
  rw [coeff_bGPoly]
  refine sum_eq_zero fun i _ ↦ sum_eq_zero fun j _ ↦ ite_eq_right fun hc ↦ ?_
  exact h (hc.2.2 ▸ add_mem_expList i.1.property j.2.property)

omit [CharZero K] in
/-- `𝒜` is cut out by comparing coefficients on the exponent list only. -/
theorem inSlice_iff_exps (G : Matrix (Idx D) (Idx D) K) :
    InSlice D G ↔ G.IsSymm ∧
      (∀ a ∈ expList (candList D) (hSparse D), ∀ b ∈ expList (candList D) (hSparse D),
        NG D G a b = ((hPoly D).coeff a : K) * ((hPoly D).coeff b : K)) ∧
      (∀ a ∈ expList (candList D) (hSparse D), ∀ b ∈ expList (candList D) (hSparse D),
        JG D G a b = (bGPoly D G).coeff a * ((hPoly D).coeff b : K)) ∧
      G.trace = (numPoints D : K) ^ 2 ∧
      (∀ a ∈ expList (candList D) (hSparse D), (hPoly D).coeff a = 0 →
        (bGPoly D G).coeff a = 0) ∧
      (∀ a ∈ expList (candList D) (hSparse D), a ≤ 2 * diam D →
        (bGPoly D G).coeff a = (bGPoly D G).coeff (2 * diam D - a)) ∧
      (bGPoly D G).coeff 0 = 0 ∧ (bGPoly D G).coeff (2 * diam D) = 0 := by
  constructor
  · rintro ⟨hS, hN, hJ, hT, hsupp, hsym, h0, hL⟩
    refine ⟨hS, fun a _ b _ ↦ hN a b, fun a _ b _ ↦ hJ a b, hT, fun a _ ha ↦ ?_,
      fun a _ ↦ hsym a, h0, hL⟩
    by_contra hne
    exact hsupp a hne ha
  · rintro ⟨hS, hN, hJ, hT, hsupp, hsym, h0, hL⟩
    refine ⟨hS, fun a b ↦ ?_, fun a b ↦ ?_, hT, fun a ha ↦ ?_, fun a ha ↦ ?_, h0, hL⟩
    · by_cases hab : a ∈ expList (candList D) (hSparse D) ∧ b ∈ expList (candList D) (hSparse D)
      · exact hN a hab.1 b hab.2
      · rw [NG_eq_zero_of_not_mem G (not_and_or.1 hab)]
        rcases not_and_or.1 hab with h | h
        · rw [coeff_hPoly_eq_zero_of_not_mem h]; simp
        · rw [coeff_hPoly_eq_zero_of_not_mem h]; simp
    · by_cases hab : a ∈ expList (candList D) (hSparse D) ∧ b ∈ expList (candList D) (hSparse D)
      · exact hJ a hab.1 b hab.2
      · rw [JG_eq_zero_of_not_mem G (not_and_or.1 hab)]
        rcases not_and_or.1 hab with h | h
        · rw [coeff_bGPoly_eq_zero_of_not_mem G h]; simp
        · rw [coeff_hPoly_eq_zero_of_not_mem h]; simp
    · have haE : a ∈ expList (candList D) (hSparse D) := by
        by_contra h
        exact ha (coeff_bGPoly_eq_zero_of_not_mem G h)
      exact fun h ↦ ha (hsupp a haE h)
    · by_cases haE : a ∈ expList (candList D) (hSparse D)
      · exact hsym a haE ha
      by_cases haE' : 2 * diam D - a ∈ expList (candList D) (hSparse D)
      · have := hsym _ haE' (Nat.sub_le _ _)
        rw [Nat.sub_sub_self ha] at this
        exact this.symm
      · rw [coeff_bGPoly_eq_zero_of_not_mem G haE, coeff_bGPoly_eq_zero_of_not_mem G haE']

/-! ### The system -/

omit [Field K] [CharZero K] in
theorem isSymm_submatrix_iff {m : ℕ} {G : Matrix (Fin m) (Fin m) K} (e : Idx D ≃ Fin m) :
    (G.submatrix e e).IsSymm ↔ G.IsSymm := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix e⟩
  have := h.submatrix e.symm
  rwa [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at this

omit [CharZero K] in
theorem trace_submatrix_equiv {m : ℕ} (G : Matrix (Fin m) (Fin m) K) (e : Idx D ≃ Fin m) :
    (G.submatrix e e).trace = G.trace := by
  simp only [Matrix.trace, Matrix.diag, submatrix_apply]
  exact Equiv.sum_comp e fun p ↦ G p p

/-- **Lemma 4.1, first part**: the equations `sysOf` cut out `𝒜`. -/
theorem inAff_sysOf_iff
    (G : Matrix (Fin ((candSet D).card * (candSet D).card))
      (Fin ((candSet D).card * (candSet D).card)) K) :
    InAff ((candSet D).card * (candSet D).card) (numPoints D ^ 2)
        (sysOf (candList D) (diam D) (hSparse D)) G ↔
      InSlice D (G.submatrix (idxEquiv D) (idxEquiv D)) := by
  have hN : ∀ a b, (eqOf (candList D) (ngCoef a b) (((sparseCoeff (hSparse D) a : ℤ) : ℚ) *
      ((sparseCoeff (hSparse D) b : ℤ) : ℚ))).Holds G ↔
      NG D (G.submatrix (idxEquiv D) (idxEquiv D)) a b =
        ((hPoly D).coeff a : K) * ((hPoly D).coeff b : K) := by
    intro a b
    rw [holds_eqOf, sum_ngCoef, sparseCoeff_hSparse_eq, sparseCoeff_hSparse_eq]
    push_cast
    rfl
  have hJ : ∀ a b, (eqOf (candList D) (jgCoef ((sparseCoeff (hSparse D) b : ℤ) : ℚ) a b)
      0).Holds G ↔ JG D (G.submatrix (idxEquiv D) (idxEquiv D)) a b =
        (bGPoly D (G.submatrix (idxEquiv D) (idxEquiv D))).coeff a * ((hPoly D).coeff b : K) := by
    intro a b
    rw [holds_eqOf, sum_jgCoef, sparseCoeff_hSparse_eq]
    push_cast
    rw [sub_eq_zero, mul_comm ((hPoly D).coeff b : K)]
  have hB : ∀ a, (eqOf (candList D) (bCoef a) 0).Holds G ↔
      (bGPoly D (G.submatrix (idxEquiv D) (idxEquiv D))).coeff a = 0 := by
    intro a
    rw [holds_eqOf, sum_bCoef]
    push_cast
    rfl
  have hS : ∀ a, (eqOf (candList D) (fun u v s t ↦ if sparseCoeff (hSparse D) a = 0 then
      bCoef a u v s t else 0) 0).Holds G ↔
      ((hPoly D).coeff a = 0 → (bGPoly D (G.submatrix (idxEquiv D) (idxEquiv D))).coeff a = 0) := by
    intro a
    rw [sparseCoeff_hSparse_eq]
    by_cases h : (hPoly D).coeff a = 0
    · simp only [h, ite_true, true_implies]
      exact hB a
    · rw [holds_eqOf]
      simp [h]
  have hY : ∀ a, (eqOf (candList D) (fun u v s t ↦ if a ≤ 2 * diam D then
      bCoef a u v s t - bCoef (2 * diam D - a) u v s t else 0) 0).Holds G ↔
      (a ≤ 2 * diam D → (bGPoly D (G.submatrix (idxEquiv D) (idxEquiv D))).coeff a =
        (bGPoly D (G.submatrix (idxEquiv D) (idxEquiv D))).coeff (2 * diam D - a)) := by
    intro a
    rw [holds_eqOf]
    by_cases h : a ≤ 2 * diam D
    · simp only [h, ite_true, true_implies]
      push_cast
      simp only [sub_mul, sum_sub_distrib, sum_bCoef]
      exact sub_eq_zero
    · simp [h]
  unfold InAff
  rw [inSlice_iff_exps, isSymm_submatrix_iff, trace_submatrix_equiv]
  simp only [sysOf, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_map,
    List.forall_mem_cons, hN, hJ, hS, hY, hB, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, Nat.cast_pow]
  constructor
  · rintro ⟨hS, hT, ⟨⟨⟨hN, hJ⟩, hsupp⟩, hsym⟩, h0, hL⟩
    exact ⟨hS, hN, hJ, hT, hsupp, hsym, h0, hL⟩
  · rintro ⟨hS, hN, hJ, hT, hsupp, hsym, h0, hL⟩
    exact ⟨hS, hT, ⟨⟨⟨hN, hJ⟩, hsupp⟩, hsym⟩, h0, hL⟩

end Turnpike.Setup
