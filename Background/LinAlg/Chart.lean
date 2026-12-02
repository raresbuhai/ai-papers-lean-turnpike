module

public import Background.LinAlg.Indep

/-!
# Affine charts of solution sets

`chart r c A b` describes the solutions of `A x = b` (`A` read as an `r × c` matrix) by Gaussian
elimination, without running the elimination itself:

* the pivot rows `R` are the greedy basis of the rows of `A` (`chartRows`), so every row is a
  rational combination of the rows in `R`, which are linearly independent;
* the pivot columns `P` are the greedy basis of the columns of the `|R| × c` matrix `A_R`
  (`chartPiv`); as `A_R` has full row rank, they form a basis of `ℚ^|R|`, so `|P| = |R|` and the
  square block `B = A_{R,P}` is invertible (`Pivots.isUnit_block`);
* the free columns are the others; the particular solution `x₀` is `B⁻¹ b_R` on `P` and `0` off
  `P`, and the direction of a free column `f` is `e_f` minus `B⁻¹ A_{R,f}` on `P` (`solVec`,
  `dirVec`, with `B⁻¹` computed by `invAlg`);
* finally `A x₀ = b` is checked exactly (`checkSol`): if it fails there is no solution over any
  field of characteristic zero, since `b` would not satisfy the linear relations among the rows of
  `A` (`none_of_chart`).

The solutions are then exactly `x₀ + ∑ t_f d_f` (`spec_of_chart`): such vectors solve the system,
and the difference of a solution and the chart point with the same free coordinates is supported
on `P` and annihilated by `B`, hence zero (`Pivots.eq_zero`).

Everything is a composition of polynomial-time operations, so `chart_polytime` follows by `fun_prop`
from the certificates of `indepAlg` and `invAlg`.
-/

@[expose] public section

namespace Background.LinAlg.Impl

open Turing.MultiTapeTM Matrix

/-! ### The specification -/

/-- An affine chart `(x₀, dirs, free)` of a solution set: the solutions are
`x₀ + ∑ⱼ tⱼ dirs[j]`, and the coordinates at the indices `free[l]` are the parameters `t_l`. -/
abbrev ChartData : Type := QVec × List QVec × List ℕ

/-- `x` solves `A x = b` (`A` read as an `r × c` matrix, `b` as a vector of length `r`), over a
field `K` of characteristic zero. -/
def Solves {K : Type*} [Field K] [CharZero K] (r c : ℕ) (A : QMat) (b : QVec) (x : Fin c → K) :
    Prop :=
  (matOf r c A).map (fun q : ℚ ↦ (q : K)) *ᵥ x = fun i ↦ ((vecOf r b i : ℚ) : K)

/-! ### The algorithm -/

/-- The first `r` rows of `A`, each cut or padded to length `c`. -/
def rowsN (r c : ℕ) (A : QMat) : List QVec :=
  (List.range r).map fun i ↦ (List.range c).map fun j ↦ ent A i j

/-- The first `c` columns of the rows `R` of `A`. -/
def colsR (c : ℕ) (A : QMat) (R : List ℕ) : List QVec :=
  (List.range c).map fun j ↦ R.map fun i ↦ ent A i j

/-- The pivot rows: the greedy basis of the rows. -/
def chartRows (r c : ℕ) (A : QMat) : List ℕ := indepAlg c (rowsN r c A)

/-- The pivot columns: the greedy basis of the columns of the pivot rows. -/
def chartPiv (r c : ℕ) (A : QMat) : List ℕ :=
  indepAlg (chartRows r c A).length (colsR c A (chartRows r c A))

/-- The block of `A` on the rows `R` and the columns `P`. -/
def block (A : QMat) (R P : List ℕ) : QMat := R.map fun i ↦ P.map fun p ↦ ent A i p

/-- The inverse of the pivot block. -/
def chartInv (r c : ℕ) (A : QMat) : QMat :=
  invAlg (chartRows r c A).length (block A (chartRows r c A) (chartPiv r c A))

/-- The coordinate of `B⁻¹ rhs` at the pivot column `j`. -/
def pivVal (Binv : QMat) (P : List ℕ) (rhs : QVec) (j : ℕ) : ℚ :=
  ((List.range rhs.length).map fun l ↦ ent Binv (P.idxOf j) l * qget rhs l).sum

/-- The vector of length `c` equal to `B⁻¹ rhs` on the pivot columns and to `0` elsewhere. -/
def solVec (c : ℕ) (Binv : QMat) (P : List ℕ) (rhs : QVec) : QVec :=
  (List.range c).map fun j ↦ if j ∈ P then pivVal Binv P rhs j else 0

/-- The direction of the free column `f`: `e_f` minus `B⁻¹ A_{R,f}` on the pivot columns. -/
def dirVec (c : ℕ) (A : QMat) (R : List ℕ) (Binv : QMat) (P : List ℕ) (f : ℕ) : QVec :=
  (List.range c).map fun j ↦
    (if j = f then 1 else 0) - qget (solVec c Binv P (R.map fun i ↦ ent A i f)) j

/-- The free columns: the non-pivot columns. -/
def freeCols (c : ℕ) (P : List ℕ) : List ℕ := (List.range c).filter fun j ↦ j ∉ P

/-- Whether `x` solves `A x = b`. -/
def checkSol (r c : ℕ) (A : QMat) (b x : QVec) : Bool :=
  (List.range r).all fun i ↦ decide (dotN c (rget A i) x = qget b i)

/-- The chart from given pivot rows, pivot columns and inverse of the pivot block. -/
def chartWith (r c : ℕ) (A : QMat) (b : QVec) (R P : List ℕ) (Binv : QMat) :
    Option ChartData :=
  if checkSol r c A b (solVec c Binv P (R.map fun i ↦ qget b i)) then
    some (solVec c Binv P (R.map fun i ↦ qget b i), (freeCols c P).map (dirVec c A R Binv P),
      freeCols c P)
  else none

/-- An affine chart of the solutions of `A x = b`, or `none` if there are none. -/
def chart (r c : ℕ) (A : QMat) (b : QVec) : Option ChartData :=
  chartWith r c A b (chartRows r c A) (chartPiv r c A) (chartInv r c A)

/-! ### Reindexing sums -/

/-- A sum over `Fin c` of a function vanishing off a list of distinct indices is a sum over the
list. -/
theorem sum_fin_eq_sum_list {M : Type*} [AddCommMonoid M] {c : ℕ} {P : List ℕ} (hnd : P.Nodup)
    (hmem : ∀ p ∈ P, p < c) (G : ℕ → M) (hG : ∀ j < c, j ∉ P → G j = 0) :
    ∑ j : Fin c, G j = ∑ m ∈ Finset.range P.length, G (nget P m) := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ G j), ← Finset.sum_subset (s₁ := P.toFinset)
    (fun p hp ↦ Finset.mem_range.mpr (hmem p (List.mem_toFinset.mp hp)))
    (fun j hj hjP ↦ hG j (Finset.mem_range.mp hj) (by simpa using hjP)),
    List.sum_toFinset _ hnd, sum_map_list, ← Fin.sum_univ_eq_sum_range (fun m ↦ G (nget P m))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [nget_eq_getElem m.isLt]
  rfl

theorem matOf_listOfMat {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : matOf n n (listOfMat M) = M := by
  ext i j
  rw [matOf_apply, ent, listOfMat, rget_eq_getElem (by simp), qget_eq_getElem (by simp)]
  simp

/-! ### Rows and pivot columns -/

section Pivots

variable {r c : ℕ} {A : QMat}

theorem length_rowsN : (rowsN r c A).length = r := by simp [rowsN]

theorem length_colsR (R : List ℕ) : (colsR c A R).length = c := by simp [colsR]

theorem vecOf_rowsN {i : ℕ} (hi : i < r) :
    vecOf c ((rowsN r c A).getD i []) = fun j : Fin c ↦ ent A i j := by
  funext j
  change qget (rget (rowsN r c A) i) j = _
  rw [rowsN, rget_map_range _ hi, qget_map_range _ j.isLt]

theorem vecOf_colsR (R : List ℕ) {j : ℕ} (hj : j < c) :
    vecOf R.length ((colsR c A R).getD j []) = fun l : Fin R.length ↦ ent A R[l] j := by
  funext l
  change qget (rget (colsR c A R) j) l = _
  rw [colsR, rget_map_range _ hj, qget_map _ l.isLt]
  rfl

theorem mem_indepIdx {c' : ℕ} {vs : List QVec} {i : ℕ} (h : i ∈ indepIdx c' vs) :
    i < vs.length :=
  List.mem_range.mp (List.mem_filter.mp h).1

theorem nodup_indepIdx (c' : ℕ) (vs : List QVec) : (indepIdx c' vs).Nodup :=
  List.nodup_range.filter _

/-- The linear-algebra facts about pivot rows `R` and pivot columns `P` that the chart needs. -/
structure Pivots (r c : ℕ) (A : QMat) (R P : List ℕ) : Prop where
  rows_lt : ∀ i ∈ R, i < r
  cols_lt : ∀ p ∈ P, p < c
  nodup_cols : P.Nodup
  rows_li : LinearIndependent ℚ fun l : Fin R.length ↦ fun j : Fin c ↦ ent A R[l] j
  rows_span : ∀ i < r, (fun j : Fin c ↦ ent A i j) ∈
    Submodule.span ℚ (Set.range fun l : Fin R.length ↦ fun j : Fin c ↦ ent A R[l] j)
  cols_li : LinearIndependent ℚ fun m : Fin P.length ↦ fun l : Fin R.length ↦ ent A R[l] P[m]
  cols_span : Submodule.span ℚ (Set.range fun m : Fin P.length ↦ fun l : Fin R.length ↦
      ent A R[l] P[m]) =
    Submodule.span ℚ (Set.range fun j : Fin c ↦ fun l : Fin R.length ↦ ent A R[l] j)

theorem pivots_indepIdx :
    Pivots r c A (indepIdx c (rowsN r c A))
      (indepIdx (indepIdx c (rowsN r c A)).length (colsR c A (indepIdx c (rowsN r c A)))) := by
  set R := indepIdx c (rowsN r c A)
  set P := indepIdx R.length (colsR c A R)
  have hR : ∀ i ∈ R, i < r := fun i hi ↦ by
    have := mem_indepIdx hi
    rwa [length_rowsN] at this
  have hP : ∀ p ∈ P, p < c := fun p hp ↦ by
    have := mem_indepIdx hp
    rwa [length_colsR] at this
  refine ⟨hR, hP, nodup_indepIdx _ _, ?_, ?_, ?_, ?_⟩
  · convert linearIndependent_greedy c (rowsN r c A) using 1
    funext l
    exact (vecOf_rowsN (A := A) (hR _ (List.getElem_mem l.isLt))).symm
  · intro i hi
    have h := span_greedy c (rowsN r c A)
    have hfam : (fun l : Fin R.length ↦ fun j : Fin c ↦ ent A R[l] j) =
        fun k : Fin R.length ↦ vecOf c ((rowsN r c A).getD R[k] []) := by
      funext l
      exact (vecOf_rowsN (A := A) (hR _ (List.getElem_mem l.isLt))).symm
    rw [hfam, h]
    refine Submodule.subset_span ⟨⟨i, by rwa [length_rowsN]⟩, ?_⟩
    rw [← vecOf_rowsN hi, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
    rfl
  · convert linearIndependent_greedy R.length (colsR c A R) using 1
    funext m
    exact (vecOf_colsR (A := A) R (hP _ (List.getElem_mem m.isLt))).symm
  · have h := span_greedy R.length (colsR c A R)
    have hfam : (fun m : Fin P.length ↦ fun l : Fin R.length ↦ ent A R[l] P[m]) =
        fun k : Fin P.length ↦ vecOf R.length ((colsR c A R).getD P[k] []) := by
      funext m
      exact (vecOf_colsR (A := A) R (hP _ (List.getElem_mem m.isLt))).symm
    rw [hfam, h]
    congr 1
    ext v
    simp only [Set.mem_range]
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      have hj' : j < c := by rwa [length_colsR] at hj
      refine ⟨⟨j, hj'⟩, ?_⟩
      rw [← vecOf_colsR R hj', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
      rfl
    · rintro ⟨j, rfl⟩
      refine ⟨⟨j, by rw [length_colsR]; exact j.isLt⟩, ?_⟩
      rw [← vecOf_colsR R j.isLt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
      rfl

theorem chartRows_eq : chartRows r c A = indepIdx c (rowsN r c A) := indepAlg_eq _ _

theorem chartPiv_eq : chartPiv r c A =
    indepIdx (chartRows r c A).length (colsR c A (chartRows r c A)) := indepAlg_eq _ _

theorem pivots_chart : Pivots r c A (chartRows r c A) (chartPiv r c A) := by
  rw [chartPiv_eq, chartRows_eq]
  exact pivots_indepIdx

end Pivots

/-! ### The pivot block -/

section Block

variable {r c : ℕ} {A : QMat} {R P : List ℕ}

/-- The pivot block as a square matrix. -/
noncomputable def blockMat (A : QMat) (R P : List ℕ) : Matrix (Fin R.length) (Fin R.length) ℚ :=
  Matrix.of fun l m ↦ ent A (nget R l) (nget P m)

theorem Pivots.span_cols_eq_top (h : Pivots r c A R P) :
    Submodule.span ℚ (Set.range fun j : Fin c ↦ fun l : Fin R.length ↦ ent A R[l] j) = ⊤ := by
  have hrank := LinearIndependent.rank_matrix
    (M := Matrix.of fun (l : Fin R.length) (j : Fin c) ↦ ent A R[l] j) h.rows_li
  rw [← finrank_span_range_col, Fintype.card_fin] at hrank
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun]
  exact hrank

theorem Pivots.length_cols (h : Pivots r c A R P) : P.length = R.length := by
  have h1 := finrank_span_eq_card h.cols_li
  rw [h.cols_span, h.span_cols_eq_top, finrank_top, Module.finrank_fin_fun, Fintype.card_fin]
    at h1
  exact h1.symm

theorem Pivots.isUnit_block (h : Pivots r c A R P) : IsUnit (blockMat A R P) := by
  rw [← linearIndependent_col_iff_isUnit]
  have hlen := h.length_cols
  have := h.cols_li.comp (finCongr hlen.symm) (finCongr hlen.symm).injective
  convert this using 1
  funext m l
  simp only [blockMat, col_apply, of_apply, Function.comp_apply, finCongr_apply]
  rw [nget_eq_getElem l.isLt, nget_eq_getElem (by rw [hlen]; exact m.isLt)]
  rfl

theorem matOf_block (hlen : P.length = R.length) :
    matOf R.length R.length (block A R P) = blockMat A R P := by
  ext l m
  have hm : (m : ℕ) < P.length := by rw [hlen]; exact m.isLt
  rw [matOf_apply, ent, block, rget_map _ l.isLt, qget_map _ hm, blockMat, of_apply,
    nget_eq_getElem l.isLt, nget_eq_getElem hm]

theorem matOf_inv_block (hlen : P.length = R.length) :
    matOf R.length R.length (invAlg R.length (block A R P)) = (blockMat A R P)⁻¹ := by
  rw [invAlg_eq, inv, matOf_listOfMat, matOf_block hlen]

theorem Pivots.matOf_inv (h : Pivots r c A R P) :
    matOf R.length R.length (invAlg R.length (block A R P)) = (blockMat A R P)⁻¹ :=
  matOf_inv_block h.length_cols

/-- The vector `B⁻¹ rhs` placed on the columns `P` solves the rows `R`, for an invertible block
`B` (a square block on distinct columns). -/
theorem sum_solVec_of (hnd : P.Nodup) (hlt : ∀ p ∈ P, p < c) (hlen : P.length = R.length)
    (hunit : IsUnit (blockMat A R P)) {Binv : QMat}
    (hB : matOf R.length R.length Binv = (blockMat A R P)⁻¹) {rhs : QVec}
    (hrhs : rhs.length = R.length) (l : Fin R.length) :
    ∑ j : Fin c, ent A (nget R l) j * qget (solVec c Binv P rhs) j = qget rhs l := by
  have hsol (m : ℕ) (hm : m < P.length) :
      qget (solVec c Binv P rhs) (nget P m) =
        ((blockMat A R P)⁻¹ *ᵥ fun m : Fin R.length ↦ qget rhs m) ⟨m, hlen ▸ hm⟩ := by
    have hPm : nget P m ∈ P := by rw [nget_eq_getElem hm]; exact List.getElem_mem _
    rw [solVec, qget_map_range _ (hlt _ hPm), ite_eq_left hPm, pivVal, hrhs,
      sum_map_range, nget_eq_getElem hm, List.Nodup.idxOf_getElem hnd, ← hB]
    rfl
  rw [sum_fin_eq_sum_list hnd hlt
    (fun j ↦ ent A (nget R l) j * qget (solVec c Binv P rhs) j) (fun j hj hjP ↦ by
      rw [solVec, qget_map_range _ hj, ite_eq_right hjP, mul_zero])]
  have hBB : blockMat A R P *ᵥ ((blockMat A R P)⁻¹ *ᵥ fun m : Fin R.length ↦ qget rhs m) =
      fun m : Fin R.length ↦ qget rhs m := by
    rw [mulVec_mulVec, mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp hunit), one_mulVec]
  rw [show qget rhs l = (fun m : Fin R.length ↦ qget rhs m) l from rfl, ← hBB]
  change _ = ∑ m : Fin R.length,
    blockMat A R P l m * ((blockMat A R P)⁻¹ *ᵥ fun m : Fin R.length ↦ qget rhs m) m
  rw [sum_fin_eq_sum_range_finExt, show Finset.range P.length = Finset.range R.length by
    rw [hlen]]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' := Finset.mem_range.mp hm
  rw [finExt_of_lt _ hm', hsol m (hlen ▸ hm')]
  rfl

/-- The vector `B⁻¹ rhs` placed on the pivot columns solves the pivot rows. -/
theorem Pivots.sum_solVec (h : Pivots r c A R P) {Binv : QMat}
    (hB : matOf R.length R.length Binv = (blockMat A R P)⁻¹) {rhs : QVec}
    (hrhs : rhs.length = R.length) (l : Fin R.length) :
    ∑ j : Fin c, ent A (nget R l) j * qget (solVec c Binv P rhs) j = qget rhs l :=
  sum_solVec_of h.nodup_cols h.cols_lt h.length_cols h.isUnit_block hB hrhs l

end Block

/-! ### Solutions -/

section Solutions

variable {r c : ℕ} {A : QMat} {b : QVec} {R P : List ℕ} {Binv : QMat}

theorem solves_iff {K : Type*} [Field K] [CharZero K] (x : Fin c → K) :
    Solves r c A b x ↔ ∀ i : Fin r, ∑ j : Fin c, (ent A i j : K) * x j = (qget b i : K) := by
  rw [Solves, funext_iff]
  rfl

/-- Every row of `A` is a rational combination of the pivot rows, so every linear functional of
the rows is the same combination of its values on the pivot rows. -/
theorem Pivots.row_comb (h : Pivots r c A R P) {i : ℕ} (hi : i < r) :
    ∃ μ : Fin R.length → ℚ, ∀ (K : Type) [Field K] [CharZero K] (v : Fin c → K),
      ∑ j : Fin c, (ent A i j : K) * v j =
        ∑ l, (μ l : K) * ∑ j : Fin c, (ent A (nget R l) j : K) * v j := by
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (h.rows_span i hi)
  refine ⟨μ, fun K _ _ v ↦ ?_⟩
  have hent (j : Fin c) : ent A i j = ∑ l, μ l * ent A (nget R l) j := by
    have := congrFun hμ j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [nget_eq_getElem l.isLt]
    rfl
  simp only [hent, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The particular solution solves the pivot rows. -/
theorem Pivots.sum_x0 (h : Pivots r c A R P)
    (hB : matOf R.length R.length Binv = (blockMat A R P)⁻¹) (l : Fin R.length) :
    ∑ j : Fin c, ent A (nget R l) j * qget (solVec c Binv P (R.map fun i ↦ qget b i)) j =
      qget b (nget R l) := by
  rw [h.sum_solVec hB (by simp), qget_map _ l.isLt, nget_eq_getElem l.isLt]

theorem sum_ent_mul_ite {i f : ℕ} (hf : f < c) :
    ∑ j : Fin c, ent A i j * (if (j : ℕ) = f then 1 else 0) = ent A i f := by
  rw [Finset.sum_eq_single ⟨f, hf⟩ (fun j _ hj ↦ by
    rw [ite_eq_right (fun h ↦ hj (Fin.ext h)), mul_zero]) (by simp)]
  simp

/-- The direction of a free column solves the homogeneous pivot rows. -/
theorem Pivots.sum_dir (h : Pivots r c A R P)
    (hB : matOf R.length R.length Binv = (blockMat A R P)⁻¹) {f : ℕ} (hf : f < c)
    (l : Fin R.length) :
    ∑ j : Fin c, ent A (nget R l) j * qget (dirVec c A R Binv P f) j = 0 := by
  have hs := h.sum_solVec hB (rhs := R.map fun i ↦ ent A i f) (by simp) l
  rw [qget_map _ l.isLt, ← nget_eq_getElem l.isLt] at hs
  have hd (j : Fin c) : qget (dirVec c A R Binv P f) j = (if (j : ℕ) = f then 1 else 0) -
      qget (solVec c Binv P (R.map fun i ↦ ent A i f)) j := by
    rw [dirVec, qget_map_range _ j.isLt]
  simp only [hd, mul_sub, Finset.sum_sub_distrib, sum_ent_mul_ite hf, hs, sub_self]

/-- The direction of a free column solves the homogeneous system. -/
theorem Pivots.sum_dir_all (h : Pivots r c A R P)
    (hB : matOf R.length R.length Binv = (blockMat A R P)⁻¹) {f : ℕ} (hf : f < c)
    {i : ℕ} (hi : i < r) :
    ∑ j : Fin c, ent A i j * qget (dirVec c A R Binv P f) j = 0 := by
  obtain ⟨μ, hμ⟩ := h.row_comb hi
  have := hμ ℚ fun j ↦ qget (dirVec c A R Binv P f) j
  simp only [Rat.cast_id] at this
  rw [this]
  simp [h.sum_dir hB hf]

/-- A vector supported on the pivot columns and annihilated by the pivot rows is zero. -/
theorem Pivots.eq_zero (h : Pivots r c A R P) {K : Type} [Field K] [CharZero K]
    {y : Fin c → K} (hsupp : ∀ j : Fin c, (j : ℕ) ∉ P → y j = 0)
    (hrow : ∀ l : Fin R.length, ∑ j : Fin c, (ent A (nget R l) j : K) * y j = 0) : y = 0 := by
  have hlen := h.length_cols
  have hdet : ((blockMat A R P).map (Rat.castHom K)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).mpr
      ((isUnit_iff_isUnit_det _).mp h.isUnit_block).ne_zero
  have hz : (blockMat A R P).map (Rat.castHom K) *ᵥ (fun m ↦ finExt y (nget P m)) = 0 := by
    funext l
    have hsum := sum_fin_eq_sum_list h.nodup_cols h.cols_lt
      (fun j ↦ (ent A (nget R l) j : K) * finExt y j) (fun j hj hjP ↦ by
        rw [finExt_of_lt _ hj, hsupp ⟨j, hj⟩ hjP, mul_zero])
    have hrow' := hrow l
    simp only [finExt_of_lt y (Fin.isLt _)] at hsum
    rw [hsum, show Finset.range P.length = Finset.range R.length by rw [hlen]] at hrow'
    change ∑ m : Fin R.length, ((ent A (nget R l) (nget P m) : ℚ) : K) *
      finExt y (nget P m) = 0
    rw [Fin.sum_univ_eq_sum_range
      (fun m ↦ ((ent A (nget R l) (nget P m) : ℚ) : K) * finExt y (nget P m))]
    exact hrow'
  have hz0 := eq_zero_of_mulVec_eq_zero hdet hz
  funext j
  by_cases hj : (j : ℕ) ∈ P
  · obtain ⟨m, hm, hPm⟩ := List.getElem_of_mem hj
    have := congrFun hz0 ⟨m, hlen ▸ hm⟩
    simp only [Pi.zero_apply] at this
    rw [nget_eq_getElem hm, hPm, finExt_of_lt _ j.isLt] at this
    exact this
  · exact hsupp j hj

theorem checkSol_iff (r c : ℕ) (A : QMat) (b x : QVec) :
    checkSol r c A b x = true ↔ ∀ i : Fin r, ∑ j : Fin c, ent A i j * qget x j = qget b i := by
  rw [checkSol, List.all_eq_true]
  constructor
  · intro hall i
    have := hall i (List.mem_range.mpr i.isLt)
    rw [decide_eq_true_eq, dotN_eq] at this
    exact this
  · intro hall i hi
    rw [decide_eq_true_eq, dotN_eq]
    exact hall ⟨i, List.mem_range.mp hi⟩

theorem mem_freeCols {c : ℕ} {P : List ℕ} {j : ℕ} : j ∈ freeCols c P ↔ j < c ∧ j ∉ P := by
  simp [freeCols]

theorem qget_solVec_of_notMem {c : ℕ} {Binv : QMat} {P : List ℕ} {rhs : QVec} {j : ℕ}
    (hj : j ∉ P) : qget (solVec c Binv P rhs) j = 0 := by
  rcases lt_or_ge j c with hjc | hjc
  · rw [solVec, qget_map_range _ hjc, ite_eq_right hj]
  · exact qget_map_range_of_le _ hjc

theorem qget_dirVec_of_notMem {c : ℕ} {A : QMat} {R : List ℕ} {Binv : QMat} {P : List ℕ}
    {f j : ℕ} (hj : j < c) (hjP : j ∉ P) :
    qget (dirVec c A R Binv P f) j = if j = f then 1 else 0 := by
  rw [dirVec, qget_map_range _ hj, qget_solVec_of_notMem hjP, sub_zero]

/-- Linearity of a row sum in an affine combination. -/
theorem sum_affine {K : Type} [Field K] [CharZero K] {c n : ℕ} (a u : Fin c → ℚ)
    (w : Fin n → Fin c → ℚ) (t : Fin n → K) :
    ∑ j, (a j : K) * ((u j : K) + ∑ m, t m * (w m j : K)) =
      ((∑ j, a j * u j : ℚ) : K) + ∑ m, t m * ((∑ j, a j * w m j : ℚ) : K) := by
  push_cast
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem Pivots.chartWith_none (h : Pivots r c A R P)
    (hB : matOf R.length R.length Binv = (blockMat A R P)⁻¹)
    (hc : chartWith r c A b R P Binv = none) (K : Type) [Field K] [CharZero K]
    (x : Fin c → K) : ¬ Solves r c A b x := by
  intro hx
  rw [solves_iff] at hx
  have hR (l : Fin R.length) : nget R l < r := by
    rw [nget_eq_getElem l.isLt]
    exact h.rows_lt _ (List.getElem_mem _)
  have hcheck : checkSol r c A b (solVec c Binv P (R.map fun i ↦ qget b i)) = true := by
    rw [checkSol_iff]
    intro i
    obtain ⟨μ, hμ⟩ := h.row_comb i.isLt
    have h1 := hμ ℚ fun j ↦ qget (solVec c Binv P (R.map fun i ↦ qget b i)) j
    simp only [Rat.cast_id] at h1
    rw [h1]
    simp only [h.sum_x0 hB]
    have h2 := hμ K x
    have hxR (l : Fin R.length) : ∑ j : Fin c, (ent A (nget R l) j : K) * x j =
        (qget b (nget R l) : K) := hx ⟨nget R l, hR l⟩
    simp only [hxR, hx i] at h2
    exact_mod_cast h2.symm
  rw [chartWith, ite_eq_left hcheck] at hc
  simp at hc

/-- The solutions of `A x = b` are the affine combinations of a particular solution `x₀` and
solutions `dirs` of the homogeneous system, when the coordinates of the vectors on the non-pivot
columns `free` are `0` and the unit vectors. -/
theorem Pivots.solves_iff_affine (h : Pivots r c A R P) {x₀ : QVec} {dirs : List QVec}
    {free : List ℕ} (h0 : ∀ i : Fin r, ∑ j : Fin c, ent A i j * qget x₀ j = qget b i)
    (hd : ∀ (m : Fin dirs.length) (i : Fin r), ∑ j : Fin c, ent A i j * qget dirs[m] j = 0)
    (hfree : ∀ j : Fin c, (j : ℕ) ∉ P → (j : ℕ) ∈ free) (hx0 : ∀ l ∈ free, qget x₀ l = 0)
    (hlen : dirs.length = free.length)
    (hdf : ∀ (m : Fin dirs.length) (l : ℕ) (hl : l < free.length),
      qget dirs[m] free[l] = if (m : ℕ) = l then 1 else 0)
    (K : Type) [Field K] [CharZero K] (x : Fin c → K) :
    Solves r c A b x ↔ ∃ t : Fin dirs.length → K,
      x = fun i ↦ ((vecOf c x₀ i : ℚ) : K) + ∑ j, t j * ((vecOf c dirs[j] i : ℚ) : K) := by
  rw [solves_iff]
  constructor
  · intro hx
    have hR (l : Fin R.length) : nget R l < r := by
      rw [nget_eq_getElem l.isLt]
      exact h.rows_lt _ (List.getElem_mem _)
    refine ⟨fun m ↦ finExt x (nget free m), ?_⟩
    rw [← sub_eq_zero]
    refine h.eq_zero (fun j hj ↦ ?_) (fun l ↦ ?_)
    · obtain ⟨l, hl, hFl⟩ := List.getElem_of_mem (hfree j hj)
      have hsum : ∑ m : Fin dirs.length, finExt x (nget free m) * (qget dirs[m] j : K) =
          x j := by
        rw [Finset.sum_eq_single ⟨l, hlen ▸ hl⟩]
        · rw [← hFl, hdf _ _ hl, ite_eq_left rfl, Rat.cast_one, mul_one, nget_eq_getElem hl, hFl,
            finExt_of_lt _ j.isLt]
        · intro m _ hm
          rw [← hFl, hdf _ _ hl, ite_eq_right (fun h' ↦ hm (Fin.ext h')), Rat.cast_zero,
            mul_zero]
        · simp
      simp only [Pi.sub_apply, vecOf_apply, hx0 _ (hfree j hj), Rat.cast_zero, zero_add, hsum,
        sub_self]
    · have hxl := hx ⟨nget R l, hR l⟩
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      change ∑ j : Fin c, (ent A (nget R l) j : K) * x j - ∑ j : Fin c, (ent A (nget R l) j : K) *
        ((qget x₀ j : K) + ∑ m : Fin dirs.length, finExt x (nget free m) * (qget dirs[m] j : K)) =
          0
      rw [sum_affine (fun j ↦ ent A (nget R l) j) (fun j ↦ qget x₀ j)
        (fun m j ↦ qget dirs[m] j), hxl]
      have h0l := h0 ⟨nget R l, hR l⟩
      have hdl (m : Fin dirs.length) := hd m ⟨nget R l, hR l⟩
      simp only at h0l hdl
      simp only [h0l, hdl, Rat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero, sub_self]
  · rintro ⟨t, rfl⟩ i
    change ∑ j : Fin c, (ent A i j : K) * ((qget x₀ j : K) + ∑ m, t m * (qget dirs[m] j : K)) =
      _
    rw [sum_affine (fun j ↦ ent A i j) (fun j ↦ qget x₀ j) (fun m j ↦ qget dirs[m] j) t, h0]
    simp only [hd, Rat.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]

theorem Pivots.chartWith_some (h : Pivots r c A R P)
    (hB : matOf R.length R.length Binv = (blockMat A R P)⁻¹) {x₀ : QVec} {dirs : List QVec}
    {free : List ℕ} (hc : chartWith r c A b R P Binv = some (x₀, dirs, free)) :
    x₀.length = c ∧ (∀ v ∈ dirs, v.length = c) ∧
      free.length = dirs.length ∧ free.Nodup ∧ (∀ f ∈ free, f < c) ∧
      (∀ l ∈ free, x₀.getD l 0 = 0) ∧
      (∀ (j l : ℕ) (hj : j < dirs.length) (hl : l < free.length),
        dirs[j].getD free[l] 0 = if j = l then 1 else 0) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : Fin c → K),
        Solves r c A b x ↔ ∃ t : Fin dirs.length → K,
          x = fun i ↦ ((vecOf c x₀ i : ℚ) : K) + ∑ j, t j * ((vecOf c dirs[j] i : ℚ) : K) := by
  unfold chartWith at hc
  split_ifs at hc with hcheck
  simp only [Option.some.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, rfl, rfl⟩ := hc
  have hnd : (freeCols c P).Nodup := List.nodup_range.filter _
  have hdir (j l : ℕ) (hj : j < ((freeCols c P).map (dirVec c A R Binv P)).length)
      (hl : l < (freeCols c P).length) :
      qget ((freeCols c P).map (dirVec c A R Binv P))[j] (freeCols c P)[l] =
        if j = l then 1 else 0 := by
    have hmem := mem_freeCols.mp (List.getElem_mem hl)
    rw [List.getElem_map, qget_dirVec_of_notMem hmem.1 hmem.2]
    by_cases hjl : j = l
    · subst hjl
      simp
    · rw [ite_eq_right (fun h' ↦ hjl (hnd.getElem_inj_iff.mp h').symm), ite_eq_right hjl]
  refine ⟨by simp [solVec], fun v hv ↦ ?_, by simp, hnd, fun f hf ↦ (mem_freeCols.mp hf).1,
    fun l hl ↦ qget_solVec_of_notMem (mem_freeCols.mp hl).2, hdir, ?_⟩
  · obtain ⟨f, -, rfl⟩ := List.mem_map.mp hv
    simp [dirVec]
  refine h.solves_iff_affine ((checkSol_iff r c A b _).mp hcheck) (fun m i ↦ ?_)
    (fun j hj ↦ mem_freeCols.mpr ⟨j.isLt, hj⟩)
    (fun l hl ↦ qget_solVec_of_notMem (mem_freeCols.mp hl).2) (List.length_map _)
    (fun m l hl ↦ hdir m l m.isLt hl)
  have hm : (m : ℕ) < (freeCols c P).length := by simpa using m.isLt
  rw [show ((freeCols c P).map (dirVec c A R Binv P))[m] =
    dirVec c A R Binv P (freeCols c P)[(m : ℕ)] from List.getElem_map _]
  exact h.sum_dir_all hB (mem_freeCols.mp (List.getElem_mem hm)).1 i.isLt

end Solutions

/-! ### The chart -/

section Main

variable {r c : ℕ} {A : QMat} {b : QVec}

theorem pivots_chart_inv :
    matOf (chartRows r c A).length (chartRows r c A).length (chartInv r c A) =
      (blockMat A (chartRows r c A) (chartPiv r c A))⁻¹ :=
  pivots_chart.matOf_inv

/-- If there is no chart, there are no solutions over any field of characteristic zero. -/
theorem none_of_chart (h : chart r c A b = none) (K : Type) [Field K] [CharZero K]
    (x : Fin c → K) : ¬ Solves r c A b x :=
  pivots_chart.chartWith_none pivots_chart_inv h K x

/-- A chart describes the solutions. -/
theorem spec_of_chart {x₀ : QVec} {dirs : List QVec} {free : List ℕ}
    (h : chart r c A b = some (x₀, dirs, free)) :
    x₀.length = c ∧ (∀ v ∈ dirs, v.length = c) ∧
      free.length = dirs.length ∧ free.Nodup ∧ (∀ f ∈ free, f < c) ∧
      (∀ l ∈ free, x₀.getD l 0 = 0) ∧
      (∀ (j l : ℕ) (hj : j < dirs.length) (hl : l < free.length),
        dirs[j].getD free[l] 0 = if j = l then 1 else 0) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x : Fin c → K),
        Solves r c A b x ↔ ∃ t : Fin dirs.length → K,
          x = fun i ↦ ((vecOf c x₀ i : ℚ) : K) + ∑ j, t j * ((vecOf c dirs[j] i : ℚ) : K) :=
  pivots_chart.chartWith_some pivots_chart_inv h

end Main

/-! ### Certificates -/

section Certificates

variable {α : Type} {input : α ↪ List Bool}

/-- The pivot rows of a computed system. -/
@[fun_prop]
theorem chartRows' {r c : α → ℕ} {A : α → QMat}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hA : ComputableInPolyTime A input encQMat) :
    ComputableInPolyTime (fun a ↦ chartRows (r a) (c a) (A a)) input (encList encUnary) := by
  unfold chartRows rowsN
  fun_prop

/-- The pivot columns of a computed system. -/
@[fun_prop]
theorem chartPiv' {r c : α → ℕ} {A : α → QMat}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hA : ComputableInPolyTime A input encQMat) :
    ComputableInPolyTime (fun a ↦ chartPiv (r a) (c a) (A a)) input (encList encUnary) := by
  unfold chartPiv colsR
  fun_prop

/-- The inverse of the pivot block of a computed system. -/
@[fun_prop]
theorem chartInv' {r c : α → ℕ} {A : α → QMat}
    (hr : ComputableInPolyTime r input encUnary)
    (hc : ComputableInPolyTime c input encUnary)
    (hA : ComputableInPolyTime A input encQMat) :
    ComputableInPolyTime (fun a ↦ chartInv (r a) (c a) (A a)) input encQMat := by
  unfold chartInv block
  fun_prop

theorem solVec_polytime : ComputableInPolyTime
    (fun p : ℕ × QMat × List ℕ × QVec ↦ solVec p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encUnary (encPair encQMat (encPair (encList encUnary) encQVec))) encQVec := by
  unfold solVec pivVal
  fun_prop

/-- `solVec` of computed arguments. -/
@[fun_prop]
theorem solVec' {c : α → ℕ} {Binv : α → QMat} {P : α → List ℕ} {rhs : α → QVec}
    (hc : ComputableInPolyTime c input encUnary)
    (hB : ComputableInPolyTime Binv input encQMat)
    (hP : ComputableInPolyTime P input (encList encUnary))
    (hrhs : ComputableInPolyTime rhs input encQVec) :
    ComputableInPolyTime (fun a ↦ solVec (c a) (Binv a) (P a) (rhs a)) input encQVec :=
  solVec_polytime.comp' (g := fun a ↦ (c a, Binv a, P a, rhs a)) (hc.prod (hB.prod (hP.prod hrhs)))

theorem chartWith_polytime : ComputableInPolyTime
    (fun p : ℕ × ℕ × QMat × QVec × List ℕ × List ℕ × QMat ↦
      chartWith p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encQMat (encPair encQVec (encPair
      (encList encUnary) (encPair (encList encUnary) encQMat))))))
    (encOption (encPair encQVec (encPair (encList encQVec) (encList encUnary)))) := by
  unfold chartWith checkSol dotN dirVec freeCols
  fun_prop

theorem chart_polytime : ComputableInPolyTime
    (fun p : ℕ × ℕ × QMat × QVec ↦ chart p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encQMat encQVec)))
    (encOption (encPair encQVec (encPair (encList encQVec) (encList encUnary)))) := by
  have hr : ComputableInPolyTime (fun p : ℕ × ℕ × QMat × QVec ↦ p.1)
      (encPair encUnary (encPair encUnary (encPair encQMat encQVec))) encUnary := by fun_prop
  have hc : ComputableInPolyTime (fun p : ℕ × ℕ × QMat × QVec ↦ p.2.1)
      (encPair encUnary (encPair encUnary (encPair encQMat encQVec))) encUnary := by fun_prop
  have hA : ComputableInPolyTime (fun p : ℕ × ℕ × QMat × QVec ↦ p.2.2.1)
      (encPair encUnary (encPair encUnary (encPair encQMat encQVec))) encQMat := by fun_prop
  have hb : ComputableInPolyTime (fun p : ℕ × ℕ × QMat × QVec ↦ p.2.2.2)
      (encPair encUnary (encPair encUnary (encPair encQMat encQVec))) encQVec := by fun_prop
  exact chartWith_polytime.comp' (g := fun p : ℕ × ℕ × QMat × QVec ↦ (p.1, p.2.1, p.2.2.1, p.2.2.2,
    chartRows p.1 p.2.1 p.2.2.1, chartPiv p.1 p.2.1 p.2.2.1, chartInv p.1 p.2.1 p.2.2.1))
    (hr.prod (hc.prod (hA.prod (hb.prod ((chartRows' hr hc hA).prod
      ((chartPiv' hr hc hA).prod (chartInv' hr hc hA)))))))

end Certificates

end Background.LinAlg.Impl
