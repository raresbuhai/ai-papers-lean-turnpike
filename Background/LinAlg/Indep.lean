module

public import Background.LinAlg.Det

/-!
# Greedy bases of spans

`indepIdx c vs` (the specification) lists the indices `i` such that `vs[i]` is not in the span of
the earlier vectors. By induction on the prefix (`filter_spec`), the selected vectors are linearly
independent and span the same space as the whole prefix (`linearIndependent_greedy`,
`span_greedy`).

The algorithm `indepAlg` runs the greedy selection as a left fold whose state is the list of
selected indices: index `i` is added when the Gram determinant `det (V Vᵀ)` of the selected
vectors together with `vs[i]` is nonzero. A Gram determinant is nonzero exactly when the vectors
are linearly independent (`det_gram_ne_zero_iff`), and adding a vector to an independent family
keeps it independent exactly when the vector is outside its span, so the fold computes
`indepIdx` (`indepAlg_eq`). The state is a sublist of the list of indices, which bounds its size
(`indepAlg_polytime`).
-/

@[expose] public section

namespace Background.LinAlg.Impl

open Turing.MultiTapeTM Matrix

/-! ### The specification -/

open Classical in
/-- The greedy basis of the span of `vs` (vectors of length `c`): the indices `i` such that
`vs[i]` is not in the span of the earlier vectors, in increasing order. -/
noncomputable def indepIdx (c : ℕ) (vs : List QVec) : List ℕ :=
  (List.range vs.length).filter fun i ↦
    vecOf c (vs.getD i []) ∉ Submodule.span ℚ (Set.range fun k : Fin i ↦ vecOf c (vs.getD k []))

/-- The vectors of `vs` at the indices `S`. -/
def fam (c : ℕ) (vs : List QVec) (S : List ℕ) : Fin S.length → Fin c → ℚ :=
  fun a ↦ vecOf c (vs.getD S[a] [])

/-- The first `i` vectors of `vs`. -/
def pre (c : ℕ) (vs : List QVec) (i : ℕ) : Fin i → Fin c → ℚ :=
  fun k ↦ vecOf c (vs.getD k [])

theorem range_pre_succ (c : ℕ) (vs : List QVec) (i : ℕ) :
    Set.range (pre c vs (i + 1)) = insert (vecOf c (vs.getD i [])) (Set.range (pre c vs i)) := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff]
  constructor
  · rintro ⟨k, rfl⟩
    rcases Fin.eq_castSucc_or_eq_last k with ⟨k, rfl⟩ | rfl
    · exact Or.inr ⟨k, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨Fin.last i, rfl⟩
    · exact ⟨k.castSucc, rfl⟩

theorem fam_append (c : ℕ) (vs : List QVec) (S : List ℕ) (i : ℕ) :
    fam c vs (S ++ [i]) =
      Fin.snoc (fam c vs S) (vecOf c (vs.getD i [])) ∘ finCongr (by simp) := by
  funext a
  obtain ⟨a, ha⟩ := a
  have ha' : a < S.length + 1 := by simpa using ha
  simp only [Function.comp_apply, finCongr_apply, fam, Fin.snoc, Fin.val_cast]
  split_ifs with h
  · simp [List.getElem_append_left h]
  · have : a = S.length := by omega
    subst this
    simp

theorem range_fam_append (c : ℕ) (vs : List QVec) (S : List ℕ) (i : ℕ) :
    Set.range (fam c vs (S ++ [i])) =
      insert (vecOf c (vs.getD i [])) (Set.range (fam c vs S)) := by
  rw [fam_append, EquivLike.range_comp, Fin.range_snoc]

/-- The greedy selection on a prefix: the selected vectors are linearly independent and span the
same space as the prefix. -/
theorem filter_spec (c : ℕ) (vs : List QVec) (i : ℕ) :
    open Classical in
    LinearIndependent ℚ (fam c vs ((List.range i).filter fun k ↦
      vecOf c (vs.getD k []) ∉ Submodule.span ℚ (Set.range (pre c vs k)))) ∧
    Submodule.span ℚ (Set.range (fam c vs ((List.range i).filter fun k ↦
      vecOf c (vs.getD k []) ∉ Submodule.span ℚ (Set.range (pre c vs k))))) =
      Submodule.span ℚ (Set.range (pre c vs i)) := by
  classical
  induction i with
  | zero =>
    simp only [List.range_zero, List.filter_nil]
    have : IsEmpty (Fin ([] : List ℕ).length) := ⟨fun a ↦ by simpa using a.isLt⟩
    refine ⟨linearIndependent_empty_type, ?_⟩
    rw [Set.range_eq_empty, Set.range_eq_empty]
  | succ i ih =>
    obtain ⟨hli, hspan⟩ := ih
    rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
    by_cases h : vecOf c (vs.getD i []) ∉ Submodule.span ℚ (Set.range (pre c vs i))
    · rw [ite_eq_left (decide_eq_true h)]
      refine ⟨?_, ?_⟩
      · rw [fam_append, linearIndependent_equiv]
        exact hli.finSnoc (by rwa [hspan])
      · rw [range_fam_append, range_pre_succ, Submodule.span_insert, Submodule.span_insert,
          hspan]
    · rw [ite_eq_right (by simpa using h), List.append_nil]
      refine ⟨hli, ?_⟩
      rw [hspan, range_pre_succ, Submodule.span_insert,
        sup_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr (not_not.mp h))]

theorem indepIdx_eq_filter (c : ℕ) (vs : List QVec) :
    open Classical in
    indepIdx c vs = (List.range vs.length).filter fun k ↦
      vecOf c (vs.getD k []) ∉ Submodule.span ℚ (Set.range (pre c vs k)) := rfl

/-- The greedy basis is linearly independent. -/
theorem linearIndependent_greedy (c : ℕ) (vs : List QVec) :
    LinearIndependent ℚ fun k : Fin (indepIdx c vs).length ↦
      vecOf c (vs.getD (indepIdx c vs)[k] []) :=
  (filter_spec c vs vs.length).1

/-- The greedy basis spans the span of all the vectors. -/
theorem span_greedy (c : ℕ) (vs : List QVec) :
    Submodule.span ℚ (Set.range fun k : Fin (indepIdx c vs).length ↦
        vecOf c (vs.getD (indepIdx c vs)[k] [])) =
      Submodule.span ℚ (Set.range fun i : Fin vs.length ↦ vecOf c vs[i]) := by
  have h := (filter_spec c vs vs.length).2
  refine h.trans ?_
  congr 2
  funext i
  simp [pre, List.getD_eq_getElem?_getD]

/-! ### Gram determinants -/

/-- The dot product of the first `c` entries of two lists. -/
def dotN (c : ℕ) (u v : QVec) : ℚ := ((List.range c).map fun k ↦ qget u k * qget v k).sum

/-- The Gram matrix of the vectors of `vs` at the indices `S`. -/
def gram (c : ℕ) (vs : List QVec) (S : List ℕ) : QMat :=
  S.map fun s ↦ S.map fun t ↦ dotN c (rget vs s) (rget vs t)

theorem dotN_eq (c : ℕ) (u v : QVec) : dotN c u v = vecOf c u ⬝ᵥ vecOf c v := by
  rw [dotN, sum_map_range]
  rfl

theorem matOf_gram (c : ℕ) (vs : List QVec) (S : List ℕ) :
    matOf S.length S.length (gram c vs S) =
      Matrix.of fun a b ↦ fam c vs S a ⬝ᵥ fam c vs S b := by
  ext a b
  rw [matOf_apply, ent, gram, rget_map _ a.isLt, qget_map _ b.isLt, dotN_eq]
  rfl

/-- A Gram determinant is nonzero exactly when the vectors are linearly independent. -/
theorem det_gram_ne_zero_iff {k c : ℕ} (f : Fin k → Fin c → ℚ) :
    (Matrix.of fun a b ↦ f a ⬝ᵥ f b).det ≠ 0 ↔ LinearIndependent ℚ f := by
  set G := Matrix.of fun a b ↦ f a ⬝ᵥ f b
  have hG (g : Fin k → ℚ) : G *ᵥ g = fun a ↦ f a ⬝ᵥ ∑ b, g b • f b := by
    funext a
    rw [dotProduct_sum]
    change ∑ b, G a b * g b = _
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, mul_comm]
    rfl
  have hq (g : Fin k → ℚ) : g ⬝ᵥ (G *ᵥ g) = (∑ b, g b • f b) ⬝ᵥ ∑ b, g b • f b := by
    rw [hG, sum_dotProduct]
    change ∑ a, g a * (f a ⬝ᵥ _) = _
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_dotProduct, smul_eq_mul]
  constructor
  · intro hdet
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have : G *ᵥ g = 0 := by
      rw [hG, hg]
      funext a
      simp
    exact congrFun (eq_zero_of_mulVec_eq_zero hdet this)
  · intro hli hdet
    obtain ⟨g, hg0, hg⟩ := exists_mulVec_eq_zero_iff.mpr hdet
    have h0 : (∑ b, g b • f b) ⬝ᵥ ∑ b, g b • f b = 0 := by rw [← hq, hg, dotProduct_zero]
    have := Fintype.linearIndependent_iff.mp hli g (dotProduct_self_eq_zero.mp h0)
    exact hg0 (funext this)

/-- The Gram determinant of the vectors of `vs` at the indices `S`. -/
def gramDet (c : ℕ) (vs : List QVec) (S : List ℕ) : ℚ := detAlg S.length (gram c vs S)

theorem gramDet_ne_zero_iff (c : ℕ) (vs : List QVec) (S : List ℕ) :
    gramDet c vs S ≠ 0 ↔ LinearIndependent ℚ (fam c vs S) := by
  rw [gramDet, detAlg_eq, det, matOf_gram, det_gram_ne_zero_iff]

/-! ### The algorithm -/

/-- One step of the greedy selection: add `i` if the Gram determinant stays nonzero. -/
def greedyStep (p : ℕ × List QVec) (S : List ℕ) (i : ℕ) : List ℕ :=
  if gramDet p.1 p.2 (S ++ [i]) = 0 then S else S ++ [i]

/-- The greedy basis, computed by Gram determinants. -/
def indepAlg (c : ℕ) (vs : List QVec) : List ℕ :=
  (List.range vs.length).foldl (greedyStep (c, vs)) []

theorem foldl_greedyStep (c : ℕ) (vs : List QVec) (i : ℕ) :
    open Classical in
    (List.range i).foldl (greedyStep (c, vs)) [] = (List.range i).filter fun k ↦
      vecOf c (vs.getD k []) ∉ Submodule.span ℚ (Set.range (pre c vs k)) := by
  classical
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨hli, hspan⟩ := filter_spec c vs i
    rw [List.range_succ, List.foldl_append, ih, List.filter_append]
    simp only [List.foldl_cons, List.foldl_nil, List.filter_cons, List.filter_nil]
    have key : gramDet c vs (((List.range i).filter fun k ↦
        vecOf c (vs.getD k []) ∉ Submodule.span ℚ (Set.range (pre c vs k))) ++ [i]) ≠ 0 ↔
        vecOf c (vs.getD i []) ∉ Submodule.span ℚ (Set.range (pre c vs i)) := by
      rw [gramDet_ne_zero_iff, fam_append, linearIndependent_equiv, linearIndependent_finSnoc,
        hspan]
      exact and_iff_right hli
    unfold greedyStep
    by_cases h : vecOf c (vs.getD i []) ∉ Submodule.span ℚ (Set.range (pre c vs i))
    · rw [ite_eq_right (key.mpr h), ite_eq_left (decide_eq_true h)]
    · rw [ite_eq_left (not_not.mp (mt key.mp h)), ite_eq_right (by simpa using h),
        List.append_nil]

/-- The algorithm computes the greedy basis. -/
theorem indepAlg_eq (c : ℕ) (vs : List QVec) : indepAlg c vs = indepIdx c vs :=
  foldl_greedyStep c vs vs.length

/-! ### Certificates -/

variable {α : Type} {input : α ↪ List Bool}

theorem gramDet_polytime : ComputableInPolyTime
    (fun p : (ℕ × List QVec) × List ℕ ↦ gramDet p.1.1 p.1.2 p.2)
    (encPair (encPair encUnary (encList encQVec)) (encList encUnary)) encQ := by
  unfold gramDet gram dotN
  fun_prop

/-- The Gram determinant of computed vectors at computed indices. -/
@[fun_prop]
theorem gramDet' {c : α → ℕ} {vs : α → List QVec} {S : α → List ℕ}
    (hc : ComputableInPolyTime c input encUnary)
    (hvs : ComputableInPolyTime vs input (encList encQVec))
    (hS : ComputableInPolyTime S input (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ gramDet (c a) (vs a) (S a)) input encQ :=
  gramDet_polytime.comp' (g := fun a ↦ ((c a, vs a), S a)) ((hc.prod hvs).prod hS)

theorem greedyStep_polytime : ComputableInPolyTime
    (fun q : ((ℕ × List QVec) × List ℕ) × ℕ ↦ greedyStep q.1.1 q.1.2 q.2)
    (encPair (encPair (encPair encUnary (encList encQVec)) (encList encUnary)) encUnary)
    (encList encUnary) := by
  unfold greedyStep
  fun_prop

theorem indepAlg_polytime : ComputableInPolyTime (fun p : ℕ × List QVec ↦ indepAlg p.1 p.2)
    (encPair encUnary (encList encQVec)) (encList encUnary) := by
  have hlist : ComputableInPolyTime (fun p : ℕ × List QVec ↦ List.range p.2.length)
      (encPair encUnary (encList encQVec)) (encList encUnary) := by
    fun_prop
  exact (ComputableInPolyTime.foldlWith_spec (par := fun p ↦ p) (step := greedyStep)
    ComputableInPolyTime.id' hlist (ComputableInPolyTime.const [])
    greedyStep_polytime (fun _ consumed state ↦ state.Sublist consumed) (fun _ ↦ List.Sublist.slnil)
    (fun x consumed state value _ h ↦ by
      unfold greedyStep
      split_ifs
      · exact h.trans (List.sublist_append_left _ _)
      · exact h.append_right _)
    hlist.polyBounded_length
    (fun x consumed state hpre h ↦
      length_encList_sublist encUnary (h.trans hpre.sublist))).1

/-- The greedy basis of computed vectors. -/
@[fun_prop]
theorem indepAlg' {c : α → ℕ} {vs : α → List QVec}
    (hc : ComputableInPolyTime c input encUnary)
    (hvs : ComputableInPolyTime vs input (encList encQVec)) :
    ComputableInPolyTime (fun a ↦ indepAlg (c a) (vs a)) input (encList encUnary) :=
  indepAlg_polytime.comp' (g := fun a ↦ (c a, vs a)) (hc.prod hvs)

end Background.LinAlg.Impl
