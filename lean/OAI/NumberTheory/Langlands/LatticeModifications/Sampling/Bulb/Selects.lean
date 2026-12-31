module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Accounting

/-!
# Selecting components of top cycles

We compare two operations: push (with its cycle weights),
and remembering only a specified subset of generic points.
Working always at top is important for uniqueness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] [ChowBM k] {X Y Z : Space k}

/-- Retain only terms at points in `s`. -/
def Selects (i : ℤ) (s : Set X.Pt) (a b : CH X) : Prop :=
  ∃ u ∈ Cy.graded X i, ∃ v ∈ Cy.graded X i, Cy.classMap X u = a ∧ Cy.classMap X v = b ∧
    ∀ x, iDim x = i → (x ∈ s → v x = u x) ∧ (x ∉ s → v x = 0)

/-- We will often use a dimension bound in this format. -/
abbrev Bound (X : Space k) (i : ℤ) := Set.univ ⊆ dimLE X i

variable {i : ℤ} {s : Set X.Pt} {t : Set Y.Pt} {a b : CH X} {f : X ⟶ Y}

lemma Selects.smul (h : Selects i s a b) (r : ℚ) : Selects i s (r • a) (r • b) := by
  obtain ⟨u, du, v, dv, rfl, rfl, eq⟩ := h
  refine ⟨r • u, (Cy.graded ..).smul_mem r du, r • v, (Cy.graded ..).smul_mem r dv,
    map_smul .., map_smul .., fun x dx => ⟨fun m => ?_, fun m => ?_⟩⟩
  · simp only [Finsupp.smul_apply, (eq x dx).1 m]
  · simp only [Finsupp.smul_apply, (eq x dx).2 m, smul_zero]

omit [ChowBM k] in
lemma graded_ext {u v : Cy X} (du : u ∈ Cy.graded X i) (dv : v ∈ Cy.graded X i)
    (eq : ∀ x, iDim x = i → u x = v x) : u = v := by
  apply Finsupp.ext
  intro x
  by_contra ne
  have m : x ∈ (u - v).support := Finsupp.mem_support_iff.mpr (sub_ne_zero.mpr ne)
  exact ne (eq x (Cy.mem_graded.mp ((Cy.graded ..).sub_mem du dv) x m))

lemma push_zero {u : Cy X} (du : u ∈ Cy.graded X i) (y : Y.Pt)
    (h : ∀ x, ptMap f x = y → iDim x = i → u x = 0) :
    Cy.push f u y = 0 := by
  let t := {b : Y.Pt | b ≠ y}
  have m : u ∈ Cy.supported (ptMap f ⁻¹' t) := Cy.mem_supported.mpr fun x hx eq =>
    Finsupp.mem_support_iff.mp hx (h x eq (Cy.mem_graded.mp du x hx))
  have q := Cy.push_supported (Set.mapsTo_preimage (ptMap f) t) m
  by_contra ne
  exact Cy.mem_supported.mp q (Finsupp.mem_support_iff.mpr ne) rfl

variable [Biv (Space k)] [Orientation k] [Good (pt k)] [Kit k] [Good X] [Good Y]

lemma Selects.unique {b' : CH X} (d : Bound X i)
    (h : Selects i s a b) (h' : Selects i s a b') : b = b' := by
  obtain ⟨u, du, v, dv, rfl, rfl, eq⟩ := h
  obtain ⟨u', du', v', dv', eu, rfl, eq'⟩ := h'
  obtain rfl := Cy.classMap_inj d du' du eu
  refine congrArg _ (graded_ext dv dv' fun x dx => ?_)
  by_cases m : x ∈ s
  · rw [(eq x dx).1 m, (eq' x dx).1 m]
  · rw [(eq x dx).2 m, (eq' x dx).2 m]

lemma Selects.post (h : Selects i s a b) (hf : BProper f)
    (compat : ∀ x, iDim x = i → iDim (ptMap f x) = i → (ptMap f x ∈ t ↔ x ∈ s)) :
    Selects i t (push f a) (push f b) := by
  obtain ⟨u, du, v, dv, rfl, rfl, eq⟩ := h
  refine ⟨_, Cy.push_graded hf du, _, Cy.push_graded hf dv, Cy.classMap_push hf u,
    Cy.classMap_push hf v, fun y dy => ⟨fun m => ?_, fun m => ?_⟩⟩
  · rw [← sub_eq_zero, ← Finsupp.sub_apply, ← map_sub]
    refine push_zero ((Cy.graded ..).sub_mem dv du) y ?_
    rintro x rfl dx
    exact sub_eq_zero.mpr ((eq x dx).1 ((compat x dx dy).mp m))
  · refine push_zero dv y ?_
    rintro x rfl dx
    exact (eq x dx).2 (mt (compat x dx dy).mpr m)

lemma dim_flat (hf : BFlat f 0) (x) : iDim (ptMap f x) = iDim x :=
  (CycleAPI.ptMap_le f x).antisymm (by simpa using hf.dim_le x)

lemma bound_flat (hf : BFlat f 0) (d : Bound Y i) : Bound X i :=
  fun x _ => show iDim x ≤ i from (dim_flat hf x).symm.trans_le (d (Set.mem_univ _))

private lemma pull_top (hf : BFlat f 0) {u : Cy Y} (du : u ∈ Cy.graded Y i) :
    Cy.pull f u ∈ Cy.graded X i := by simpa using Cy.pull_graded hf du

lemma Selects.pullback (h : Selects i s a b) {j : Y ⟶ X} (hf : BFlat j 0) :
    Selects i (ptMap j ⁻¹' s) (pull j a) (pull j b) := by
  obtain ⟨u, du, v, dv, rfl, rfl, eq⟩ := h
  refine ⟨_, pull_top hf du, _, pull_top hf dv, Cy.classMap_pull _ _, Cy.classMap_pull _ _,
    fun y dy => ?_⟩
  obtain ⟨l, r⟩ := eq _ ((dim_flat hf y).trans dy)
  rw [Cy.pull_apply hf v, Cy.pull_apply hf u]
  exact ⟨fun m => by rw [l m], fun m => by rw [r m, zero_mul]⟩

private lemma agree (hf : BFlat f 0) (d : Bound Y i)
    {u v : Cy Y} (du : u ∈ Cy.graded Y i) (dv : v ∈ Cy.graded Y i)
    (e : pull f (Cy.classMap Y u) = pull f (Cy.classMap Y v)) {y}
    (hit : y ∈ Set.range (ptMap f)) : u y = v y := by
  have eq := Cy.classMap_inj (bound_flat hf d) (pull_top hf du) (pull_top hf dv)
    (by rw [Cy.classMap_pull, Cy.classMap_pull]; exact e)
  obtain ⟨x, rfl⟩ := hit
  have h := DFunLike.congr_fun eq x
  rw [Cy.pull_apply hf u, Cy.pull_apply hf v] at h
  exact mul_right_cancel₀
    (FlatCyclesAPI.pull_pos hf rfl (by simp [dim_flat hf x])).ne' h

lemma top_detect (hf : BFlat f 0) (d : Bound Y i)
    (hit : ∀ y, iDim y = i → y ∈ Set.range (ptMap f)) {a b : CH Y}
    (da : a ∈ grade Y i) (db : b ∈ grade Y i) (eq : pull f a = pull f b) : a = b := by
  obtain ⟨u, du, rfl⟩ := Cy.classMap_surj da
  obtain ⟨v, dv, rfl⟩ := Cy.classMap_surj db
  exact congrArg _ (graded_ext du dv fun y dy => agree hf d du dv eq (hit y dy))

lemma selects_push (hf : BProper f) (d : Bound Y i)
    {u : CH Y} (du : u ∈ grade Y i) (da : a ∈ grade X i)
    [Good Z] {j : Z ⟶ Y} (hj : BFlat j 0)
    (e : pull j (push f a) = pull j u)
    (hit : ∀ y, iDim y = i → y ∈ t → y ∈ Set.range (ptMap j))
    (mem : ∀ x, iDim (ptMap f x) = i → ptMap f x ∈ t) :
    Selects i t u (push f a) := by
  obtain ⟨w, dw, rfl⟩ := Cy.classMap_surj du
  obtain ⟨v, dv, rfl⟩ := Cy.classMap_surj da
  rw [← Cy.classMap_push hf] at e
  refine ⟨w, dw, _, Cy.push_graded hf dv, rfl, Cy.classMap_push hf _, fun y dy =>
    ⟨fun m => agree hj d (Cy.push_graded hf dv) dw e (hit y dy m), fun m => push_zero dv y ?_⟩⟩
  rintro x rfl -
  exact (m (mem x dy)).elim

/-- At a dualizable top with a single generic point, a top class is detected
by its local degree. -/
lemma single_top (x : pt k ⟶ X) (η : X.Pt) (top : ∀ y, iDim y = i → y = η)
    (da : a ∈ grade X i) (db : b ∈ grade X i) (hb : Duality b i) :
    a = localDegree (𝟙 X) x a b • b := by
  obtain ⟨u, du, ua⟩ := Cy.classMap_surj da
  obtain ⟨v, dv, vb⟩ := Cy.classMap_surj db
  have ne : v η ≠ 0 := by
    intro eq
    have vz : v = 0 := graded_ext dv (Cy.graded ..).zero_mem
      (fun y dy => by rw [top y dy]; exact eq)
    have z : (0:ℚ) • b = b := by rw [← vb, vz, map_zero, smul_zero]
    have e := cost_smul (f := 𝟙 X) 0 hb x b
    rw [z, localDegree_id x hb, zero_mul] at e
    exact one_ne_zero e
  let r := u η / v η
  have uv : u = r • v := by
    refine graded_ext du ((Cy.graded ..).smul_mem r dv) fun y dy => ?_
    rw [top y dy, Finsupp.smul_apply]
    exact (div_mul_cancel₀ _ ne).symm
  have ab : a = r • b := by rw [← ua, uv, map_smul, vb]
  rw [ab, cost_smul _ hb, localDegree_id x hb, mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
