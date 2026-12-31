module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Ink
public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Chunks
public import OAI.NumberTheory.Langlands.PagesBasic

/-! Reading linear information on a factor of an alphabet, by chunks (including
the special case of one chunk). Repeating pages, staircase score and effect
of adding it. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin

open ArithmeticGeometry.Langlands
open Word

structure Palette (Ω K ι : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (n : ℕ) where
  Rest : Type
  enc : Ω ≃ (ι → Word K n) × Rest

namespace Palette

variable {Ω K ι : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {n : ℕ} (A : Palette Ω K ι n) (c : Chunks n) {α : Type}

def col (x : Ω) : ι → Word K n := (A.enc x).1
def rest (x : Ω) : A.Rest := (A.enc x).2
def row (x : Ω) (j : Fin c.k) : ι → Word K c.b := c.rows (A.col x) j

/-- Use the given page, repeated chunk by chunk. -/
def page (q : Page (ι → Word K c.b) α) : Page Ω (Fin c.k × α ⊕ Unit) :=
  let p : Page (ι → Word K n) (Fin c.k × α) :=
    { Letter := fun i => q.Letter i.2
      enc := (c.rows.trans ((Equiv.refl _).arrowCongr q.enc)).trans
        ⟨fun x i => x i.1 i.2, fun y j i => y (j,i), fun _ => rfl, fun _ => rfl⟩ }
  (p.prod (Page.one A.Rest)).comap A.enc

def repeatSet (s : Set α) : Set (Fin c.k × α ⊕ Unit) :=
  fun t => Sum.elim (fun i => i.2 ∈ s) (fun _ => False) t

lemma same_repeat (q : Page (ι → Word K c.b) α) (s : Set α) (x y : Ω) :
    ((A.page c q).part (repeatSet c s)).same x y ↔
      ∀ j, (q.part s).same (A.row c x j) (A.row c y j) := by
  simp only [Page.same_part]
  constructor
  · exact fun h j i hi ↦ h (.inl (j,i)) hi
  · rintro h (⟨j,i⟩ | _) hi
    · exact h j i hi
    · exact False.elim hi

lemma dot_repeat [Fintype α] (q : Page (ι → Word K c.b) α) (s t : Set α) :
    (A.page c q).dot ((repeatSet c s).indicator 1) ((repeatSet c t).indicator 1) =
      c.k * q.dot (s.indicator 1) (t.indicator 1) := by
  rw [Page.dot, Fintype.sum_sum_type, Fintype.sum_unique (fun _ : Unit => _)]
  rw [Set.indicator_of_notMem (show Sum.inr default ∉ repeatSet c t from id),
    mul_zero, add_zero, Fintype.sum_prod_type]
  have e : ∀ j i (r : Set α),
      (repeatSet c r).indicator 1 (.inl (j,i)) = (r.indicator 1 i : ℝ) := by
    intro j i r
    by_cases h : i ∈ r
    · rw [Set.indicator_of_mem (show Sum.inl (j,i) ∈ repeatSet c r from h), Set.indicator_of_mem h]
      rfl
    rw [Set.indicator_of_notMem (show Sum.inl (j,i) ∉ repeatSet c r from h), Set.indicator_of_notMem h]
  simp only [e, show ∀ j i, (A.page c q).weight (.inl (j,i)) = q.weight i from
    fun _ _ ↦ rfl]
  simp [Page.dot]

lemma same_score [Fintype α] (q : Page (ι → Word K c.b) α)
    (z : Fin c.k × α ⊕ Unit → ℝ) (t : ℝ) (x y : Ω) :
    (((A.page c q).point z).cut t).same x y ↔
    (∀ j i, t ≤ z (.inl (j,i)) →
      q.enc (A.row c x j) i = q.enc (A.row c y j) i) ∧
      (t ≤ z (.inr ()) → A.rest x = A.rest y) := by
  rw [Page.cut_point, Page.same_part]
  constructor
  · exact fun h ↦ ⟨fun j i hi ↦ h (.inl (j,i)) hi, fun hi ↦ h (.inr ()) hi⟩
  · rintro h (⟨j,i⟩ | _) hi
    · exact h.1 j i hi
    · exact h.2 hi

def step : Fin c.k × α ⊕ Unit → ℝ :=
  Sum.elim (fun i => -(i.1.val : ℝ)) (fun _ => 0)

lemma same_step [Fintype α] (q : Page (ι → Word K c.b) α) (t : ℝ) (x y : Ω) :
    (((A.page c q).point (step c)).cut t).same x y ↔
    (∀ j : Fin c.k, t ≤ -(j.val : ℝ) → A.row c x j = A.row c y j) ∧
    (t ≤ 0 → A.rest x = A.rest y) := by
  rw [same_score]
  refine and_congr ?_ Iff.rfl
  exact ⟨fun h j hj ↦ q.enc.injective (funext fun i ↦ h j i hj),
    fun h j i hj ↦ by rw [h j hj]⟩

def stairs : BookPoint Ω := (A.page c (Page.one _)).point (step c)

lemma stairs_eq [Fintype α] (q : Page (ι → Word K c.b) α) :
    A.stairs c = (A.page c q).point (step c) := by
  ext
  simp only [stairs, same_step]

def coordPage {n} (g : (ι → Word K n) ≃ (ι → Word K n)) : Page (ι → Word K n) ι :=
  ⟨fun _ => _, g⟩

variable [Fintype ι]

lemma exists_reading (W : Submodule K (ι → K)) :
    ∃ r : Reading Ω, ∀ x y, r.part.same x y ↔
      ∀ j, (ink c.b W).same (A.row c x j) (A.row c y j) := by
  obtain ⟨s, f, hf, _, h⟩ := ink_coordinates W
  let q := coordPage (redEquiv c.b f hf).toEquiv
  refine ⟨(A.page c q).read (repeatSet c s), fun x y ↦ ?_⟩
  simp only [Page.part_read, same_repeat, h, q.same_part]
  rfl

def read (W : Submodule K (ι → K)) : Reading Ω :=
  (A.exists_reading c W).choose

lemma same_read (W : Submodule K (ι → K)) (x y) :
    (A.read c W).part.same x y ↔
      ∀ j, (ink c.b W).same (A.row c x j) (A.row c y j) :=
  (A.exists_reading c W).choose_spec x y

def whole (W : Submodule K (ι → K)) : Reading Ω := A.read (.whole n) W

lemma same_whole (W : Submodule K (ι → K)) (x y) :
    (A.whole W).part.same x y ↔ (ink n W).same (A.col x) (A.col y) := by
  simp only [whole, same_read, row]
  constructor
  · intro h
    specialize h (0 : Fin 1)
    rwa [Chunks.rows_whole, Chunks.rows_whole] at h
  · intro h j
    rwa [Chunks.rows_whole, Chunks.rows_whole]

variable [Finite Ω]

lemma read_eq [Fintype α] (W : Submodule K (ι → K)) (q : Page (ι → Word K c.b) α)
    (s : Set α) (hs : ink c.b W = q.part s) :
    (A.read c W).point = (A.page c q).point ((repeatSet c s).indicator 1) := by
  rw [Page.point_indicator]
  congr 1
  ext x y
  simp only [same_read, hs, Page.part_read, same_repeat]

end Palette

/-- Two additions, computed on possibly different pages, agree. -/
def EqualBump {Ω : Type} (z x y : BookPoint Ω) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (p q : Page Ω α) (u v : α → ℝ),
    z = p.point u ∧ z = q.point u ∧ x = p.point v ∧ y = q.point v ∧
    p.point (u + v) = q.point (u + v)

namespace Palette

variable {Ω K ι : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {n : ℕ} (A : Palette Ω K ι n) (c : Chunks n) [Fintype ι] [Finite Ω]

theorem carry (W U : Submodule K (ι → K)) (h : ink c.b W = ink c.b U) :
    EqualBump (A.stairs c) (A.read c U).point (A.whole W).point := by
  obtain ⟨s, f, hf, _, hW⟩ := ink_coordinates W
  let g (j) := redEquiv j f hf
  let q := coordPage (g c.b).toEquiv
  -- Page on original chunks reading transformed coordinate output
  let p := A.page c q
  -- First change coordinates, then read chunks
  let B : Palette Ω K ι n := ⟨A.Rest,
    A.enc.trans ((g n).toEquiv.prodCongr (Equiv.refl _))⟩
  let q' : Page (ι → Word K c.b) ι := coordPage (Equiv.refl _)
  let p' := B.page c q'
  -- Any scores decreasing across chunks agree on these two pages
  have agreeing (z : Fin c.k × ι ⊕ Unit → ℝ)
      (hz : ∀ a b : Fin c.k, a < b → ∀ i i', z (.inl (b,i)) ≤ z (.inl (a,i'))) :
      p.point z = p'.point z := by
    ext t x y
    rw [same_score, same_score]
    refine and_congr ?_ Iff.rfl
    exact (c.carry_iff (f:=f.toLinearMap) (fun x ↦ (hf x).le) (g c.b).injective
      (A.col x) (A.col y) (fun j i ↦ t ≤ z (.inl (j,i)))
      (fun _ _ hi _ hj _ ↦ hi.trans (hz _ _ hj _ _))).symm
  have hs : A.stairs c = p.point (step c) := A.stairs_eq c q
  refine ⟨_, inferInstance, p, p', step c, (repeatSet c s).indicator 1, hs, ?_, ?_, ?_, ?_⟩
  · rw [hs]
    apply agreeing
    intro a b hab i i'
    simpa [step] using Fin.le_iff_val_le_val.mp hab.le
  · apply read_eq
    rw [← h]
    exact Partn.ext fun x y ↦ (hW _ x y).trans q.same_part.symm
  · rw [Page.point_indicator]
    congr 1
    ext x y
    simp only [p', same_whole, hW, Page.part_read, same_repeat, q'.same_part]
    change (∀ i ∈ s, B.col x i = B.col y i) ↔ ∀ j i, i ∈ s →
      c.digits (B.col x i) j = c.digits (B.col y i) j
    exact ⟨fun hw _ i hi ↦ by rw [hw i hi],
      fun hw i hi ↦ c.digits.injective (funext fun j ↦ hw j i hi)⟩
  · apply agreeing
    intro a b hab i i'
    rw [Pi.add_apply, Pi.add_apply]
    have hab' : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast (Fin.lt_def.mp hab)
    classical
    simp only [step, Sum.elim_inl, Set.indicator, Pi.one_apply]
    split_ifs <;> linarith only [hab']

end Palette
end OAI.NumberTheory.Langlands.WeightMonodromy.Twin
