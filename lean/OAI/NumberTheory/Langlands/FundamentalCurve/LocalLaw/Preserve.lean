module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Comparison.Transport

/-!
# Support constraints from calls
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw


lemma Ensemble.mem_support (E : Ensemble) (x : E.space) : x ∈ E.mean.support :=
  (E.mean.full_iff.mp E.full).symm ▸ Set.mem_univ x

lemma Mean.support_nonempty {X : Type*} [TopologicalSpace X] [CompactSpace X] (m : Mean X) :
    m.support.Nonempty :=
  let ⟨x,hx,_⟩ := m.exists_support_ge (continuous_const (y := 0))
  ⟨x,hx⟩

namespace Comparison

variable {X Y Z : Type}
variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable (C : Comparison X Y Z) {f g : Triple X Y Z}

/-- Both signs allowed. -/
structure Marked (f : Triple X Y Z) : Prop where
  pos : C.Tilt f
  neg : C.Tilt (-f)

lemma marked_const (c : ℝ) : C.Marked (fun _ => c) :=
  ⟨C.tilt_const c, C.tilt_const (-c)⟩

variable {C} {y : Y}

lemma Marked.minus (hf : C.Marked f) : C.Marked (-f) :=
  ⟨hf.neg, (neg_neg f).symm ▸ hf.pos⟩

lemma Marked.add (hf : C.Marked f) (hg : C.Marked g) : C.Marked (f+g) :=
  ⟨hf.pos.add hg.pos, (neg_add f g).symm ▸ hf.neg.add hg.neg⟩

lemma Marked.smul (hf : C.Marked f) (a : ℝ) : C.Marked (a • f) := by
  rcases le_total 0 a with h | h
  · exact ⟨hf.pos.smul h, smul_neg a f ▸ hf.neg.smul h⟩
  · have h' := neg_nonneg.mpr h
    exact ⟨neg_smul_neg a f ▸ hf.neg.smul h', neg_smul a f ▸ hf.pos.smul h'⟩

lemma Marked.tight (hf : C.Marked f) : C.slack f = 0 :=
  le_antisymm (by simpa using hf.neg.nonneg) hf.pos.nonneg

lemma Tilt.mark (hf : C.Tilt f) (e : C.slack f = 0) : C.Marked f :=
  ⟨hf,hf.neg e⟩

lemma Plan.expect (P : C.Plan y) (hf : C.Marked f) :
    (1-C.t) * P.L.expect (l f) + C.t * P.R.expect (r f) = m f y :=
  P.eq hf.pos hf.neg

/-- A zero reading whose positive part has no slack stays zero. -/
lemma Plan.keep_zero (P : C.Plan y) (hf : C.Marked f) (tight : C.slack (f ⊔ 0) = 0)
    (hy : m f y = 0) :
    (∀ x ∈ P.L.support, l f x = 0) ∧ (∀ z ∈ P.R.support, r f z = 0) := by
  have h := (hf.pos.join C.tilt_zero).mark tight
  obtain ⟨h₁,h₂⟩ := P.zero h.pos tight (fun _ => le_max_right ..) (max_eq_right hy.le)
  have h' := h.add hf.minus
  obtain ⟨h₃,h₄⟩ := P.zero h'.pos h'.tight (fun _ => sub_nonneg.mpr (le_max_left ..))
    (sub_eq_zero.mpr (max_eq_left hy.ge))
  exact ⟨fun x hx => (sub_eq_zero.mp (h₃ x hx)).symm.trans (h₁ x hx),
    fun z hz => (sub_eq_zero.mp (h₄ z hz)).symm.trans (h₂ z hz)⟩

variable (C) in
/-- Zero slack for all puts. -/
def NoSpread (f : Triple X Y Z) :=
  ∀ c : ℝ, C.slack (fun i => max (c - f i) 0) = 0

lemma Plan.keep (P : C.Plan y) (hf : C.Marked f) (tight : C.NoSpread f) :
    (∀ x ∈ P.L.support, l f x = m f y) ∧ (∀ z ∈ P.R.support, r f z = m f y) :=
  let ⟨a,b⟩ := P.keep_zero ((C.marked_const (m f y)).add hf.minus) (tight _)
    (sub_self _)
  ⟨fun x hx => (sub_eq_zero.mp (a x hx)).symm, fun z hz => (sub_eq_zero.mp (b z hz)).symm⟩

variable (C)

/-- Same put values implies no spread. -/
lemma noSpread {f : X → ℝ} {g : Y → ℝ} {h : Z → ℝ} {a : ℝ → ℝ}
    (hl : ∀ c, C.left.expect (fun x => max (c - f x) 0) = a c)
    (hm : ∀ c, C.mid.expect (fun y => max (c - g y) 0) = a c)
    (hr : ∀ c, C.right.expect (fun z => max (c - h z) 0) = a c) :
    C.NoSpread (triple f g h) := by
  intro c
  rw [slack_eq]
  unfold l m r
  simp only [triple,Sum.elim_inl,Sum.elim_inr,hl,hm,hr]
  ring

variable {a : X → ℝ} {b : Y → ℝ} {d : Z → ℝ}

lemma negative (fa : Continuous a) (fb : Continuous b) (fd : Continuous d)
    (h : C.obs ((-1:ℝ) • a) ((-1:ℝ) • b) ((-1:ℝ) • d)) :
    C.Tilt (-triple a b d) := by
  simp only [neg_smul,one_smul] at h
  exact Basic.tilt ⟨(continuous_triple fa fb fd).neg, .basic h⟩

lemma marked (fa : Continuous a) (fb : Continuous b) (fd : Continuous d)
    (h : ∀ s : ℝ, C.obs (s • a) (s • b) (s • d)) :
    C.Marked (triple a b d) :=
  have p : C.obs a b d := by simpa using h 1
  ⟨Basic.tilt ⟨continuous_triple fa fb fd, .basic p⟩, C.negative fa fb fd (h _)⟩

variable {C}

lemma Plan.expect_le (P : C.Plan y) (hf : C.Tilt (-triple a b d)) :
    (1-C.t) * P.L.expect a + C.t * P.R.expect d ≤ b y := by
  have := P.bound _ hf
  unfold l m r at this
  simpa only [Pi.neg_apply,triple,Sum.elim_inl,Sum.elim_inr,Mean.expect_neg,
    mul_neg, ← neg_add, neg_le_neg_iff] using this

end Comparison

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
