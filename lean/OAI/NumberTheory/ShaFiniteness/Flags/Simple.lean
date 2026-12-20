module

public import OAI.NumberTheory.ShaFiniteness.Flags.Basic

/-!
# Simple flags and layer integral
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Set Filter MeasureTheory
open scoped unitInterval

variable {X : Type*} [Flags X] {x y : X}

/-- A flag is simple when it takes only finitely many cuts. -/
def Simple (x : X) : Prop := (range (cut x)).Finite

/-- Spread a function on cuts to flags by layer integration. Used for
functions vanishing at bottom. -/
def spread (f : Obj X → ℝ) (x : X) : ℝ := ∫ t, layer f x t

theorem Simple.finite (h : Simple x) : (range (cut x)).Finite := h

@[simp] theorem simple_zero : Simple (0 : X) :=
  (finite_singleton (⊤ : Obj X)).insert (⊥ : Obj X) |>.subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_zero]; split <;> simp)

@[simp] theorem simple_ind (U : Obj X) : Simple (ind U) :=
  ((finite_singleton U).insert ⊤ |>.insert ⊥).subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_ind]; split_ifs <;> simp)

theorem Simple.shift (h : Simple x) (a : ℝ) : Simple (shift x a) :=
  h.finite.subset (by rintro _ ⟨t,rfl⟩; rw [cut_shift]; exact mem_range_self _)

@[simp] theorem simple_anchor (a : ℝ) : Simple (anchor a : X) := simple_zero.shift a

theorem Simple.dil (h : Simple x) (a : ℝ) : Simple (dil a x) := by
  rcases le_or_gt a 0 with ha|ha
  · rw [dil_nonpos ha]; exact simple_zero
  · exact h.finite.subset (by rintro _ ⟨t,rfl⟩; rw [cut_dil ha]; exact mem_range_self _)

variable [CutTheory X]

theorem Simple.inf (hx : Simple x) (hy : Simple y) : Simple (x ⊓ y) :=
  (hx.finite.image2 (· ⊓ ·) hy.finite).subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_inf]
    exact mem_image2_of_mem (mem_range_self _) (mem_range_self _))

theorem Simple.sup (hx : Simple x) (hy : Simple y) : Simple (x ⊔ y) :=
  (hx.finite.image2 (· ⊔ ·) hy.finite).subset (by
    rintro _ ⟨t,rfl⟩
    rw [cut_sup]
    exact mem_image2_of_mem (mem_range_self _) (mem_range_self _))

theorem Simple.top_mem (hx : Simple x) : ⊤ ∈ range (cut x) :=
  hx.finite.isClosed.mem_of_tendsto (tendsto_cut_bot x) (.of_forall mem_range_self)

theorem Simple.bot_mem (hx : Simple x) : ⊥ ∈ range (cut x) :=
  hx.finite.isClosed.mem_of_tendsto (tendsto_cut_top x) (.of_forall mem_range_self)

theorem Simple.capped (h : Simple x) : Capped x := by
  obtain ⟨a,ha⟩ := h.top_mem
  obtain ⟨b,hb⟩ := h.bot_mem
  exact ⟨a,b, anchor_le_iff.mpr ha, le_anchor_iff.mpr fun _ ht =>
    le_bot_iff.mp ((antitone_cut x ht.le).trans hb.le)⟩

def Simple.cutFunc (hx : Simple x) : SimpleFunc ℝ (Obj X) :=
  ⟨cut x, fun _ => (measurable_cut x).measurableSet_eq_fun stronglyMeasurable_const, hx⟩

@[simp] theorem Simple.cutFunc_apply (hx : Simple x) (t : ℝ) :
    hx.cutFunc t = cut x t := rfl

theorem Simple.integrableOn (hx : Simple x) (f : Obj X → ℝ) {a b : ℝ} :
    IntegrableOn (fun t => f (cut x t)) (Ioc a b) volume :=
  (hx.cutFunc.map f).integrable_of_isFiniteMeasure

theorem Simple.integrable₂ (hx : Simple x) (hy : Simple y)
    {f : Obj X → Obj X → ℝ} (hb : f ⊥ ⊥ = 0) (ht : f ⊤ ⊤ = 0) :
    Integrable (fun t => f (cut x t) (cut y t)) := by
  obtain ⟨a,b,l,h⟩ := hx.capped
  obtain ⟨c,d,m,k⟩ := hy.capped
  have i : IntegrableOn (fun t => f (cut x t) (cut y t)) (Ioc (min a c) (max b d)) volume :=
    ((hx.cutFunc.pair hy.cutFunc).map (Function.uncurry f)).integrable_of_isFiniteMeasure
  apply i.integrable_of_forall_notMem_eq_zero
  intro t ht'
  rcases not_and_or.mp ht' with lt|gt
  · obtain ⟨lt₁, lt₂⟩ := le_min_iff.mp (not_lt.mp lt)
    rw [anchor_le_iff.mp ((anchor_mono lt₁).trans l),
      anchor_le_iff.mp ((anchor_mono lt₂).trans m), ht]
  · obtain ⟨gt₁, gt₂⟩ := max_lt_iff.mp (not_le.mp gt)
    rw [le_anchor_iff.mp h _ gt₁, le_anchor_iff.mp k _ gt₂, hb]

theorem Simple.integrable (hx : Simple x)
    {f : Obj X → ℝ} (hb : f ⊥ = 0) (ht : f ⊤ = 0) :
    Integrable (fun t => f (cut x t)) :=
  hx.integrable₂ hx (f := fun a _ => f a) hb ht

omit [CutTheory X] in
theorem layer_eq {f : Obj X → ℝ} (hb : f ⊥ = 0) (x : X) (t : ℝ) :
    layer f x t = f (cut x t) - f (cut 0 t) := by
  simp [layer, cut_zero, apply_ite f, hb]

theorem Simple.integrable_layer (hx : Simple x)
    {f : Obj X → ℝ} (hb : f ⊥ = 0) : Integrable (layer f x) := by
  rw [funext (layer_eq hb x)]
  exact hx.integrable₂ simple_zero (f := fun a b => f a - f b) (sub_self _) (sub_self _)

end OAI.NumberTheory.ShaFiniteness
