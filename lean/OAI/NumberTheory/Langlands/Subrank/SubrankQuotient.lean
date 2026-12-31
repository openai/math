module

public import OAI.NumberTheory.Langlands.Subrank

/-! Ranked lattice associated to a non-strict valuation. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Subrank

variable {L : Type*} [Lattice L] (r : Subrank L)

/-- Relation of distance zero. -/
def setoid : Setoid L where
  r x y := r.dist x y = 0
  iseqv.refl := r.dist_self
  iseqv.symm := fun h => (r.dist_comm ..).trans h
  iseqv.trans := by
    intro x y z h₁ h₂
    refine le_antisymm ((r.dist_triangle x y z).trans ?_) (r.dist_nonneg ..)
    rw [h₁, h₂, add_zero]

/-- Strict rank quotient. -/
def Space := Quotient r.setoid

/-- Projection to rank space. -/
def proj : L → r.Space := Quotient.mk _

lemma surjective_proj : Function.Surjective r.proj := Quotient.mk_surjective

lemma proj_eq_proj {x y : L} : r.proj x = r.proj y ↔ r.dist x y = 0 :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

lemma compatible {x y z w : L} (h : r.dist x y = 0) (h' : r.dist z w = 0) :
    r.dist (x ⊔ z) (y ⊔ w) = 0 ∧ r.dist (x ⊓ z) (y ⊓ w) = 0 := by
  rw [← add_eq_zero_iff_of_nonneg (r.dist_nonneg ..) (r.dist_nonneg ..)]
  apply le_antisymm _ (add_nonneg (r.dist_nonneg ..) (r.dist_nonneg ..))
  simpa only [h, h', add_zero] using r.dist_sup_inf x y z w

section

local instance : Max r.Space :=
  ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => (r.compatible h h').1⟩

local instance : Min r.Space :=
  ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => (r.compatible h h').2⟩

instance : Lattice r.Space := fast_instance% Lattice.mk'
  (fun x y => Quotient.inductionOn₂ x y fun a b => congrArg r.proj (sup_comm a b))
  (fun x y z => Quotient.inductionOn₃ x y z fun a b c => congrArg r.proj (sup_assoc a b c))
  (fun x y => Quotient.inductionOn₂ x y fun a b => congrArg r.proj (inf_comm a b))
  (fun x y z => Quotient.inductionOn₃ x y z fun a b c => congrArg r.proj (inf_assoc a b c))
  (fun x y => Quotient.inductionOn₂ x y fun a b => congrArg r.proj (@sup_inf_self _ _ a b))
  (fun x y => Quotient.inductionOn₂ x y fun a b => congrArg r.proj (@inf_sup_self _ _ a b))

end

@[simp] lemma proj_sup (x y : L) : r.proj (x ⊔ y) = r.proj x ⊔ r.proj y := rfl
@[simp] lemma proj_inf (x y : L) : r.proj (x ⊓ y) = r.proj x ⊓ r.proj y := rfl

lemma proj_le_proj {x y : L} : r.proj x ≤ r.proj y ↔ r.gap x y = 0 := by
  rw [← inf_eq_left, ← proj_inf, proj_eq_proj, r.dist_of_le inf_le_left, gap]

lemma proj_mono : Monotone r.proj :=
  fun _ _ h => r.proj_le_proj.mpr (r.gap_of_le h)

instance [OrderBot L] : OrderBot r.Space where
  bot := r.proj ⊥
  bot_le x := Quotient.inductionOn x fun y => r.proj_mono (bot_le (a := y))

instance [OrderTop L] : OrderTop r.Space where
  top := r.proj ⊤
  le_top x := Quotient.inductionOn x fun y => r.proj_mono (le_top (a := y))

instance [BoundedOrder L] : BoundedOrder r.Space := { }

@[simp] lemma proj_bot [OrderBot L] : r.proj ⊥ = ⊥ := rfl
@[simp] lemma proj_top [OrderTop L] : r.proj ⊤ = ⊤ := rfl

instance : Ranked r.Space where
  rk := Quotient.lift r fun a b (h : r.dist a b = 0) =>
    sub_eq_zero.mp (by
      obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (r.gap_nonneg ..) (r.gap_nonneg ..)).mp h
      rw [sub_eq_gap_sub, h₁, h₂, sub_self])
  rk_strictMono := by
    intro x y
    obtain ⟨x, rfl⟩ := r.surjective_proj x
    obtain ⟨y, rfl⟩ := r.surjective_proj y
    intro h
    have hxy := r.proj_le_proj.mp h.le
    have hyx := mt r.proj_le_proj.mpr h.not_ge
    change r x < r y
    rw [← sub_pos, sub_eq_gap_sub, hxy, sub_zero]
    exact (r.gap_nonneg ..).lt_of_ne' hyx
  rk_sup_add_rk_inf x y := Quotient.inductionOn₂ x y fun a b => r.mod a b

@[simp] lemma rk_proj (x : L) : rk (r.proj x) = r x := rfl
@[simp] lemma gap_proj (x y : L) : Langlands.gap (r.proj x) (r.proj y) = r.gap x y := rfl
@[simp] lemma rdist_proj (x y : L) : rdist (r.proj x) (r.proj y) = r.dist x y := rfl

instance : MetricSpace r.Space := Ranked.metricSpace _


namespace Space

variable {r}

/-- Representative of a class. -/
def out (x : r.Space) : L := Quotient.out x

@[simp] lemma proj_out (x : r.Space) : r.proj x.out = x := Quotient.out_eq x

end Space

/-- Lift an operation to the quotient, totalized. -/
def onSpace {M : Sort*} (f : L → M) (x : r.Space) : M := f x.out

lemma onSpace_proj {M : Sort*} {f : L → M}
    (h : ∀ a b, r.proj a = r.proj b → f a = f b) (x : L) :
    r.onSpace f (r.proj x) = f x :=
  h _ _ (Space.proj_out _)

open Classical in
/-- Make a subrank from a function, totalized by zero. -/
def ofFun (f : L → ℝ) : Subrank L :=
  if h : Monotone f ∧ ∀ a b, f (a ⊔ b) + f (a ⊓ b) = f a + f b then ⟨f, h.1, h.2⟩ else
    ⟨fun _ => 0, monotone_const, fun _ _ => rfl⟩

lemma coe_ofFun {f : L → ℝ} (hm : Monotone f)
    (h : ∀ a b, f (a ⊔ b) + f (a ⊓ b) = f a + f b) : (ofFun f).toFun = f := by
  rw [ofFun, dite_eq_left ⟨hm, h⟩]

end OAI.NumberTheory.Langlands.Subrank
