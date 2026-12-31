module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.Peel
public import OAI.NumberTheory.Langlands.Sb.BoxPlusRank

/-!
# Simulation supply for peeling

Produce a proper countably complete filter of simulators that
* match true ranks,
* match OR of cylinders,
* project any old subobject to no larger size than true projection.

As usual these are pointwise eventual properties.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.PeelProof

open CategoryTheory.Langlands

open scoped Ac Tensor Topology
open Filter

variable {C D : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
  [Abel D] [Tensor D] [Measured D] [TensorMeasured D]
  {i : TFun C D} {I : C → Type} {o : Ops I} {t : Truth i o}
  {F : Filter (Sim I)}
  {X Y : C}

def left (o : Ops I) (x : I X) (Y : C) : I (X ⊗ₒ Y) :=
  o.both x (o.old ⊤)

def right (o : Ops I) (X : C) (y : I Y) : I (X ⊗ₒ Y) :=
  o.both (o.old ⊤) y

def either (o : Ops I) (x : I X) (y : I Y) : I (X ⊗ₒ Y) :=
  o.plus (left o x Y) (right o X y)

section
omit [Tensor C] [TensorMeasured C]

lemma hom_rank (e : IsoA X Y) (U : Sb X) : rk (e.hom.push U) = rk U :=
  (len C).sb_push_monic e.hom_monic _

lemma inv_rank (e : IsoA X Y) (U : Sb Y) : rk (e.inv.push U) = rk U :=
  hom_rank e.symm _

lemma quotient_len (U : Sb X) : len C U.quot = len C X - rk U := by
  rw [eq_sub_iff_add_eq, add_comm]
  exact (len C).sb_add_quot _

lemma push_rank (f : Mor X Y) (U : Sb X) :
    rk (f.push U) = rk (U ⊔ f.ker) - rk f.ker := by
  have h : rk (f.push U) + rk (U ⊓ f.ker) = rk U := (len C).sb_push_add ..
  linarith only [h, rk_sup_add_rk_inf U f.ker]

end

omit [TensorMeasured C] [TensorMeasured D] in
lemma sub_rank (c : Compared i) (U : Sb X) : rk (i.toAF.sub U) = rk U :=
  ((len D).rk_monic (c.exact.map_monic U.incl_monic)).trans (c.size _)

section Pure

omit [Measured C] [Measured D] [TensorMeasured C] [TensorMeasured D]

lemma right_cut (t : Truth i o) (X : C) (y : I Y) :
    t.cut (right o X y) = (i.mul X Y).hom.push ((tLeft (i X)).sub (t.cut y)) := by
  rw [right, t.both, t.old, AF.sub_top, Sb.top_tensor]

lemma either_cut (t : Truth i o) (x : I X) (y : I Y) :
    t.cut (either o x y) = (i.mul X Y).hom.push ((t.cut x).boxPlus (t.cut y)) := by
  rw [either, t.plus, right_cut, left, t.both, t.old, AF.sub_top, Sb.tensor_top,
    Sb.boxPlus, Mor.push_sup]

lemma bench_either (j : Bench i o) (x : I X) (y : I Y) :
    pairRead i j.H (j.cut (either o x y)) =
      leftCyl (j.cut x) (i Y) ⊔ rightCyl (i X) (j.cut y) := by
  rw [either, j.plus, pairRead, Mor.push_sup, ← j.left, ← j.right]
  rfl

lemma read_id (H : C) (U : Sb (H ⊗ₒ (X ⊗ₒ Y))) :
    pairRead (TFun.id C) H U = U := by
  change (H ◁ₐ aid _).push U = U
  simp

lemma home_both (B : Home o) (x : I X) (y : I Y) :
    B.cut (o.both x y) ≤ leftCyl (B.cut x) Y ⊓ rightCyl X (B.cut y) := by
  have := B.both x y
  rw [read_id] at this
  exact this

end Pure

omit [TensorMeasured C] in
lemma either_size (c : Compared i) (t : Truth i o) (x : I X) (y : I Y) :
    t.size (either o x y) = t.size x * len C Y + len C X * t.size y - t.size x * t.size y := by
  unfold Truth.size
  rw [either_cut, hom_rank, Sb.rk_boxPlus, c.size, c.size]

def lab (B : Home o) : Lab I := ⟨B.H, B.cut⟩

/-- Intermediate simulation properties. -/
structure Mimic (t : Truth i o) (F : Filter (Sim I)) : Prop where
  comp : Compared i
  size {X : C} (x : I X) : ∀ᶠ σ in F, rk (σ x) = t.size x
  old {X : C} (U : Sb X) : ∀ᶠ σ in F, σ (o.old U) = U
  plus {X : C} (x y : I X) : ∀ᶠ σ in F, σ x ⊔ σ y ≤ σ (o.plus x y)
  left_eq {X : C} (x : I X) (Y : C) : ∀ᶠ σ in F, (tRight Y).sub (σ x) = σ (left o x Y)
  right_eq {Y : C} (X : C) (y : I Y) : ∀ᶠ σ in F, (tLeft X).sub (σ y) = σ (right o X y)

omit [TensorMeasured C] in
lemma can_mimic (hc : CanSimulate C) (c : Compared i) (h : Approaches o t.size) :
    ∃ F : Filter (Sim I), F.NeBot ∧ CountableInterFilter F ∧ Mimic t F := by
  obtain ⟨A, l, B, hl, pos, lim⟩ := h
  have hf : Family l (lab ∘ B) t.size := by
    refine ⟨pos, lim, ?_, ?_⟩
    · intro X Y x y
      refine ⟨o.both x y, ?_, Eventually.of_forall fun a => home_both ..⟩
      unfold Truth.size
      rw [t.both, hom_rank, Sb.rk_tensor]
    · intro X Y x y
      refine ⟨either o x y, ?_, Eventually.of_forall fun a => ?_⟩
      · rw [either_size c, sub_add_cancel]
      · have := bench_either (B a) x y
        rw [read_id] at this
        exact this
  obtain ⟨F, ne, cpl, s⟩ := hc hf
  refine ⟨F, ne, cpl, c, s.rank, ?_, ?_, ?_, ?_⟩
  · intro X U
    apply s.old _ _ (Eventually.of_forall fun a => ?_)
    change (B a).cut _ = _
    rw [(B a).old]
    simp [lab]
  · intro X x y
    have aux (x' : I X) (h : ∀ a, (B a).cut x' ≤ (B a).cut (o.plus x y)) :
        ∀ᶠ σ in F, σ x' ≤ σ (o.plus x y) := by
      simpa using s.sends x' (o.plus x y) (aid X) (Eventually.of_forall fun a => by
        simp [lab]; exact h a)
    filter_upwards [aux x (fun a => by rw [(B a).plus]; exact le_sup_left),
      aux y (fun a => by rw [(B a).plus]; exact le_sup_right)]
    exact fun _ => sup_le
  · intro X x Y
    apply s.left _ _ (Eventually.of_forall fun a => ?_)
    have := (B a).left x Y
    rw [read_id] at this
    exact this.symm
  · intro Y X y
    apply s.right _ _ (Eventually.of_forall fun a => ?_)
    have := (B a).right X y
    rw [read_id] at this
    exact this.symm

namespace Mimic

variable (m : Mimic t F)
include m

lemma either_eq (x : I X) (y : I Y) :
    ∀ᶠ σ in F, σ (either o x y) = (σ x).boxPlus (σ y) := by
  filter_upwards [m.left_eq x Y, m.right_eq X y, m.plus (left o x Y) (right o X y),
    m.size x, m.size y, m.size (either o x y)] with σ l r p sx sy sb
  symm
  apply eq_of_le_of_rk_ge
  · rw [Sb.boxPlus, l, r]
    exact p
  · rw [sb, either_size m.comp, Sb.rk_boxPlus, sx, sy]

omit [TensorMeasured C] [TensorMeasured D] in
lemma projects {V : D} (k : I X) {q : Mor (i X) V} (hq : q.ker = t.cut k) (U : Sb X) :
    ∀ᶠ σ in F, ∀ {Z} (g : Mor X Z), g.ker = σ k →
      rk (g.push U) ≤ rk (q.push (i.toAF.sub U)) := by
  filter_upwards [m.old U, m.plus (o.old U) k, m.size k, m.size (o.plus (o.old U) k)]
    with σ old plus size both Z g hg
  rw [old] at plus
  have h := rk_mono plus
  unfold Truth.size at size both
  rw [both, t.plus, t.old] at h
  rw [push_rank, push_rank, hg, hq, size]
  exact sub_le_sub h le_rfl

end Mimic

lemma wl_ker (H : C) (f : Mor X Y) :
    (H ◁ₐ f).ker = (tLeft H).sub f.ker :=
  ((tLeft_exact H).sub_ker f).symm

def addLeft (X : C) {V : D} (q : Mor (i Y) V) : Mor (i (X ⊗ₒ Y)) (i X ⊗ₒ V) :=
  (i.mul X Y).inv ≫ₐ i X ◁ₐ q

omit [Measured C] [TensorMeasured C] in
lemma addLeft_ker (X : C) {V : D} {q : Mor (i Y) V} {k : I Y}
    (hq : q.ker = t.cut k) :
    (addLeft X q).ker = t.cut (right o X k) := by
  rw [addLeft, Mor.ker_seq, ← IsoA.push_eq_pull, wl_ker, hq, right_cut]

lemma Mimic.projects_pair (m : Mimic t F) {V : D} {q : Mor (i Y) V} {k : I Y}
    (hq : q.ker = t.cut k)
    (B : Home o) (x : I X) (y : I Y) :
    ∀ᶠ σ in F, ∀ {Z} (g : Mor Y Z), g.ker = σ k →
      rk (B.cut (o.both x (o.push g y))) ≤
        rk ((addLeft B.H (addLeft X q)).push (i.toAF.sub (B.cut (o.both x y)))) := by
  filter_upwards [m.right_eq X k, m.right_eq B.H (right o X k),
    m.projects _ (addLeft_ker B.H (addLeft_ker X hq)) (B.cut (o.both x y))]
    with σ h₁ h₂ p Z g hg
  have e : o.both x (o.push g y) = o.push (X ◁ₐ g) (o.both x y) := by
    rw [← o.both_push, o.push_id]
  rw [e, B.push]
  exact p (B.H ◁ₐ (X ◁ₐ g)) (by rw [wl_ker, wl_ker, hg, h₁, h₂])

end OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.PeelProof
