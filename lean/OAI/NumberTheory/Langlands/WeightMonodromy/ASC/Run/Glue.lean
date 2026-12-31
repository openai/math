module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Law
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw
import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps

/-!
# Gluing cuts on disjoint location pieces
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open GaloisReciprocity

variable {K : Sky} {S : Static} {F : Surface K S} {A : Alphabet} {X Y Z : Shape K}
variable {D : (F.slot X).Cut A} {W : (F.slot Y).Cut A} {D' : (F.slot Z).Cut A}

structure Glue (D : (F.slot X).Cut A) (W : (F.slot Y).Cut A) (D' : (F.slot Z).Cut A) : Prop where
  extend : Extend D W D'
  left : X.side = Z.side
  right : Y.side = Z.side

namespace Glue

private theorem mkPartition (sx : X.side = Z.side) (sy : Y.side = Z.side)
    (apart : X.Apart Y) (ae : ∀ᵐ z ∂K.κ, Z.thick z = X.thick z + Y.thick z) :
    Z.Partition (fun i => cond i X Y) :=
  Shape.partition_of_apart
    (by rintro (_|_); exact sy; exact sx)
    (by
      rintro (_|_) (_|_) h
      · exact (h rfl).elim
      · exact apart.symm
      · exact apart
      · exact (h rfl).elim)
    (by simpa using ae)

theorem make (s : F.SlotLaw) (sx : X.side = Z.side) (sy : Y.side = Z.side)
    (apart : X.Apart Y) (ae : ∀ᵐ z ∂K.κ, Z.thick z = X.thick z + Y.thick z)
    (D : (F.slot X).Cut A) (W : (F.slot Y).Cut A) :
    ∃ D' : (F.slot Z).Cut A, Glue D W D' := by
  have P := mkPartition sx sy apart ae
  obtain ⟨T,h⟩ := (s.split P).onto (A := A) (fun | true => D | false => W)
  exact ⟨T, ⟨P.mask true, P.mask false, apart, ae, h true, h false⟩, sx, sy⟩

variable (g : Glue D W D')
include g

theorem partition : Z.Partition (fun i => cond i X Y) := by
  obtain ⟨_, _, ha, he, _⟩ := g.extend
  exact mkPartition g.left g.right ha he

theorem mass : Z.mass = X.mass + Y.mass := by
  simpa using g.partition.mass_eq

theorem x : X.Mask Z := g.partition.mask true

theorem y : Y.Mask Z := g.partition.mask false

theorem res_left : (F.res g.x).cut D' = D := by
  obtain ⟨_, _, _, _, h, _⟩ := g.extend
  exact h

theorem res_right : (F.res g.y).cut D' = W := by
  obtain ⟨_, _, _, _, _, h⟩ := g.extend
  exact h

theorem apart : X.Apart Y := g.partition.apart (i := true) (j := false) (by decide)

theorem push {B} (p : Port A B) :
    Glue ((F.slot X).push p D) ((F.slot Y).push p W) ((F.slot Z).push p D') := by
  obtain ⟨hm, hn, ha, he, hl, hr⟩ := g.extend
  exact ⟨⟨hm, hn, ha, he, by rw [Beam.cut_push, hl], by rw [Beam.cut_push, hr]⟩,
    g.left, g.right⟩

variable (s : F.SlotLaw)
include s

theorem len :
    Z.mass * rk D' = X.mass * rk D + Y.mass * rk W := by
  rw [(s.split g.partition).rk_eq D', Finset.mul_sum]
  simp only [← mul_assoc, g.partition.mass_mul_weight, Fintype.sum_bool]
  simp only [← g.res_left, ← g.res_right]
  rfl

theorem pair (C : S.Flag A) :
    Z.mass * ((F.slot Z).play C).pair (.ind D') =
      X.mass * ((F.slot X).play C).pair (.ind D) +
      Y.mass * ((F.slot Y).play C).pair (.ind W) := by
  change Z.mass * ((F.slot Z).play C).pair (Score2.ind D') = _
  rw [(s.split g.partition).pair_eq _ (Score2.ind D'), Finset.mul_sum]
  simp only [← mul_assoc, g.partition.mass_mul_weight, Beam.flag_play,
    Beam.flag_ind, Fintype.sum_bool]
  simp only [← g.res_left, ← g.res_right]
  rfl

theorem decomp : F.into g.x.starts D ⊔ F.into g.y.starts W = D' := by
  apply (s.split g.partition).inj
  rintro (_|_)
  · change (F.res g.y).cut _ = _
    rw [(s.res_exact _).sup]
    unfold Surface.res Surface.proj
    rw [s.crop_into_of_apart _ _ g.apart.symm, s.crop_into, bot_sup_eq]
    exact g.res_right.symm
  · change (F.res g.x).cut _ = _
    rw [(s.res_exact _).sup]
    unfold Surface.res Surface.proj
    rw [s.crop_into_of_apart _ _ g.apart, s.crop_into, sup_bot_eq]
    exact g.res_left.symm

theorem layers {P : S.Flag A → Prop} (d : Layers P D) (w : Layers P W) :
    Layers P D' := by
  obtain ⟨ι, _, U, p, u, hu⟩ := d
  obtain ⟨ι', _, V, q, v, hv⟩ := w
  have part : Z.Partition (Sum.elim U V) := by
    constructor
    · rintro (i|i)
      · exact (p.side i).trans g.left
      · exact (q.side i).trans g.right
    · rintro (i|i)
      · exact (p.mask i).trans g.x
      · exact (q.mask i).trans g.y
    · obtain ⟨_, _, _, he, _, _⟩ := g.extend
      filter_upwards [he, p.ae, q.ae] with z hz hx hy
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, hz, hx, hy]
  refine ⟨_, _, _, part, Sum.elim u v, ?_⟩
  rintro (i|i)
  · obtain ⟨hr, hs, hp, he⟩ := hu i
    refine ⟨hr, hs, hp, ?_⟩
    change (F.res ((p.mask i).trans g.x)).cut _ = _
    rw [s.res_trans (p.mask i) g.x, Beam.cut_comp, g.res_left, he]
    rfl
  · obtain ⟨hr, hs, hp, he⟩ := hv i
    refine ⟨hr, hs, hp, ?_⟩
    change (F.res ((q.mask i).trans g.y)).cut _ = _
    rw [s.res_trans (q.mask i) g.y, Beam.cut_comp, g.res_right, he]
    rfl

end Glue

/-- Convert ν-length at high ranking. -/
theorem lenν_eq (s : F.SlotLaw) (hi : X.side = .high) (D : (F.slot X).Cut A) :
    lenν D = X.mass * rk D := by
  have e := s.len_eq D
  rw [hi] at e
  exact e.symm

variable {I : Type} {P : Palette S K.G I} {E : Engine F P}

theorem fee_sup (h : E.FeeLaw) (reg : X.Regular) (short : X.Short)
    (D W : (F.slot X).Cut P.full) :
    E.fee (D ⊔ W) ≤ E.fee D + E.fee W := by
  have e := h.charges reg short (ι := Empty) Empty.elim Empty.elim
    ⟨fun i => i.elim, fun {i} => i.elim⟩ D W
  simp only [Finset.univ_eq_empty, Finset.sum_empty, EReal.coe_zero, add_zero] at e
  exact (le_add_of_nonneg_right (h.nonneg reg short _)).trans e

theorem Glue.xi {D : (F.slot X).Cut P.full} {W : (F.slot Y).Cut P.full}
    {D' : (F.slot Z).Cut P.full} (g : Glue D W D')
    (s : F.SlotLaw) (h : E.FeeLaw)
    (rx : X.Regular) (ry : Y.Regular) (rz : Z.Regular) (short : Z.Short)
    (hi : Z.side = .high) :
    E.xi D' ≤ E.xi D + E.xi W := by
  let U := F.into g.x.starts D
  let V := F.into g.y.starts W
  have f : E.fee D' ≤ E.fee U + E.fee V := by
    simpa only [g.decomp s] using fee_sup h rz short (F.into g.x.starts D) (F.into g.y.starts W)
  have eu : E.xi U = E.xi D := h.xi_into _ rx rz short D
  have ev : E.xi V = E.xi W := h.xi_into _ ry rz short W
  have el : lenν D' = lenν U + lenν V := by
    simp only [lenν_eq s hi]
    change _ = F.len (F.into _ D) + F.len (F.into _ W)
    rw [s.len_into _ g.left, s.len_into _ g.right]
    exact g.len s
  rw [← eu, ← ev]
  unfold Engine.xi
  rw [el, mul_add]
  apply (EReal.sub_le_sub f le_rfl).trans
  apply le_of_eq
  have sub (x : EReal) (r : ℝ) : x - ↑r = x + ↑(-r) := by rw [EReal.coe_neg]; rfl
  rw [sub, sub, sub, neg_add, EReal.coe_add]
  ac_rfl


end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
