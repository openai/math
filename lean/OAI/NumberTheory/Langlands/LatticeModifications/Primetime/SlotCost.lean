module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Screenplay
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.SubtitleCaption
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Readings

/-!
# Slot cohort cost and carriage

Taking the Year spots themselves through the filter as specified subobjects
of the culminated Delta, *not* exact identification of spots with Era spreads
at this step.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open PIT Supply Keel Filter Cuisine Cube Sleeve
open scoped Ac Topology

theorem Title.Glyph.sup {I : Type} {U : UFrame I} {C : Ac.{0}} {D : I → Ac.{0}}
    [Abel C] [Measured C] [∀ i, Abel (D i)] [∀ i, Measured (D i)] [Serre.Available.{0}]
    {p : Screen U C D} {X : C} {x : ∀ i, D i} {a : Title p X x}
    {S T : Sb X} {s t : ∀ i, Sb (x i)} (hs : a.Glyph S s) (ht : a.Glyph T t) :
    a.Glyph (S ⊔ T) (fun i => s i ⊔ t i) := by
  unfold Title.Glyph
  rw [p.scales.exact.atSub_sup, hs, ht, ULPlan.sub_sup]

variable [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
  {C : Calendar} {T : C.Track}
  (P : Program T.era C.viewer Z)
  (p : ∀ e, Sleeve.Plan (T.row e) (C.v e) Z)

def rowSpot (a : Bool) (z : Z) (x : Qty) (u : ℚ) (A : Batch C.machine.N) (j : C.Row) :=
  (p j.1).spot j.2 z a x u (snippet C.replay A j)

variable [C.U.CI] [DeltaCI]

def cohort : P.Spots :=
  fun a z x u A => spot C.replay P.recipe (rowRecipe p) z x A (rowSpot p a z x u A)

namespace Screenplay
variable {P p} (h : Screenplay P p) {a : Bool} {x : Qty} {u u' : ℚ}
include h

omit [C.U.CI] [DeltaCI] in
theorem ep_spec {A} (s : Scheduled P a x u A) :
    (h.caption s).title.Glyph (P.epic a x u A)
      (fun j => (p j.1).epic a x u (snippet C.replay A j)) :=
  (card_glyph_iff C.replay (fun i => (C.viewer.lamp i).H) (h.caption s).fits _ _).mpr
    (h.ep s)

theorem cohort_spec {A} (s : Scheduled P a x u A) (z : Z) :
    ((h.caption s).blend z).delta.Glyph (cohort P p a z x u A) (rowSpot p a z x u A) :=
  spot_spec C.replay P.recipe (rowRecipe p) z x A Function.injective_id _ (h.caption s)

theorem covers {A} (s : Scheduled P a x u A) (z : Z) :
    (P.wage a).share z x u A ≤ cohort P p a z x u A :=
  spot_covers (π := C.replay) (x := x) (a := A) (z := z) (S := cohort P p a z x u A)
    (P.wage a) (fun j => (p j.1).wage j.2 a) u (h.caption s)
    (h.ep_spec s) (h.cohort_spec s z)

variable {A : C.Year → Tokens} {m : C.Year → Marker} {E : Battery C.machine} {c : ℝ}

theorem price (lease : P.lease a x u) (slot : Slot T.era A m x E c) (z : Z) :
    (len _).sb (cohort P p a z x u (.word A E)) = c * P.xi a x u z := by
  obtain ⟨d,lim,rows⟩ := slot_rows C.row_holds h.pad slot
  have s : Scheduled P a x u (.word A E) := ⟨lease,_,_,_,_,slot,rfl⟩
  refine tendsto_nhds_unique (h.cohort_spec s z).cost
    (weighted_close _ lim (lim.mul ((h.invoice lease z).comp C.proj.tendsto)) ?_)
  intro ε pos
  apply C.V.eventually_bind.mpr
  filter_upwards [h.preview, h.lease lease, C.V.eventually_bind.mp rows] with e go le slots
  filter_upwards [slots, go.predicts le z ε pos] with i slot test
  exact test slot

theorem carrier (lease : P.lease a x u) (lease' : P.lease (!a) x u')
    (slot : Slot T.era A m x E c) (z : Z) (car : P.cross a x u u' z) :
    cohort P p a z x u (.word A E) ≤ cohort P p (!a) z x u' (.word A E) := by
  obtain ⟨d,lim,rows⟩ := slot_rows C.row_holds h.pad slot
  have s : Scheduled P a x u (.word A E) := ⟨lease,_,_,_,_,slot,rfl⟩
  have t : Scheduled P (!a) x u' (.word A E) := ⟨lease',_,_,_,_,slot,rfl⟩
  refine (h.cohort_spec s z).le_of_spill (h.cohort_spec t z)
    (weighted_zero _ lim (fun _ => (len _).nonneg _) ?_)
  intro ε pos
  apply C.V.eventually_bind.mpr
  filter_upwards [h.preview, h.lease lease, h.lease lease', h.cross lease lease' car,
    C.V.eventually_bind.mp rows] with e go le le' ok slots
  filter_upwards [slots, go.carrier le le' z ok ε pos] with i slot test
  exact test slot

theorem capacity (lease : P.lease a x u) (lease' : P.lease (!a) x u')
    (slot : Slot T.era A m x E c) (z : Z) (δ : ℝ) (car : P.allow a x u u' z δ) :
    (len _).sb (cohort P p a z x u (.word A E) ⊔ cohort P p (!a) z x u' (.word A E)) ≤
      c * δ := by
  obtain ⟨d,lim,rows⟩ := slot_rows C.row_holds h.pad slot
  have s : Scheduled P a x u (.word A E) := ⟨lease,_,_,_,_,slot,rfl⟩
  have t : Scheduled P (!a) x u' (.word A E) := ⟨lease',_,_,_,_,slot,rfl⟩
  have bound : Tendsto (fun ε : ℝ => c * δ + ε * c) (𝓝[>] 0) (𝓝 (c * δ)) := by
    have near : Tendsto (fun ε => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (near.mul_const c).const_add (c * δ)
  apply ge_of_tendsto bound
  filter_upwards [self_mem_nhdsWithin] with ε pos
  apply le_of_tendsto_of_tendsto ((h.cohort_spec s z).sup (h.cohort_spec t z)).cost
    ((lim.mul_const δ).add (lim.const_mul ε))
  apply C.V.eventually_bind.mpr
  filter_upwards [h.preview, h.lease lease, h.lease lease', h.allow lease lease' car,
    C.V.eventually_bind.mp rows] with e go le le' ok slots
  filter_upwards [slots, go.capacity le le' z δ ok ε pos] with i slot test
  exact test slot

end Screenplay

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
