module

public import OAI.NumberTheory.Langlands.LMS.AggregateAPI
public import OAI.NumberTheory.Langlands.LMS.Disintegration.Geometry
public import OAI.NumberTheory.Langlands.LMS.Relation
public import OAI.NumberTheory.Langlands.LMS.DeterminationAPI

/-!
# Disintegration from generating data

Given an LMS and a generating relation to samples, closed under basic operations,
preserving average squared distances, we construct a compatible disintegration.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

universe u v
variable {C : Ac.{u}} [Tensor C] [Rows C] {S T : LMS C}
  {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}

section Pull
variable [RelTheory.{u}]

theorem Embedding.map_lattice_of_relTheory (f : S.Embedding T) {A} (x y : S A) :
    f (x ⊔ y) = f x ⊔ f y ∧ f (x ⊓ y) = f x ⊓ f y := by
  let F : Rel S T :=
    { has := fun x y => f x = y
      zero := f.map_zero
      act := by rintro _ _ _ _ rfl e; exact f.map_act ..
      shift := by rintro _ _ _ rfl t; exact f.map_shift ..
      sum := by rintro _ _ _ _ _ _ rfl rfl h; exact f.map_sum ..
      mul := by rintro _ _ _ _ _ _ rfl rfl; exact f.map_mul .. }
  have hi : F.Isometric := by rintro _ _ _ _ _ rfl rfl; exact (f.dist_map ..).symm
  obtain ⟨G, hFG, hi, hc⟩ := RelTheory.extend F hi
  have inG (z : S A) : G.has z (f z) := hFG rfl
  exact ⟨dist_eq_zero.mp (by rw [← hi (inG _) (hc.sup (inG x) (inG y)), dist_self]),
    dist_eq_zero.mp (by rw [← hi (inG _) (hc.inf (inG x) (inG y)), dist_self])⟩

def Disintegration.pull (d : Disintegration T μ L) (f : S.Embedding T) :
    Disintegration S μ L where
  rep x := d.rep (f x)
  integrable_dist_sq _ _ := d.integrable_dist_sq ..
  integral_dist_sq _ _ := by rw [d.integral_dist_sq, f.dist_map]
  rep_zero A := by rw [f.map_zero]; exact d.rep_zero ..
  rep_shift x t := by rw [f.map_shift]; exact d.rep_shift ..
  rep_act e x := by rw [f.map_act]; exact d.rep_act ..
  rep_sum h x y := by rw [f.map_sum]; exact d.rep_sum ..
  rep_mul x y := by rw [f.map_mul]; exact d.rep_mul ..
  rep_sup x y := by rw [(f.map_lattice_of_relTheory x y).1]; exact d.rep_sup ..
  rep_inf x y := by rw [(f.map_lattice_of_relTheory x y).2]; exact d.rep_inf ..

end Pull

structure DisintegrationInputs (S : LMS C) (μ : Measure Ω) (L : Ω → LMS C)
    (R : (A : Row C) → S A → ((i : Ω) → L i A) → Prop) : Prop
    extends IsBasicRel S L R where
  avg_dist_sq {A x y f g} : R A x f → R A y g →
    Average μ (dist x y ^ 2) (fun i => dist (f i) (g i) ^ 2)
  generates : S.Generates (fun {A} x => ∃ f, R A x f)

theorem exists_disintegration [RelTheory.{max u v}] [HaveAggregation.{u,v}]
    {C : Ac.{max u v}} [Tensor C] [Rows C] {S : LMS C} {L : Ω → LMS C}
    {R} (h : DisintegrationInputs S μ L R) :
    ∃ d : Disintegration S μ L, ∀ ⦃A x f⦄, R A x f → d.Rel x f := by
  have ha : AggregateInputs μ L (fun A f => ∃ x, R A x f) :=
    { zero := fun _ => ⟨_, h.zero _⟩
      shift := by rintro _ _ ⟨_, h₁⟩ t; exact ⟨_, h.shift h₁ t⟩
      act := by rintro _ _ e _ ⟨_, h₁⟩; exact ⟨_, h.act e h₁⟩
      sum := by rintro _ _ k _ _ ⟨_, h₁⟩ ⟨_, h₂⟩; exact ⟨_, h.sum k h₁ h₂⟩
      mul := by rintro _ _ _ _ ⟨_, h₁⟩ ⟨_, h₂⟩; exact ⟨_, h.mul h₁ h₂⟩
      integrable_dist_sq := by
        rintro _ _ _ ⟨_, h₁⟩ ⟨_, h₂⟩
        exact (h.avg_dist_sq h₁ h₂).integrable }
  obtain ⟨T, d, hd⟩ := exists_aggregate.{u,v} ha
  let F : S.Rel T :=
    { has := fun {A} x y => ∃ f, R A x f ∧ d.Rel y f
      zero := fun _ => ⟨_, h.zero _, d.rel_zero _⟩
      act := by rintro _ _ _ _ ⟨_, hx, hy⟩ e; exact ⟨_, h.act e hx, hy.act e⟩
      shift := by rintro _ _ _ ⟨_, hx, hy⟩ t; exact ⟨_, h.shift hx t, hy.shift t⟩
      sum := by
        rintro _ _ _ _ _ _ ⟨_, hx, hy⟩ ⟨_, hx', hy'⟩ k
        exact ⟨_, h.sum k hx hx', hy.sum hy' k⟩
      mul := by
        rintro _ _ _ _ _ _ ⟨_, hx, hy⟩ ⟨_, hx', hy'⟩
        exact ⟨_, h.mul hx hx', hy.mul hy'⟩ }
  have hi : F.Isometric := by
    rintro _ _ _ _ _ ⟨_, hx, hy⟩ ⟨_, hx', hy'⟩
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
      ((h.avg_dist_sq hx hx').eq (hy.avg_dist_sq hy') .rfl)
  have gen : S.Generates (fun x => ∃ y, F.has x y) := by
    intro G hG
    refine h.generates G ?_
    rintro A x ⟨f, hx⟩
    exact hG ⟨_, _, hx, (hd ⟨_, hx⟩).rel_lift⟩
  obtain ⟨g, hg, _⟩ := RelTheory.embedding F hi gen
  refine ⟨d.pull g, fun A x f hx => ?_⟩
  obtain ⟨y, hy⟩ := hd ⟨_, hx⟩
  exact show d.Rel (g x) f from (hg ⟨_, hx, hy⟩).symm ▸ hy

end OAI.NumberTheory.Langlands.LMS
