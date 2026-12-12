module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Lift
public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
import OAI.NumberTheory.Transcendence.Groups.RSys.MTProj
import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup
import OAI.NumberTheory.Transcendence.Groups.Representation.Basic
import OAI.NumberTheory.Transcendence.Groups.Group.Image
import OAI.NumberTheory.Transcendence.MumfordTate.G.Tests

/-!
# Projecting comparisons
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Groups Matrix

variable {K : Type} [Field K] {s : K →+* ℂ}
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
variable {X : Lens s n} {Y : Lens s m}
variable (p : Nat.Primes)

def Red (X : Lens s n) : Prop := ∀ p, Reductive (zIdentityComponent (Mono X p))


lemma zClosed_mono : ZClosed (Mono X p : Set (GL n ℂ)) := zClosed_zSubgroupClosure _

private lemma mono_le : Mono X p ≤ X.group :=
  (zSubgroupClosure_le_iff X.zClosed_group).mpr (by rintro _ ⟨g, rfl⟩; exact X.T_mem_group _)

variable (q : X.GeneratedBy Y)

private lemma map_mono :
    ((Mono Y p).subgroupOf Y.group).map q.rep = Mono X p := by
  let f : GalAt s → Y.group := fun σ => ⟨_, Y.T_mem_group (.et p σ)⟩
  have h := q.regular_rep.map_zSubgroupClosure_on Y.zClosed_group (Set.range f)
  rw [← Set.range_comp, ← Set.range_comp,
    show q.rep ∘ f = fun σ => X.T (.et p σ) from funext (fun _ => congrArg Subtype.val (q.proj_genElt (.inl _)))] at h
  exact h

private lemma map_mono₀ :
    ((zIdentityComponent (Mono Y p)).subgroupOf Y.group).map q.rep =
      zIdentityComponent (Mono X p) := by
  rw [← map_mono p q, ← zIdentityComponent_subgroupOf (mono_le p)]
  have : Affine Y.group := Y.zClosed_group.affine
  exact q.regular_rep.map_zIdentityComponent ((zClosed_mono p).subgroupOf _)


include q in
lemma Contained.of_gen (h : Contained Y) : Contained X := by
  intro p
  rw [← q.map_mt, ← map_mono₀ p q]
  exact Subgroup.map_mono (Subgroup.comap_mono (h p))

include q in
lemma Compared.of_gen (h : Compared Y) : Compared X := by
  intro p
  rw [← q.map_mt, ← map_mono₀ p q, h]

include q in
lemma Red.of_gen (h : Red Y) : Red X := by
  intro p
  rw [← map_mono₀ p q,
    ← Subgroup.inclusion_range ((zIdentityComponent_le _).trans (mono_le p)),
    ← MonoidHom.range_comp]
  exact (h p).range _ (q.regular_rep.monoidHom_comp (regular_subgroup_inclusion _))


lemma Red.semisimple [StructureTheory] (h : Red X) : EtSemisimple X := by
  intro p U hu
  have hc := zClosed_mono (X := X) p
  have hr : Reductive (Mono X p) := by
    rw [hc.theory.reductive_iff, ← hc.theory.radical_component,
      ← hc.zIdentityComponent.theory.reductive_iff]
    exact h p
  have hle : Mono X p ≤ glSubStabilizer U :=
    (zSubgroupClosure_le_iff (zClosed_glSubStabilizer U)).mpr
      (by rintro _ ⟨σ, rfl⟩; exact mem_glSubStabilizer.mpr (hu σ))
  obtain ⟨V, hv, hcompl⟩ := ssRep_iff.mp (hr.ssRep (coeffRegular_taut _)) U
    (fun g => mem_glSubStabilizer.mp (hle g.prop))
  exact ⟨V, hcompl, fun σ => hv ⟨_, subset_zSubgroupClosure _ ⟨σ, rfl⟩⟩⟩

lemma EtSemisimple.absolute (h : EtSemisimple X) : SemisimpleAbsolute X := by
  intro p L _ _ _ t ht ρ hρ
  apply ssRep_of_map _ (Arith.Local.stdEmb p)
  apply ssRep_iff.mpr
  intro U hu
  obtain ⟨V, hc, hv⟩ := h p U (by
    intro σ
    obtain ⟨τ, he⟩ := (hρ.range _ ht).le ⟨σ, rfl⟩
    rw [← he]
    exact hu τ)
  refine ⟨V, fun τ => ?_, hc⟩
  obtain ⟨σ, he⟩ := (hρ.range _ ht).ge ⟨τ, rfl⟩
  change MatStable (GeneralLinearGroup.map _ (ρ τ)).val V
  beta_reduce at he
  erw [← he]
  exact hv σ

/-- The bounds on algebraic groups needed at a lens. -/
structure Bounds (X : Lens s n) (a : Prop) : Prop where
  contained : Contained X
  red : Red X
  compared : a → Compared X

variable {a b : Prop}

include q in
lemma Bounds.of_gen (h : Bounds Y a) : Bounds X a where
  contained := h.contained.of_gen q
  red := h.red.of_gen q
  compared ha := (h.compared ha).of_gen q

lemma Bounds.imp (h : Bounds Y a) (g : b → a) : Bounds Y b :=
  ⟨h.contained, h.red, fun hb => h.compared (g hb)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
