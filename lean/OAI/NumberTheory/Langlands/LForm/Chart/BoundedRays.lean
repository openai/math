module

public import OAI.NumberTheory.Langlands.Velocity
import OAI.NumberTheory.Langlands.VelocityClosure
import OAI.NumberTheory.Langlands.Tits
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Rays from bounded lattices and asymptotic classes
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LForm.Chart

open scoped Ac
open _root_.Filter

universe u
variable [GenericKit.{u}] [VelocityKit.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {P : FG C} {L : LForm P} {A : FB C}
    {a : L.Chart A}

def HasVelocity (a : L.Chart A) (f : ℝ → BL A) (F : Score2 (Sb P)) : Prop :=
  ∀ t, 0 ≤ t → a.embed (f t) = (L.velocity F).ray (a.embed (f 0)) t

def LatticeRay (f : ℝ → BL A) : Prop :=
  ∀ s t, 0 ≤ s → 0 ≤ t → d₂ (f s) (f t) = |s - t| * d₂ (f 1) (f 0)

variable {f g : ℝ → BL A} {F G : Score2 (Sb P)}

attribute [local instance] BT.cat

theorem HasVelocity.parallel (h : a.HasVelocity f F) (k : a.HasVelocity g G) :
    (∃ M, ∀ t, 0 ≤ t → d₂ (f t) (g t) ≤ M) ↔ F = G := by
  constructor
  · rintro ⟨M,e⟩
    have eq : (L.velocity F).ray (a.embed (f 0)) = (L.velocity G).ray (a.embed (f 0)) := by
      funext t
      rcases le_total t 0 with ht|ht
      · rw [Tits.ray_nonpos _ _ ht,Tits.ray_nonpos _ _ ht]
      · simpa using ((L.velocity F).isGeoRay (a.embed (f 0))).asymptotic_bounded
          (L.velocity G) (a.embed (g 0)) M (by
            filter_upwards [eventually_ge_atTop 0] with s hs
            rw [← h s hs,← k s hs,a.dist_embed]
            exact e s hs) ht
    apply L.velocity.injective
    simpa using congrArg titsEnd eq
  · rintro rfl
    refine ⟨d₂ (f 0) (g 0), fun t ht => ?_⟩
    rw [← a.dist_embed,← a.dist_embed,h t ht,k t ht]
    exact Tits.ray_dist_le ..

theorem HasVelocity.spec (h : a.HasVelocity f F) :
    LatticeRay f ∧ F.Bounded := by
  constructor
  · intro s t hs ht
    rw [← a.dist_embed, ← a.dist_embed, h s hs,h t ht,h 1 zero_le_one]
    simpa using (L.velocity F).isGeoRay (a.embed (f 0)) hs ht
  · apply (a.velocity_bounded (f 0) F).mp
    intro t
    rcases le_total t 0 with ht|ht
    · exact ⟨f 0,(Tits.ray_nonpos _ _ ht).symm⟩
    exact ⟨f t,h t ht⟩

theorem LatticeRay.velocity (h : LatticeRay f) (a : L.Chart A) :
    ∃! F, a.HasVelocity f F := by
  have hr : IsGeoRay (a.embed ∘ f) := by
    intro s t hs ht
    simpa using h s t hs ht
  obtain ⟨F,hF⟩ := L.velocity.surjective (titsEnd (a.embed ∘ f))
  have e : a.HasVelocity f F := by
    intro t ht
    rw [hF]
    exact (hr.titsEnd_ray ht).symm
  exact ⟨F,e,fun _ k => (k.parallel e).mp ⟨0,by simp⟩⟩

theorem HasVelocity.unique_lattice (h : a.HasVelocity f F) (k : a.HasVelocity g F)
    (e : f 0 = g 0) (t : ℝ) (ht : 0 ≤ t) : f t = g t := by
  apply le_antisymm
  · rw [← a.embed_le,h t ht,k t ht,e]
  · rw [← a.embed_le,h t ht,k t ht,e]

theorem exists_of_bounded (a : L.Chart A) (hf : F.Bounded) (B : BL A) :
    ∃ f, a.HasVelocity f F ∧ f 0 = B := by
  choose f h using (a.velocity_bounded B F).mpr hf
  have e : a.embed (f 0) = a.embed B := by simpa using h 0
  exact ⟨f, fun t _ => by rw [h t,e], le_antisymm (a.embed_le.mp e.le) (a.embed_le.mp e.ge)⟩

end OAI.NumberTheory.Langlands.LForm.Chart
