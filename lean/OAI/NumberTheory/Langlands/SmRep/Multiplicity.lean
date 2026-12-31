module

public import OAI.NumberTheory.Langlands.SmRep.OuterIrred

/-!
# Multiplicity representations and factorization
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open scoped TensorProduct

section

variable (τ : SmRep (G × H))

def rightOnLeft (h : H) : (τ.pull (.inl G H)).Hom (τ.pull (.inl G H)) :=
  ⟨τ.ρ (1,h),fun g x => by
    change τ.ρ (1,h) (τ.ρ (g,1) x) = τ.ρ (g,1) (τ.ρ (1,h) x)
    rw [← ρ_mul, ← ρ_mul]; simp⟩

variable (π : SmRep G)

/-- The full multiplicity space is smooth for finitely generated source. -/
@[instance_reducible]
def multiplicity (hp : π.FG) : SmRep H where
  V := π.Hom (τ.pull (.inl G H))
  ρ := {
    toFun h := Hom.llcomp _ _ _ (τ.rightOnLeft h)
    map_one' := LinearMap.ext fun f => Hom.ext fun x => τ.ρ_one (f x)
    map_mul' h k := LinearMap.ext fun f => Hom.ext fun x => by
      change τ.ρ (1,h*k) (f x) = τ.ρ (1,h) (τ.ρ (1,k) (f x))
      rw [← ρ_mul]; simp
  }
  smooth f := by
    obtain ⟨s,hs,hg⟩ := hp
    have := hs.to_subtype
    have he : ∀ᶠ h in 𝓝 (1 : H), ∀ x : s, τ.ρ (1,h) (f x) = f x :=
      eventually_all.mpr fun x => (τ.pull (.inr G H)).smooth _
    exact he.mono fun _ h => Hom.ext_of_span hg _ _ fun x hx => h ⟨x,hx⟩

variable {τ π}

variable (τ)

def multiplicityEval (hp : π.FG) :
    (π.outer (τ.multiplicity π hp)).Hom τ :=
  Hom.tensorLift (π.pull (.fst G H)) ((τ.multiplicity π hp).pull (.snd G H)) τ
    (Hom.forget π (τ.pull (.inl G H))).flip (by
      rintro ⟨g,h⟩ x (f : π.Hom (τ.pull (.inl G H)))
      change τ.ρ (1,h) (f (π.ρ g x)) = τ.ρ (g,h) (f x)
      rw [f.comm]
      change τ.ρ (1,h) (τ.ρ (g,1) (f x)) = _
      rw [← ρ_mul]; simp)

@[simp] lemma multiplicityEval_tmul (hp : π.FG) (x : π) (f : π.Hom (τ.pull (.inl G H))) :
    τ.multiplicityEval hp (x ⊗ₜ[ℂ] f) = f x := by
  rw [multiplicityEval, Hom.tensorLift_tmul]; rfl

lemma multiplicityEval_injective (hp : π.Irred) (he : π.ScalarEnd) :
    Function.Injective (τ.multiplicityEval hp.fg) := by
  rw [← Hom.ker_eq_bot]
  apply Sub.bot_of_columns _ hp he
  rw [← le_bot_iff]
  intro f hf
  change (f : π.Hom (τ.pull (.inl G H))) = 0
  apply Hom.ext
  intro x
  have hz : τ.multiplicityEval hp.fg (x ⊗ₜ[ℂ] f) = 0 := hf x
  rw [multiplicityEval_tmul] at hz
  exact hz

end

namespace Irred

variable {τ : SmRep (G × H)} {π : SmRep G}
variable {i : π.Hom (τ.pull (.inl G H))}

lemma multiplicityEval_bijective (h : τ.Irred) (hp : π.Irred) (he : π.ScalarEnd) (hi : i ≠ 0) :
    Function.Bijective (τ.multiplicityEval hp.fg) := by
  refine ⟨τ.multiplicityEval_injective hp he, h.surjective ?_⟩
  intro hz
  apply hi
  apply Hom.ext
  intro x
  rw [← τ.multiplicityEval_tmul hp.fg x i,hz]; rfl

lemma factors_of_contains (h : τ.Irred) (hp : π.Irred) (he : π.ScalarEnd) (hi : i ≠ 0) :
    ∃ σ : SmRep H, σ.Irred ∧ τ.IsIso (π.outer σ) := by
  let e := (τ.multiplicityEval hp.fg).ofBijective (h.multiplicityEval_bijective hp he hi)
  exact ⟨_, (e.irred_iff.mpr h).of_outer_right, e.symm.isIso⟩

end Irred

end OAI.NumberTheory.Langlands.SmRep
