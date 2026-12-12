module

public import OAI.NumberTheory.Transcendence.Arith.Artin.BrauerPush
public import OAI.NumberTheory.Transcendence.Arith.Artin.Inflation

/-!
# Support through a quotient

Consider an additive invariant of representations of a finite group.
`Supported` means it vanishes on irreps nontrivial on a given subgroup.
For support on ker(f), pushing along f detects vanishing at zero.
Moreover if the invariant vanishes on pushforwards along e,
it vanishes everywhere provided f∘e has range equal to f's.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Artin

variable {k : Type} [Field k]
  {G : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] [CharZero k]
  {Q : Type} [Group Q] [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
  {M : Type*} [AddCommMonoid M]

def Supported (N : Subgroup G) (d : Artin k G → M) : Prop :=
  ∀ A : Artin k G, A.Irred → ¬ N ≤ A.ρ.ker → d A = 0

variable {A : Artin k G} (f : G →* Q) {d : Artin k G → M}

theorem Irred.dim_push_zero (h : A.Irred) (hk : ¬ f.ker ≤ A.ρ.ker) :
    (A.push f).dim = 0 := by
  by_contra hp
  have hp' := (A.push f).pair_self_pos (Nat.pos_of_ne_zero hp)
  rw [pair_push_left] at hp'
  obtain ⟨w,hw⟩ := h.pair_pos_iff.mp hp'
  apply hk
  refine le_trans ?_ (ker_le_of_injective w hw)
  intro g hg
  change (A.push f).ρ (f g) = 1
  rw [show f g = 1 from hg, map_one]

theorem IsAdditive.supported_push {d : Artin k Q → M} (hd : IsAdditive d) :
    Supported f.ker (fun A => d (A.push f)) :=
  fun _ h hk => hd.all.of_dim_zero (h.dim_push_zero f hk)

theorem IsAdditive.eq_of_irred {d' : Artin k G → M}
    (hd : IsAdditive d) (hd' : IsAdditive d')
    (he : ∀ A : Artin k G, A.Irred → d A = d' A) (A : Artin k G) : d A = d' A := by
  induction A using induction_on with
  | zero => rw [hd.base, hd'.base]
  | irred A h => exact he _ h
  | prod _ _ i j => rw [hd.prod, hd'.prod, i, j]
  | iso A B e i => rwa [← hd.congr e.character, ← hd'.congr e.character]

namespace Supported

omit [Finite G] [DiscreteTopology G] [CharZero k] in
lemma mono {N N' : Subgroup G} (h : Supported N d) (he : N' ≤ N) :
    Supported N' d :=
  fun A ha hk => h A ha (fun hn => hk (he.trans hn))

variable (h : Supported f.ker d) (hd : IsAdditive d)
include h hd

/-- A supported invariant factors through pushforward. -/
theorem projects (hf : Function.Surjective f) (A : Artin k G) :
    d A = d ((A.push f).pull f) := by
  refine hd.eq_of_irred ((hd.compPull f).compPush f) ?_ A
  intro B hb
  by_cases hk : f.ker ≤ B.ρ.ker
  · exact hd.congr (B.character_coindInflate f hf _ _ hk).symm
  rw [h B hb hk]
  exact ((hd.compPull f).supported_push f B hb hk).symm

lemma projects_range (A : Artin k G) :
    d A = d ((A.push f.rangeRestrict).pull f.rangeRestrict) :=
  projects f.rangeRestrict (by rwa [MonoidHom.ker_rangeRestrict]) hd f.rangeRestrict_surjective A

/-- If the pushforward vanishes, so does the invariant. -/
theorem zero_of_dim_push_zero (ha : (A.push f).dim = 0) : d A = 0 := by
  rw [h.projects_range f hd]
  apply (hd.compPull f.rangeRestrict).all.of_dim_zero
  have he : (A.push f.rangeRestrict).pushSub.character = (A.push f).character :=
    character_push_push ..
  rw [← dim_eq_of_character_eq _ _ he, pushSub, dim_fromOpen] at ha
  exact (mul_eq_zero.mp ha).resolve_left Subgroup.FiniteIndex.index_ne_zero

variable {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H]

/-- Ascent of vanishing through subgroups with same image. -/
theorem ascend (e : H →* G)
    (he : ∀ x : G, ∃ y : H, f (e y) = f x)
    (hz : ∀ B : Artin k H, d (B.push e) = 0) (A : Artin k G) :
    d A = 0 := by
  let q := f.rangeRestrict
  have hep : Function.Surjective (q.comp e) := by
    rintro ⟨_,x,rfl⟩
    obtain ⟨y,hy⟩ := he x
    exact ⟨y,Subtype.ext hy⟩
  let B := (A.push q).pull (q.comp e)
  rw [← hz B, h.projects_range f hd A, h.projects_range f hd (B.push e)]
  refine (hd.compPull q).congr ?_
  rw [character_push_push]
  exact (character_pull_push _ _ hep).symm

end Supported

end Artin

end OAI.NumberTheory.Transcendence
