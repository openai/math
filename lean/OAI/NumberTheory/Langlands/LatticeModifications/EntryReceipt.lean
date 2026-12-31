module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Clone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite

public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Scenery.Stamp

/-!
# Station access after augmentation
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Supply PIT Filter
open scoped Topology

namespace PIT

variable {I : Type} {M : Machine I}

@[instance_reducible]
def Stamp.transfer (s : Stamp M) (R : M.Revision) : Stamp (M.revise R) where
  mark := s.mark
  aux := s.aux

end PIT

namespace Theme.Records.Augment

variable {I : Type} {T : Theme I} {U : UFrame I} {F G : Face} {m n : T.Records} {r : ℝ}
variable (h : Augment U F m G n r)
include h

variable {K : Ac.{0}} [Tensor K]
variable {x : Emission.Years K T} {p : x.Buttons}

lemma includes (st : x.Stocks U p)
    (m0 : ∀ᶠ i in U.f, (m i).Sound) (n0 : ∀ᶠ i in U.f, (n i).Sound)
    (a : Roles I) (b : Region (x.machine m)) :
    Hedge.Includes (M := x.machine m) (R := (x.machine n).R)
      ⟨m.station U F,a,b,.any _⟩
      ⟨n.station U G,a,b,.any _⟩ where
  filter := rfl
  kit := h.kit n0
  face := h.face
  roles := .of_forall fun _ => Set.Subset.rfl
  region := .of_forall fun _ => le_rfl
  guard := .of_forall fun _ _ _ _ _ _ _ => trivial
  covers := by
    filter_upwards [st,m0,n0,h.enlarges] with i t y z e
    exact t.covers _ _ y z e

lemma scaled {s : ℕ → ℕ} {d : Deck U}
    (a : x.Age U p s d F m) (n0 : ∀ᶠ i in U.f, (n i).Sound) :
    ((x.scenery.stamp m F).transfer (x.machine n).R).Scaled (n.station U G) r⁻¹ := by
  let stamp := x.scenery.stamp m F
  let y := stamp.transfer (x.machine n).R
  have z := (a.scenery.final a.decks).1
  have t : Tendsto (y.scale (n.station U G)) U.f (𝓝 r⁻¹) := by
    have rt := h.rate stamp.mark
      ((z.mark.and z.allowed.valid).mono fun _ w => ⟨w.1.1,w.2⟩)
    rw [← one_div]
    refine (z.factor.div rt h.pos.ne').congr fun i => ?_
    let m' := stamp.mark i
    let b := (x i).bench.rank (stamp.aux i)
    change ((m.scale i).unit m' * b) / ((m.scale i).unit m' / (n.scale i).unit m') =
      (n.scale i).unit m' * b
    rw [div_div_eq_mul_div, div_eq_iff ((m.scale i).unit_pos m').ne']
    ring
  refine ⟨⟨⟨?_,?_⟩,?_,z.spare,t.isBoundedUnder_le⟩,t⟩
  · exact ((h.kit n0).and z.allowed.valid).mono fun _ w => w.2.trans w.1.1
  · exact z.allowed.fits.mono fun _ f => f.enlarge h.face
  · exact z.mark.mono fun _ w => ⟨⟨w.1.1.trans h.slots,w.1.2.1,
      w.1.2.2.enlarge h.face⟩, fun _ => w.2 a.nonempty⟩

end Theme.Records.Augment

end OAI.NumberTheory.Langlands.LatticeModifications
