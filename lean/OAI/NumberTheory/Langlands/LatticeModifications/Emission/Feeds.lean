module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual

/-!
# Compatibility under reindexing

Row criterion for passing solutions and fractions forward.
Used for all of
* two equivalent specializations over the same branch;
* repeating the specialization on a larger speed;
* a family specialization and its individual components.

In the last case the consequence is itself almost-everywhere:
e.g. any solution pair happening globally descends to solution pairs
almost everywhere.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Filter PIT Supply
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I I' J J' : Type} {U : UFrame I} {V : UFrame J}
variable {U' : UFrame I'} {V' : UFrame J'}
variable {S : Theme I} {T : Theme J} {x : Years K S} {y : Years K T}
variable [Serre.Available.{0}]

def Foot.Feeds {G : Type} [AddCommGroup G] {x : Rod K G} {y : J → Rod K G}
    (F : Foot x V y) (g : J' → J) (H : Foot x V' (y ∘ g)) : Prop :=
  ∀ a d l p q, F.Sail a d l p q → H.Sail a d l (fun j => p (g j)) (fun j => q (g j))

structure Coil.Feeds {R : Script} {w : Year K R}
    (F : Coil w V y) (g : J' → J) (H : Coil w V' (y.pull g)) : Prop where
  reel (u a d) : F.reel.rel u a d → H.reel.rel u a (fun j => d (g j))
  foot (m n h h') :
    (F.day.foot m n h).Feeds g (H.day.foot m (n.pull g) h')

namespace Shift

variable {b : U.Branch V} {b' : U'.Branch V'}

structure Feeds (F : Shift x b y) (f : I' → I) (g : J' → J)
    (H : Shift (x.pull f) b' (y.pull g)) : Prop where
  bridges : b.Bridges b' f g
  feeds : ∀ᶠ i in U'.f, (F.coil (f i)).Feeds g (H.coil i)

variable {f : I' → I} {g : J' → J}
variable {F : Shift x b y} {H : Shift (x.pull f) b' (y.pull g)}

theorem Feeds.links (h : F.Feeds f g H) (hf : Tendsto f U'.f U.f)
    {m n} (z : F.Links m n) : H.Links (m.pull f) (n.pull g) where
  tray := by
    filter_upwards [(h.bridges.tendsto hf).eventually z.tray] with j zj
    rwa [h.bridges.base] at zj
  reel := by
    filter_upwards [hf.eventually z.reel,h.feeds] with i zi hi u hu
    exact hi.reel _ _ _ (zi u hu)

end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
