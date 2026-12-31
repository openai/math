module

public import OAI.NumberTheory.Langlands.PassCurtain
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hedge.CarryCart
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-! # Carrying calibrated coefficients in the show -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show

open _root_.CategoryTheory DG Lab Supply

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {I : Type} {S : Theme I} {U : UFrame I} (x : S.Show U)
    (k : Bench.Cart x.scenery.bench N)
    (c : Seal.Mode)

structure Fair (F : Face) (m : S.Records) (e : Performance (x.venue c F m).C N) : Prop where
  curtain : (x.hedge m F).Open
  carnival : (x.scene F m).Carnival c (curtain.cart F.plainHead.eff k) e
  ae : (x.hedge m F).AE ((x.scene F m).gen c)
  staffed : (x.venue c F m).Staffed

def Hosts (F : Face) (m : S.Records) := ∃ e, x.Fair k c F m e

/-- The resulting preservation requirement is independent of
choice of compatible actions. -/
def Garnished (F : Face) (m : S.Records) (G : Face) (n : S.Records)
    (f : (x.venue c F m).C ⟶ (x.venue c G n).C) :=
  ∀ ⦃e t⦄, x.Fair k c F m e → x.Fair k c G n t →
    (x.venue c F m).DrawCurtain (x.venue c G n) e t f

variable {x k c} [BookLaw] [SealLaw] [CurtainLaw N]
    {F G H : Face} {m n p : S.Records}

omit [BookLaw] in
lemma garnish_id : x.Garnished k c F m F m (𝟙 _) := by
  intro e t u v
  have w := x.admits_here c F m
  unfold Admits at w
  rw [Face.route_self] at w
  exact u.carnival.entry u.staffed v.staffed
    (u.carnival.acoustic.ready.seated _) v.carnival.toFestive
    v.carnival.rides w (.refl _ _)

omit [BookLaw] [SealLaw] in
lemma Garnished.trans {f g} (h : x.Garnished k c F m G n f)
    (j : x.Garnished k c G n H p g) (a : x.Hosts k c G n) :
    x.Garnished k c F m H p (f ≫ g) := by
  obtain ⟨_,t⟩ := a
  exact fun _ _ u v => (h u t).trans (j t v)

namespace Admission
variable (k) {r : ℝ} (h : x.Admission c F m G n r)
include h

lemma garnish : x.Garnished k c F m G n (x.next c F m G n) := by
  intro e t u v
  refine u.carnival.entry u.staffed v.staffed (h.target.ready.seated _) v.carnival.toFestive
    ?_ h.admits h.points
  rw [x.cast_eq c h.includes]
  exact h.includes.ride u.curtain k v.curtain (.id _) v.ae v.carnival.rides

lemma garnish_inv [IsIso (x.next c F m G n)] :
    x.Garnished k c G n F m (inv (x.next c F m G n)) := by
  intro t e v u
  refine u.carnival.entry_inv u.staffed v.staffed (h.target.ready.seated _) v.carnival.toFestive
    ?_ h.admits h.points
  rw [x.cast_eq c h.includes]
  exact h.includes.ride u.curtain k v.curtain (.id _) v.ae v.carnival.rides

end Admission
end OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show
