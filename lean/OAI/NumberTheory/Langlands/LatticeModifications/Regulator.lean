module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Incidence

/-!
# Local scale assignment

In the regulator we use `Fuel.scale`, but on non-marker tokens assign
factors trivially. Thus factors can be made to agree *on all tokens*
of a smaller tray even if colors off its palette have changed.
This has no effect on marker units.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply

def Supply.Token.IsMark (t : Token) : Prop :=
  ∃ n k, t.kind = .mark n k

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

/-- Schedule ratio applied on the level of a palette. -/
def Schedule.pixel (s : Schedule c) (a : Col) : ℝ :=
  c.vol (s.reference a.1) *
    ∏ j : c.Panel, c.speed (s.color a) j ^ c.dim j

theorem Schedule.ratio_eq_pixel (s : Schedule c) (b : Badge) :
    s.ratio b = s.pixel b.col := rfl

namespace Fuel
open scoped Classical

variable (q : Fuel) (s : Schedule c)

def regulator (T : Tray) : Scale where
  factor t := if t.IsMark then (q.scale s T).factor t else 1
  pos t := by split; exact (q.scale s T).pos _; exact zero_lt_one

theorem regulator_unit (T : Tray) (m : Marker) :
    (q.regulator s T).unit m = (q.scale s T).unit m :=
  Finset.prod_congr rfl fun _ ht => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact ite_eq_left (show (m.token i).IsMark from ⟨_,_,rfl⟩)

theorem regulator_congr {s r : Schedule c} {T T' : Tray} (n : T'.Names) (sub : T ⊆ T')
    (h : ∀ p ∈ T, ∀ a ∈ p.shape, s.pixel a = r.pixel a)
    {t} (ht : t ∈ T.kit.tokens) :
    (q.regulator s T).factor t = (q.regulator r T').factor t := by
  by_cases m : t.IsMark
  · have hm : t.markBadge ∈ T.badges := by
      refine (n.mono sub).allBadges ht (Finset.mem_union_left _ ?_)
      obtain ⟨_,_,e⟩ := m
      simp [Token.base,e]
    obtain ⟨p,hp,hb⟩ := Finset.mem_biUnion.mp hm
    simp only [regulator, ite_eq_left m, factor_eq,Tray.micro_eq n sub hm,
      Schedule.ratio_eq_pixel, h p hp _ (Ticket.badge_spec hb).2.1]
  simp only [regulator,ite_eq_right m]

theorem regulator_sub (s : Schedule c) {T T' : Tray} (n : T'.Names) (sub : T ⊆ T')
    {t} (ht : t ∈ T.kit.tokens) :
    (q.regulator s T).factor t = (q.regulator s T').factor t :=
  q.regulator_congr n sub (fun _ _ _ _ => rfl) ht

end Fuel
end OAI.NumberTheory.Langlands.LatticeModifications
