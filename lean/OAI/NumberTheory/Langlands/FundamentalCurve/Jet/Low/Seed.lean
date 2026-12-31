module

import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low.Desk
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.GradeJet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation

/-!
# Thin localization for a seed jet
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {i : Box L} {f a b : Profile G} {v : ℝ} {C : R.Bundle}

local notation:max "S" => l.slots.slot v f
local notation:max "T" => C.tensor (l.slots.slot v f)
local notation:max "F" => flag l i f v
local notation:max "D" => AF.sub (tLeft C.gen)
local notation:max "gr" => grade l i f v C
local notation:max "cy" => cyl l i f v C
local notation:max "dom" => Steps l f

variable {m : Sample P G}
variable (d : Desk l i f) (g : GenericLaws l m) (pj : l.PortJets m)
variable {Y : C.Cut} (hy : m.Core C Y)

local notation:max "pi0" => Bundle.map (t.S i v) (l.slots.slot v f) (l.boxMap i v f)
local notation:max "P0" => Port.slot i
local notation:max "D0" x:arg => Port.D (Port.slot i) l v x C
local notation:max "π" => C.gen ◁ₐ Bundle.map (t.S i v) (l.slots.slot v f) (l.boxMap i v f)


include d g pj hy

theorem seed_edge (z : TimeGroup G) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in Profile.edge dom z,
      dist (grade l i f v C (l.seedJet m v f C Y) j.1 j.2)
        (cyl l i f v C (m.act C z Y) j.1 j.2) ≤ t.mult * (j.2 - j.1).mass * ε := by
  obtain ⟨U,hU,c,hc,thin⟩ := g.thin hy _ he
  filter_upwards [Profile.edge_thin dom z hU hc, Profile.edge_valid dom z]
  rintro ⟨a,b⟩ h ⟨ha,hb,ab⟩
  have k : (P0).Fits v b := hb.2.trans d.box
  have u := thin ab k h
  rw [← (g.layers ab k).grade hy hb.2 d.box] at u
  have r := (Mor.dist_push_le π _ _).trans u
  have p : D0 a = (π).pull (D (F a)) := by
    have e : l.slotK i v a = (pi0).pull (F a) := by
      rw [flag, Mor.pull_push, d.ker]
      exact (sup_eq_left.mpr (g.packet.anti (P₀ := P0) (w := v) trivial ha.2)).symm
    exact (congrArg (D) e).trans ((tLeft_exact _).sub_pull _ _)
  have q : (π).push (D0 b) = D (F b) := ((tLeft_exact _).rightExact.sub_push _ _).symm
  have epi : (pi0).Epic := Bundle.epic_map _ _ (d.slots.valid.boxMap_epic _ (d.fits v) d.box)

  have col : (π).push ((tRight ((P0).S t v).gen).sub (m.act C z Y)) =
      (tRight (S).gen).sub (m.act C z Y) := by
    rw [← Sb.tensor_top, Sb.push_tensor, Mor.aid_push, Mor.push_top, epi.range, Sb.tensor_top]
  rw [grCut, grCut, p, Mor.push_sup, Mor.push_inf_pull, Mor.push_sup, q,
    Mor.push_inf_pull, col] at r
  rw [pj P0 (d.fits v) d.box C hy]
  exact r

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Low
