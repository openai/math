module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra.Nickel
import OAI.NumberTheory.Langlands.PairSamples
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.WitnessSlot
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra.Penny
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Level

/-! # Wh reading at a naked observation -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra

open Pair Illum Oriel
open DG Lab Emission Supply PIT XP
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
  {F : Face} {m : f.records I} {c : Seal.Mode}
  {t : Narrow (f.years I)} {a : ℚ}

local notation "X₀" => f.bare U F m c

variable (b₀ : StarFinder f U F m c)
  {left : (f.bare U F m c).Scope}

variable [WhAPI] [CastLaw] [Service] [OpenWater] [HarborCore] [MonocleAPI]

lemma shine {p s} (hb : t.Backed U F a m p s)
    {Z : (X₀).C.ac} {g : Mor Z (X₀).seed} {z y}
    (hw : Wh t U F a m c z (X₀).root y g)
    (i : left.Eye) (live : Live F a i.w y) :
    Above (b₀.focus.Γ i.p) 0 ((X₀).C.unpack Z) ∧
    Pair.Below (b₀.focus.Γ i.p) 0 ((X₀).C.unpack Z) ∧
    ((b₀.focus.Γ i.p).map g).Monic ∧
      ((b₀.focus.Γ i.p).map g ≫ₐ b₀.focus.col i).range =
        money (ok b₀.bound i) (brow t m y) := by
  let G := b₀.focus.gauge
  let Y := G.Y
  have slot : WitnessSlot (X₀).root i.p := witnessSlot hb i.live
  have tail : Y.Tails := b₀.focus.ready.tails
  have yes : G.ink.Good 1 := tail.toGood.withView (AF.scales_id _)
  rw [← root_width i] at live
  obtain ⟨l,h,r⟩ := WhAPI.records hb hw yes b₀.ready.chart i.rank live
  obtain ⟨δ,e⟩ := r _ slot.forms
  let S := money (ok b₀.bound i) (brow t m y)
  let a := tail.zeroth
  refine ⟨(a.ge_pre (b₀.focus.exact i.p)).mpr ?_,
    (a.low_pre (b₀.focus.exact i.p)).mpr ?_, ?_⟩
  · exact fun _ hr => Y.metal.price.high_iso
      ((tail.metal.integral.pure_iHeart (Y.lift S.obj)).1 hr) δ.symm
  · exact Y.metal.price.low_iso (tail.metal.integral.pure_iHeart (Y.lift S.obj)).2 δ.symm
  exact penny tail.settle (f := (G.atEye i.p).map g)
    (b₀.ready.step _ _ l).hom (b₀.focus.l.row _ _ l) S (acIso δ) e

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra
