module
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.Crest
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Sunburst
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KeystoneLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.TesterTheorem
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ConeCost

/-! # Rich Eaves -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Emission PIT Supply
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

namespace PIT

open Filter Topology

section

variable {I : Type} {M : Machine I}

variable {s : Station I} {l : Lamps M} (d : Bare.Dock s l)
include d

private theorem defCost (i : I) {X : (l i).C} (u v : Sb X) :
    (l i).ν (u.defect v) =
      (len (l i).C).sb u - (len (l i).C).sb (u ⊓ v) := by
  rw [Lamp.ν_defect, d.depth, d.factor]
  simp [Lamp.len_defect]

private theorem widen {m : I → Marker} {X : ∀ i, (l i).C} {u v w : ∀ i, Sb (X i)}
    (a : Ble s l m u v) (b : ∀ i, v i ≤ w i) :
    Ble s l m u w := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ (tendsto_zero_iff_norm_tendsto_zero.mp a)
  intro i
  simp only [norm_div, Real.norm_eq_abs,
    abs_of_nonneg (Lamp.ν_nonneg ..)]
  apply div_le_div_of_nonneg_right _ (abs_nonneg _)
  rw [defCost d,defCost d]
  apply sub_le_sub_left
  exact Length.sb_mono _ (inf_le_inf_left _ (b _))

private theorem wider (P : Plate l) {p} (r : Receipts M p) (i : I) :
    P.claim r i ≤ (⊤ : Plate l).claim r i := by
  apply Finset.sup_mono_fun
  intro j _
  apply Mor.push_mono
  apply Mor.push_mono
  apply (d.aboard.furnished i).toGood.bright.wr_mono
  apply Mor.push_mono
  exact le_top

omit d

private theorem soften {F : Face} {v : Viewer M} (a : Bare.Dock s v.lamp)
    {k p f} (pay : (bareOffice F v).Pays s s.Open k p f) :
    (bareOffice F v).Pays s s.Open false p f := by
  refine ⟨pay.nonneg, pay.raises, ?_⟩
  intro x y z A m hx open_ fits _ b r t rv tv
  have h := pay.pay z A m hx open_ fits b r t rv tv
  cases b
  · exact widen a h (wider a _ _)
  · exact h

theorem Keystone.mini {F : Face} {v : Viewer M} {e : Edict M Idle F}
    (k : Keystone e (bareOffice F v)) (dock : Bare.Dock e.st v.lamp) :
    Keystone (e.mini (bareOffice F v)) (bareOffice F v) where
  basic := ⟨k.basic.toBasic,k.basic.heading⟩
  guard := k.guard
  inj := k.inj
  rise z hz r b hr hb A hA x hx := by
    obtain ⟨l,o,rest⟩ := k.rise z hz r b hr hb A hA x hx
    exact ⟨l,⟨o.sound,o.width,o.usage,o.support,o.guard,o.motion⟩,rest⟩
  aboard := k.aboard
  floor := k.floor
  regular := k.regular
  ray := k.ray
  basis := by
    have b : Orders.LE _ _ := k.basis
    refine ⟨fun _ _ => b.motion _ _,?_,fun _ => b.apart _⟩
    intro t p f h
    cases t
    · exact ⟨false,b.fired _ _ _ h⟩
    · exact ⟨b.fired _ _ _ h,h⟩
  appro := by
    refine ⟨fun _ _ => k.appro.motion _ _,?_,fun _ => k.appro.apart _⟩
    intro t p f hp h
    cases t
    · obtain ⟨_,h⟩ := h
      exact soften dock (k.appro.fired _ _ _ hp h)
    · exact k.appro.fired _ _ _ hp h.1
end

namespace Forge

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
  {e : Edict M D ι} (o : Office M D)

theorem Wheel.Ok.mini {σ : Type} {p : σ → Forge M} {x : Wheel p}
    {θ} (h : x.Ok e θ) : x.Ok (e.mini o) θ where
  deploy a := ⟨(h.deploy a).toReady,(h.deploy a).axis,(h.deploy a).license⟩
  disj := h.disj

theorem Resourced.mini {n} (h : Resourced e n) : Resourced (e.mini o) n := by
  intro z hz
  obtain ⟨p,θ,m,l,s,b⟩ := h z hz
  exact ⟨p,θ,m,l,s,b.axis,b.honors⟩

end Forge

end PIT

namespace Emission.Years

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} {U : UFrame I}
  {x : Years K T} {p : x.Buttons} {s : ℕ → ℕ}
  {m : T.Records} {F : Face} {d : Deck U}

/-- Rich mini tester at any bare Age. -/
theorem Age.eavesJoin [Serre.Available.{0}] [Bare.Hand] [Forge.BurstLaw] [OpenWater]
    [KeystoneLaw] [Upper.Theorem] [GridLaw] [Forge.WheelLaw]
    (a : x.Age U p s d F m) :
    (x.eaves m U F).program.test.Rich (F.light s) := by
  have k := a.keystone.mini a.dock
  have g := Upper.Theorem.good (KeystoneLaw.kept k).flat
  exact ((a.resourced.mini _).gridRenew k.basic).rich k.basic g

theorem Age.eavesAxis [GridLaw] [Forge.WheelLaw] (a : x.Age U p s d F m) :
    Nonempty ((x.eaves m U F).program.test.Pencil (F.degrees s) (F.window F)) := by
  obtain ⟨z,oz⟩ := (a.factory (Finset.Subset.refl F)).wheel a.basic
  have b : (x.eaves m U F).Basic := ⟨a.basic.toBasic,a.basic.heading⟩
  have ok := Forge.WheelLaw.licit b (oz.mini _)
  have eq : F.window F =
      (x.eaves m U F).stencil 0 (fun a => (F.rays a).path) :=
    (stencil_spokes (x := x) (U := U) (m := m) (F := F) (L := F.daylot s)).symm
  exact ⟨(ok.ready' b eq).pencil⟩

end Emission.Years

end OAI.NumberTheory.Langlands.LatticeModifications
