module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Oyster
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Exposure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.SlotMult
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Authenticity at a pair

The passive wire spelling of the spire test. Nest a kernel on
the two slot wires into the joint sticker and ask it to be accrued.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
open ArithmeticIntersections Arith Supply Emission Stereo Cuisine Tide Atrise
open Pair.Illum ArithmeticShtukas Choreo
open scoped Ac

section
variable [Serre.Available.{0}]
variable {f : Starlight} {I : Type} {U : UFrame I} {m : f.records I}
  {t : Twin} {p : (f.years I).Buttons} {s : ℕ → ℕ}
  (h : Ready U p s t m) (x : Pearl f U m t.fx) (y : Pearl f U m t.fy)

abbrev skin := x.slate.full ⊗ₒ y.slate.full

omit [Serre.Available] in
theorem lace (h : Ready U p s t m) (x : Pearl f U m t.fx) (y : Pearl f U m t.fy) :
    Interlaced t.face x y := Pearl.joint h x y

abbrev gem := jewel h x y (lace h x y)

abbrev nest :=
  x.slate.fuse y.slate ≫ₐ
    mealMap U (f.lamp m) (bundle x y (knotGraft h.good) (lace h x y) h.xy)

theorem nest_iso : (nest h x y).IsIso := by
  obtain ⟨_, a, -⟩ := h.l.calories
  obtain ⟨_, b, -⟩ := h.r.calories
  have c : x.slate.Splits y.slate :=
    h.soloSlot.mult h.sep
      (h.staysL (x.wave.swarm a.pad.ge))
      (h.staysR (y.wave.swarm b.pad.ge))
  exact c.fuse.seq (bundle_iso x y (knotGraft h.good) (lace h x y) h.xy)

abbrev dent (b : Sb (skin x y)) :=
  (nest h x y).push ((f.see U).sub b)

theorem dent_injective : Function.Injective (dent h x y) :=
  (nest_iso h x y).monic.push_injective.comp
    (Stock.Step.functor_scales U _ (fun _ => f.scale)).faithful_one.sub_injective

theorem basin_dent (b : Sb (skin x y)) :
    Basin h x y (lace h x y) (dent h x y b) ↔ Pair.stepBank U _ b 0 := by
  have hs : (f.see U).Faithful :=
    (Stock.Step.functor_scales U _ (fun _ => f.scale)).faithful_one
  have en : (nest h x y).pull (dent h x y b) = (f.see U).sub b :=
    (nest_iso h x y).monic.pull_push _
  rw [nest, Mor.seq_pull] at en
  simp only [Basin, en, hs.sub_inj, forall_eq]

theorem dent_rated {Z : Type} [GeneralizedBooleanAlgebra Z]
    {r : Recipe U (f.lamp m) Z} {wide fee} (good : r.Good (m.station U t.face) wide fee)
    (high : wide (x.fare + y.fare)) (Ω : Z) (b) :
    dent h x y b = r.k (x.fare + y.fare) _ Ω ↔
      (f.see U).sub b = (x.slate.fuse y.slate).pull (r.k (x.fare + y.fare) _ Ω) := by
  refine Iff.trans (nest_iso h x y).epic.pull_injective.eq_iff.symm ?_
  rw [dent, (nest_iso h x y).monic.pull_push]
  rw [nest, Mor.seq_pull, bundle_buy x y (knotGraft h.good) (lace h x y) h.xy good high Ω]

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {P : Stay W} {a : S.QuakeShape} {t : Terrain P.l fun _ => a}
  {θ : Tune P.l a} {j : ℚ}
  {I : Type} {U : UFrame I} {d : Deck U}
  {m : (P.seat.script.theme I).Records}

variable (P t θ j U m) (h : P.Spun θ U m)
  (x : Pearl P.playing U m θ.pair.fx)
  (y : Pearl P.playing U m θ.pair.fy)

/-- A passive mask stencil is authentic iff it accrues through the joint sticker.
This doesn't ask yet that it be rectangularly approximable. -/
def Stencil (Ω : Worth.Mask S) (b : Sb (skin x y)) : Prop :=
  P.Accrues t θ j U m (gem h x y).toBuoy Ω (dent h x y b)

variable {P t θ j U m h x y}

theorem Stencil.receipt {Ω b}
    (k : P.Stencil t θ j U m h x y Ω b) (r : Pair.stepBank U _ b 0) :
    P.Receipt t θ j U m h Ω x y :=
  ⟨_, _, (basin_dent h x y b).mpr r, k⟩

variable {C : Worth.Patch S} {r : (P.role d m).sheets}

theorem Vouches.stencil_iff (v : P.Vouches t θ j U d m r C) (a : P.Bond t θ j U d m r C)
    (high : (θ.high j).Wide (x.fare + y.fare)) (Ω b) :
    P.Stencil t θ j U m h x y (C.crop Ω) b ↔
      (P.playing.see U).sub b = (x.slate.fuse y.slate).pull (r.k (x.fare + y.fare) _ Ω) := by
  exact (v (gem h x y) high Ω _).trans (dent_rated h x y a.good high Ω b)

theorem Stencil.echo (v : P.Vouches t θ j U d m r C) (a : P.Bond t θ j U d m r C)
    (high : (θ.high j).Wide (x.fare + y.fare)) {Ω b}
    (k : P.Stencil t θ j U m h x y (C.crop Ω) b) :
    x.slate.crop y.slate (r.k (x.fare + y.fare) _ Ω) = b := by
  have u := (v.stencil_iff a high Ω b).mp k
  have s : (P.playing.see U).Faithful :=
    (Stock.Step.functor_scales U _ (fun _ => P.playing.scale)).faithful_one
  have w : ∃ b', (P.playing.see U).sub b' =
      (x.slate.fuse y.slate).pull (r.k (x.fare + y.fare) _ Ω) := ⟨b, u⟩
  exact s.sub_injective ((Classical.epsilon_spec w).trans u.symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay
