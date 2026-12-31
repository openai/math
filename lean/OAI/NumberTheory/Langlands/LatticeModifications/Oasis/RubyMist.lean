module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Mist
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Acquire
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Radian.Cooked
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well.FlashAt.Wax
import OAI.NumberTheory.Langlands.LatticeModifications.OasisDawn

/-!
# Minting sticker-level unary stamps from ruby coupons
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Cuisine Tide PIT Anchor Filter _root_.Topology
open ArithmeticShtukas.UV
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}
  {D : Daylight S} {R : Rig s o l} {x : Slab o l a U} {g : Dial l a} {W : I → ℝ}


abbrev High {A} (σ : Bay A) (q : Qty) : Prop := σ.bound < q σ.hub

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma balanced_value {B : Bench} {p : Lamp B} (h : p.Balanced) (Z : p.C) :
    p.ν Z = len _ Z := by
  have dp : p.deep Z = ⊥ := by
    rw [Lamp.deep,h.dark]
    simp
  rw [Lamp.ν,h.factor,dp,one_mul]
  simpa using (len _).sb_add_quot (⊥ : Sb Z)


section
variable {axis : Face} {σ : Bay axis} {r : Radian (R.plate.film.years W)}
  {vol : Qty → ℝ}

omit [VelocityKit] in
lemma cooked_spice (c : r.Cooked U x.m σ vol) :
    Spice (x.m.station U axis) (r.portion U x.m) (High σ) where
  flavor w h := ⟨_, c.flavor ⟨w,h⟩⟩
  sends a b e u v := c.sends ⟨u.white,a⟩ ⟨v.white,b⟩ e u v

variable {j : ℕ} {d : Ruby (venues x.T) j}
  (gate : Gate D R g)
  (lic : x.Licensed D R.ask g) (run : Running U W)

include gate lic run

lemma rosy
    (side : Side g axis) (lane : Ruby.Lane g j σ)
    (v : d.Warm D g U) (win : Ruby.Wins R.tag x σ d r)
    (c : r.Cooked U x.m σ vol) :
    Fragrant R x g W axis (High σ) d.f d.q (r.portion U x.m) := by
  have fest := (gate.opens lic).festival run
  have primed : Primed U (R.button W) (fun _ => S.clock.totalDim) axis x.m := by
    rcases side with rfl | rfl | rfl
    exact fest.ready.xy
    exact fest.ready.l
    exact fest.ready.r
  apply Mist.fragrant gate.hw (gate.opens lic).meter fest side
  intro k focal h X
  have wide : σ.Wide k.fare := ⟨focal.white,h⟩
  obtain ⟨_,hz,first⟩ := v.first
  have flash := lic.stageLightAt hz j axis lane.sub lane.slots k focal
    ⟨σ.hub,lane.sound.mem,lt_of_le_of_lt lane.bound h⟩
  have wax := flash.wax gate.hw.lights first v.same
    (b := d.q) ⟨(by exact_mod_cast v.pos),(by exact_mod_cast v.lt)⟩
  refine ⟨_, c.garnished focal.toLit wide, ⟨?_, win.pre wide focal.toOrdMark _ wax⟩⟩
  refine ⟨_,(win.toOK.fee wide focal.toOrdMark).congr ?_⟩
  intro i
  rw [plateQuote]
  congr 1
  exact (balanced_value (primed.balance i) _).trans (Salad.len_defect _ _)

end

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
