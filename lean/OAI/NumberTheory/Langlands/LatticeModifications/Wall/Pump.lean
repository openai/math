module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Syntax
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallArm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Arriving
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume

/-!
# From Axle to vertical fees

Given an Axle with a weather, on sufficiently high rigs of an armed
ordnance issue a vertical with the right price on all active scenes that
admit a compatible tariff. Its negative is weak at all points over the
canopy. Also record the axial formula needed in intersection calculations,
and the zero-price case for labels failing the window condition.

Aperture test: to compare a fee supported over the canopy (even a real
combination) with the principal width for weakness, compare with one full
well in one active scene. Aperture rates are uniform in all parameters
besides the wall shape and the coast, in particular the label space.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}

namespace Ordnance

/-- Standard broad well. Speed one, all labels. -/
def reservoirBasin (A : Ordnance S) (y : S.Coast) : Basin A.D S :=
  ⟨y, .const 1, A.depth / 4, Set.univ⟩

namespace Rig
variable (X : A.Rig)

def arborSp (b : Badge S R.home) : Set X.farm.special.space.Pt :=
  ptMap X.farm.special.base ⁻¹' b.shade X.O.level

def arbor (b : Badge S R.home) : Set X.farm.space.Pt :=
  ptMap X.M.map ⁻¹' (ptMap X.O.base ⁻¹' b.shade X.O.level)

structure Drip (b : Badge S R.home) (d : VDivR X.farm.param) : Prop where
  weak (p : X.farm.special.space.Pt) :
    p ∈ X.arborSp b → - X.farm.cl d ∈ X.farm.special.gd.weakAt p
  vanish (v : X.farm.param.Touch) :
    v.center ∉ X.arbor b → v.eval d = 0

structure Pumped (a : Axle A.D S) (d : VDivR X.farm.param) : Prop
    extends X.Drip a.b d where
  eff : VDivR.Eff d
  support : X.farm.supp d ⊆ X.arborSp a.b
  dry (V : ValEnv R.k) (x : X.M.space V.R) (hx) (i) :
    ptMap X.M.map (V.center x) = a.port X.screen i →
      i ∉ a.sat → VDivR.eval V x hx d = 0
  wet (V : ValEnv R.k) (x : X.M.space V.R) (hx) (i) (z : R.meadow S.Rung V.R) :
    ptMap X.M.map (V.center x) = a.port X.screen i →
    i ∈ a.window → V.center z = Axle.spot (Axle.zero S) →
    X.O.base.app (X.M.map.app x) = (S.forget le_top).app (a.draw.app z) →
      VDivR.eval V x hx d = a.poly V ⟨(X.farm.t.app x, z),hx⟩
  read {F} {C : Scene S F} {t s f g} :
    A.Active C t → a.Weather t s f → a.Compatible s f g →
      ∀ (x : C.Strings) i, X.M.read X.r t x i d = g x i

structure Spigot (b : Badge S R.home) (rate : ℝ) : Prop where
  reflect {F} {C : Scene S F} {t} (act : A.Active C t)
    (v : X.farm.param.Touch) :
    v.center ∈ X.arbor b →
      (fun d => A.depth * v.eval d) ∈
        closure { f | ∃ (x : C.Strings), ∃ i, f = ⇑(X.M.read X.r t x i) }
  zone {F} {C : Scene S F} {t} (act : A.Active C t)
    (d : VDivR X.farm.param) :
    X.Drip b d →
    (∀ (x : C.Strings) i, X.M.read X.r t x i d ≤
      rate * (A.reservoirBasin b.coast).stoneHeight x i) →
      X.farm.hrz S.principal - X.farm.cl d ∈ X.farm.special.gd.weak

end Rig
end Ordnance

class PumpAPI (S : Shape R) : Prop where
  spigot (y : S.Coast) : ∃ r : ℝ, 0 < r ∧
    ∀ {A : Ordnance S}, A.Armed → ∀ {b : Badge S R.home}, b.coast = y →
      ∀ᶠ X : A.Rig in atTop, X.Spigot b r
  pumped {A : Ordnance S} (ha : A.Armed)
    {a : Axle A.D S} (hg : a.Good) (hv : a.Viable) :
      ∀ᶠ X : A.Rig in atTop, ∃ d, X.Pumped a d

namespace Ordnance.Rig
variable {X : A.Rig} {b : Badge S R.home} {d e : VDivR X.farm.param}

namespace Drip

lemma zero (X : A.Rig) (b) : X.Drip b 0 where
  weak p _ := by rw [map_zero,neg_zero]; exact zero_mem _
  vanish _ _ := map_zero _

lemma add (hd : X.Drip b d) (he : X.Drip b e) : X.Drip b (d + e) where
  weak _ hp := by rw [map_add,neg_add]; exact add_mem (hd.weak _ hp) (he.weak _ hp)
  vanish v hv := by rw [map_add, hd.vanish v hv, he.vanish v hv, add_zero]

lemma smul (hd : X.Drip b d) {c : ℝ} (hc : 0 ≤ c) : X.Drip b (c • d) where
  weak p hp := by
    rw [map_smul,← smul_neg]
    exact (X.farm.special.gd.weakAt p).smul_mem hc (hd.weak p hp)
  vanish v hv := by rw [map_smul,hd.vanish v hv,smul_zero]

lemma sum {ι : Type*} {d : ι → VDivR X.farm.param} {s : Finset ι}
    (h : ∀ i ∈ s, X.Drip b (d i)) : X.Drip b (∑ i ∈ s, d i) :=
  Finset.sum_induction _ _ (fun _ _ => add) (zero _ _) h

end Drip

lemma Spigot.zone_scaled {r} (h : X.Spigot b r) {F} {C : Scene S F} {t}
    (act : A.Active C t) (hd : X.Drip b d) {c : ℝ} (hc : 0 < c)
    (bd : ∀ (x : C.Strings) i, X.M.read X.r t x i d ≤
      c * r * (A.reservoirBasin b.coast).stoneHeight x i) :
    c • X.farm.hrz S.principal - X.farm.cl d ∈ X.farm.special.gd.weak := by
  have g := h.zone act _ (hd.smul (inv_pos.mpr hc).le) (fun x i => by
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hc, ← mul_assoc]
    exact bd x i)
  have k := X.farm.special.gd.weak.smul_mem hc.le g
  rwa [smul_sub,map_smul,smul_inv_smul₀ hc.ne'] at k

end Ordnance.Rig

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
