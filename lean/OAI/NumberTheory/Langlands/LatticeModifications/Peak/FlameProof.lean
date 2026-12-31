module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Heat
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Sales
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Ash
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Wicks

/-!
# Slow refinements pay by localized pressure on clear/bright apertures

P4 `peak:tester`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open PIT Supply Pillar Wall Lab Filter Topology PIT.Forge Cube

namespace Arena
variable {r : Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
variable {v : Arena S B} {L : Lamps B} {P : v.Envelope L}
variable {n : ℕ} {a : Arena.Appointment P}

variable {d : Dawn v} {s : Stock v} {W : v.Years → Tokens}

/-- `Simmer` estimate with fixed refinements to slow `Burns`. Even after-diagonal
apertures, contexts and picker. -/
private lemma burnOuter {q : ℚ}
    (p : v.m.Good) (b : v.bright (d.rate q).width (v.horizon (d.rate q).yaw))
    (h : ∀ᶠ k in atTop, P.Simmer d s n W k q) :
    ∀ᶠ k in v.turret.slow, P.Burns d s n W (k ∘ Prod.fst) q False := by
  have pay : ∀ᶠ k in v.turret.slow, ∀ l c x (a : v.Yaw), v.F.White x → v.clear x (v.horizon a) →
      (P.pay d s n W q l c x a.2).Cheap v.wheel.U k a.1.drift :=
    eventually_countable_forall.mpr fun l => eventually_countable_forall.mpr fun c =>
      v.cheap p false (P.pay d s n W q l c) (h.mono fun _ hk => hk.pay l c)
  have cube : ∀ᶠ k in v.turret.slow, ∀ l x (a : v.Yaw), v.F.White x → v.bright x (v.horizon a) →
      (P.cube d s n W q l x a.2).Cheap v.wheel.U k a.1.drift :=
    eventually_countable_forall.mpr fun l =>
      v.cheap p true (P.cube d s n W q l) (h.mono fun _ hk => hk.cube p b l)
  filter_upwards [pay,cube] with k pay cube u Y E f e r
  refine ⟨⟨d.plain r,?_,?_,?_⟩,False.elim⟩
  · intro x a g
    apply (v.horizon_clear ..).mp
    rw [map_add]
    exact ((v.horizon_clear ..).mpr g).add (b.clear p)
  · intro x a g l c A m w j
    let z : v.Ash n := ⟨u,Y,E,f,A,m⟩
    exact pay l c x a w.white ((v.horizon_clear ..).mpr g)
      z (z.write (c:=some l) w j e.disj r)
  · intro x a g A m w j l
    let z : v.Ash n := ⟨u,Y,E,f,A,m⟩
    have i : v.head.live x a := by simpa [level] using g ⊥
    exact cube l x a w.white ((v.horizon_bright ..).mpr i)
      z (z.write (c:=none) w j e.disj r)

/-- To vary the refinement even within a layer: whenever this is slow enough we recover a
per-layer refinement (`outerCap`). -/
private lemma burn (p : v.m.Good) (valid : v.head.Valid v.F) (h : P.Heated d s n) :
    P.Flame d s n := by
  intro W w
  obtain ⟨co,si⟩ := h W w
  refine ⟨co,?_⟩
  have a : ∀ᶠ k in v.turret.slow, ∀ q, 0 < q → P.Burns d s n W (k ∘ Prod.fst) q False := by
    refine eventually_countable_forall.mpr fun q => eventually_imp_distrib_left.mpr fun qp =>
      burnOuter p ((v.horizon_bright ..).mpr ((d.scale q qp).live valid)) ?_
    exact (Aligned.eventually_aligned q).mono fun k g => si k q qp (g.floor qp.le)
  obtain ⟨m,l,h⟩ := v.turret.outerCap v.wheel.U a
  refine ⟨m,l,?_⟩
  intro k kl km q qp u Y E f e r
  obtain ⟨K,g,equ⟩ := h k kl km
  apply g q qp u f e
  change ∀ᶠ y in v.st.U.f, FlameMotor (d.forge s n) W q f y (u y.1) ((K ∘ Prod.fst) y)
  exact (equ.and r).mono fun y ⟨j,b⟩ => j ▸ (show FlameMotor (d.forge s n) W q f y (u y.1) (k y) from b)

end Arena

theorem flame [HeatLaw] : FlameLaw where
  flame d s g e veh :=
    Arena.burn g.mount veh.bond.basic.heading (HeatLaw.heat d s g e veh)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
