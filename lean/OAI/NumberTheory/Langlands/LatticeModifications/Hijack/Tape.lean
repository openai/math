module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Plot
public import OAI.NumberTheory.Langlands.LatticeModifications.Hijack.Sound
public import OAI.NumberTheory.Langlands.LatticeModifications.Choir.DryDock
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Soundings from a dry quote tape
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hijack
open Rates EN Real Traj Compression
set_option autoImplicit false

universe u
variable {K : LabelKit} {G : Geo K} {R : RateAtlas K} {p : Nat.Primes} {Q : Choir R G p}
  {ι : Type} [Fintype ι] [DecidableEq ι] {A : Lab finiteKit} {z : Msg ι Unit A} {m : Micro}
  {u h α ρ C M σ : ℝ} {y : Traj p ι} {J : Pin}

structure Steno (m : Micro) (u h α ρ : ℝ) : Prop where
  pos : 0 < u
  duration : h ∈ Set.Icc u (2*u)
  narrow : α ∈ Set.Ioc 0 1
  ratio : ρ ∈ Set.Icc 0 1
  big : BrashM m

open scoped Matrix.Norms.Operator

abbrev Fine (m : Micro) (x : Traj p ι) := x.Sane ∧ x.Bounded m.coarse

def Views (m : Micro) (σ : ℝ) (x y : Traj p ι) :=
  ∃ g, x.Fully y g ∧ ‖g.val - 1‖ ≤ σ / (m.bandwidth * m.M^500)

lemma Views.heard {x : Traj p ι} (hv : Views m σ x y) {E : Env p ι} {q : Quote E} {k}
    (hq : q.Heard m u 0 y k) : q.Heard m u σ x k := by
  obtain ⟨b,hb,b'⟩ := hv
  obtain ⟨t,a,ha,a',ta⟩ := hq
  rw [zero_div, norm_le_zero_iff, sub_eq_zero] at a'
  have : a = 1 := Units.ext a'
  subst a
  exact ⟨t,b,one_mul b ▸ ((hb _).trans ha),b',ta⟩

namespace Steno

variable (b : Steno m u h α ρ)
include b

private lemma hpos : 0 < h := b.pos.trans_le b.duration.1

private lemma fit {s} (hs : s ∈ Set.Icc 0 2) : FrameFit m u (s*h) (ρ*(s*h)) := by
  have hn := mul_nonneg hs.1 b.hpos.le
  exact ⟨⟨hn, by growth unfold [Rates.span] [b.pos,b.duration.1,b.duration.2,b.big,hs.1,hs.2]⟩,
    mul_nonneg b.ratio.1 hn,mul_le_of_le_one_left hn b.ratio.2⟩

private lemma soot {s} (hs : s ∈ Set.Icc 0 2) :
    m.soot * (s*h)^2 ≤ 1/m.M * h^2 := by
  have : 10 * m.lg ≤ m.lg^2 := by growth [b.big]
  growth unfold [Micro.soot] [b.hpos,b.big,hs.1,hs.2,this]

variable {P : Plot y J C m u} (o : Offer P) (d : Q.Dock m σ z P.E)

local notation "D" => z.disp (G.pull (R 1)) 1
private def point (h ρ s : ℝ) := d.send (o.ask (s*h) (ρ*(s*h)))

private lemma norm {s} (hs : s ∈ Set.Icc 0 2) :
    |dist 0 (point o d h ρ s)^2 -
      (D-(1-ρ^2)*o.diff) * (s*h)^2| ≤ 1/m.M*h^2 := by
  have f := b.fit hs
  have e := d.norm (o.self f).lit
  rw [o.time,o.norm f] at e
  apply le_trans _ (b.soot hs)
  unfold point
  convert e using 1
  congr 2
  ring_nf

omit b in
private lemma endpt : (2 : ℝ) ∈ Set.Icc (0:ℝ) 2 := ⟨by norm_num,le_rfl⟩

private lemma metric {s} (hs : s ∈ Set.Icc 0 2) :
    dist (point o d h ρ s) (point o d h ρ 2)^2 ≤
      (D-(1-ρ^2)*o.diff) * ((s-2)*h)^2 + 1/m.M*h^2 := by
  have f := b.fit hs
  have f' := b.fit endpt
  have e := (le_abs_self _).trans (d.pair (o.pair f f'))
  rw [o.time,o.time,max_eq_right (mul_le_mul_of_nonneg_right hs.2 b.hpos.le)] at e
  unfold point
  linear_combination e + o.metric f f' + b.soot endpt

private lemma bill {x : Traj p ι} (hx : Fine m x) {s k} (hs : s ∈ Set.Icc 0 2)
    (hh : (o.ask (s*h) (ρ*(s*h))).Heard m u σ x k) :
    |(Q.sing m z x).cash (point o d h ρ s) - (k+D*(s*h))| ≤ 1/m.M*h := by
  have e := d.bill hx.1 hx.2 b.pos hh (by rw [o.time]; growth [b.pos,b.duration.1,b.duration.2,b.big,hs.1,hs.2])
  rw [o.time] at e
  exact e.trans (by growth [b.pos,b.duration.1,b.duration.2,b.big])

/-- Tape offer. The same detector signal can be sampled through any
of the small-jitter readings. -/
theorem tape [OfferAPI p] (P : Plot y J C m u)
    (wide : J.hi * α ≤ (1+α) * J.width)
    (hq : Q.Port m σ z) (w : PosReal) (hw : workerClock m * w = M) :
    ∃ L : Sound G (R w A),
      (∀ {y'}, Fine m y' → Views m σ y' y →
        L.Right m ((Q.sing m z y').take w) (M*D) h ρ α M C (M/m.M)) ∧
      (∀ {x x'}, Fine m x' → Views m σ x' x → ∀ {δ},
        (∀ s ∈ Set.Icc (1-α) (1+α), P.Hit (s*h) (ρ*(s*h)) δ x) →
        L.Asks m (M*D) h ρ α (M/m.M)
          ((Q.sing m z x').take w) (M * (J.width * δ))) := by
  obtain ⟨o⟩ := OfferAPI.offer P
  obtain ⟨d⟩ := hq.dock P.E
  let L : Sound G (R w A) := {
    diff := M * o.diff
    gain := M * o.area
    trip := fun s => repeated (point o d h ρ s w)
  }
  have hM : 0 ≤ M := by rw [← hw]; exact mul_nonneg (workerClock_pos m).le w.property.le
  have cash {x : Traj p ι} (hx : Fine m x) {s k} (hs : s ∈ Set.Icc 0 2)
      (hh : (o.ask (s*h) (ρ*(s*h))).Heard m u σ x k) :
      |workerClock m * ((Q.sing m z x).take w).cash (L.trip s) -
        M * (k+D*(s*h))| ≤ M/m.M*h := by
    dsimp only [L]
    rw [RayBeam.cash_take,← mul_assoc,hw,← mul_sub,abs_mul,abs_of_nonneg hM]
    exact (mul_le_mul_of_nonneg_left (b.bill o d hx hs hh) hM).trans_eq (by ring)
  refine ⟨L,?_,?_⟩
  · intro y' hy hv
    refine ⟨mul_nonneg hM o.diff_mem.1, ?_, ?_, ?_, ?_, ?_⟩
    · rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left o.diff_mem.2 hM
    · have hpos : 0 ≤ 1+α := add_nonneg zero_le_one b.narrow.1.le
      have : α ≤ (1+α)*o.area := by
        rw [← mul_le_mul_iff_right₀ P.op.hi_pos]
        linear_combination wide + (1+α) * o.area_le
      dsimp only [L]
      linear_combination M * this
    · intro s hs
      dsimp only [L]
      rw [show (0 : State G (R w A)) =
        repeated ((0 : R.Family G A) w) from rfl,
        dist_repeated,RateAtlas.Family.dist_sq_apply,
        ← mul_assoc,hw,
        show M*D - (1-ρ^2)*(M*o.diff) = M*(D - (1-ρ^2)*o.diff) by ring,
        mul_assoc M _ ((s*h)^2),← mul_sub,abs_mul,abs_of_nonneg hM]
      exact (mul_le_mul_of_nonneg_left (b.norm o d hs) hM).trans_eq (by ring)
    · intro s hs
      dsimp only [L]
      rw [dist_repeated,RateAtlas.Family.dist_sq_apply,← mul_assoc,hw]
      linear_combination M * b.metric o d hs
    · have e := (abs_le.mp (cash hy endpt (hv.heard (o.self (b.fit endpt))))).1
      change (_ - (1-ρ)*(M*o.diff)) * (2*h) - _ ≤ _
      linear_combination e
  · intro x x' hx hv δ hh s hs
    have hs' : s ∈ Set.Icc 0 2 :=
      ⟨by linarith [b.narrow.2,hs.1], by linarith [b.narrow.2,hs.2]⟩
    convert cash hx hs' (hv.heard (o.hit (b.fit hs') (hh s hs))) using 1
    congr 2
    dsimp only [L,Sound.rebate]
    ring

end Steno
end OAI.NumberTheory.Langlands.LatticeModifications.Hijack
