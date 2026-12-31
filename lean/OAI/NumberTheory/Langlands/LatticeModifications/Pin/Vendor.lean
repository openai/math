module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Trades
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Tickets from trades

Moves heard prices to the CAT model via the desk. A small arch
jitter composes without extra error cost.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Real Rates FieldSetup Traj
open scoped Matrix.Norms.Operator

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake}
    {s : Bool} {t : S.clock.Color} {m : Micro} {u : ℝ}

private lemma jitter [HaveKinematics] (d : S.Dial) (b j)
    {x y : q.Site s} (he : x.string = y.string)
    (hc : Close S m x.label y.label) {σ} (hs : m.ordinaryBlur ≤ σ) :
    ∃ a, (y.path d b j).Fully (x.path d b j) a ∧
      ‖a.val - 1‖ ≤ σ / (m.bandwidth * m.M ^ 500) := by
  have le := m.ordinaryBlur_pos.trans_le hs
  rcases hc with h|⟨g,h,k⟩
  · have e : x = y := by cases x; cases y; cases he; cases h; rfl
    subst y
    exact ⟨1,.refl _,by simp; positivity⟩
  · have e : x.offset g = y := by
      cases x; cases y
      unfold Scope.Quake.Site.offset
      exact congrArg₂ _ he h.symm
    subst y
    refine ⟨S.move b g,?_,(k _).trans (by gcongr)⟩
    simpa using (l.kinematics.offset x g d b j).symm

namespace Show

variable {A : Show q s t m u} {J : Pin} {i : S.clock.Osc} {j σ : ℝ}

private structure Promise (A : Show q s t m u) (J : Pin) (i : S.clock.Osc)
    (d : S.Dial) (b : S.clock.Summand) (j σ : ℝ) where
  E : Env p (S.Idx b)
  base : ℝ
  le : base ≤ m.lg ^ 100
  ask : Knob → Quote E
  time {x} (hx : J.Fits x) : (ask x).t = x.h
  pair {x x'} (hx : J.Fits x) (hx' : J.Fits x') :
    (ask x).Pair (ask x') m.coarse
  sq {x x'} (hx : J.Fits x) (hx' : J.Fits x') :
    (ask x).sq (ask x') = J.sq base x x'
  heard {x} (hx : J.Fits x) {y z exact} (hy : A.Test y z exact) :
    ∃ c, (ask x).Heard m u σ ((y.site s).path d b j) c ∧
      Price exact 0 (J.bill base (z i) x) c

private lemma promise [HaveKinematics]
    (o : Offer A.X s t m u A.z (u * A.g) i j J)
    (hs : m.ordinaryBlur ≤ σ) :
    Nonempty (Promise A J i (S.dial t none) (S.clock.reads i.1) j σ) := by
  refine ⟨⟨o.E,o.base,o.le,o.ask,o.time,o.pair,o.sq,?_⟩⟩
  intro x hx y z exact hy
  let y' : q.Pair := { y with label := A.X.center.label }
  obtain ⟨c,⟨T,a,hsee,ha,hc,hfee⟩,l,h⟩ :=
    o.heard hx hy.mem hy.pitch (y := y') hy.shell rfl
  rw [zero_div, norm_le_zero_iff, sub_eq_zero] at ha
  have ea : a = 1 := Units.ext ha
  subst a
  obtain ⟨b,hb,k⟩ := jitter (S.dial t none) (S.clock.reads i.1) j
    (x := y'.site s) (y := y.site s) rfl hy.close hs
  exact ⟨c,⟨T,b,one_mul b ▸ ((hb _).trans hsee),k,hc,hfee⟩,
    by simpa using l, fun he => by rw [add_zero]; exact (h (hy.target he)).ge⟩

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {D : Vox R p C} {x : Chip}

variable {k : m.Leaf}

private lemma row_speed (hm : m.Giant) (r : S.chassis.Row m k)
    {y : q.Pair} (hs : D.ClearSong x (song s t k y))
    (ha : m.M⁻¹ ≤ x.leafAmp m k)
    (hw : m.M⁻¹ ≤ S.chassis.wt x m k r) :
    dist ((voice D s t k y).row r).dir 0 ≤ m.M ^ 10 := by
  let v := voice D s t k y
  have h := hs.1
  change v.Taut x at h
  rw [Vibe.Taut,Vibe.leaf_variance,Vibe.rowPart_variance] at h
  have hv : (v.rowBeam x r).variance ≤ (m.nu / m.M)^2 := by
    rw [← h]
    apply le_add_of_nonneg_of_le (RayBeam.variance_nonneg _)
    exact Finset.single_le_sum (f := fun i => (v.rowBeam x i).variance)
      (fun _ _ => RayBeam.variance_nonneg _) (Finset.mem_univ r)
  rw [Vibe.rowBeam_variance, ← RayBeam.speed] at hv
  rw [Chassis.wt_eq] at hw
  change dist (v.row r).dir 0 ≤ _
  growth unfold [Micro.nu] [hm,ha,hw,hv]

omit [GenericKit] in
private lemma soot_small (hm : m.Giant) :
    m.soot * m.lg^2 ≤ (1 / m.M^100)^2 := by
  have h : 300 * m.lg ≤ m.lg ^ 2 := by growth [hm]
  growth unfold [Micro.soot] [hm,m.exp_lg,h]

/-- Ticket for a suitable worker or oscillator row. -/
lemma ticket [HaveKinematics] (A : Show q s t m u)
    (tr : D.choir.Trades D.tuner S.chassis m) (x : Chip)
    (r : S.chassis.Row m k) (i : S.clock.Osc) (ho : A.Owned i)
    (hr : S.chassis.summand m k r = S.clock.reads i.1)
    (hv : S.chassis.variant m k r = none)
    (hs : S.chassis.shift m k r = j) (hj : j ∈ Set.Icc (0:ℝ) (Fintype.card S.clock.Osc))
    (hk : S.chassis.kick m k r = 0)
    (hb : S.chassis.blur m k r = fun _ => σ)
    (hsig : m.ordinaryBlur ≤ σ)
    (ha : m.M⁻¹ ≤ x.leafAmp m k)
    (hw : m.M⁻¹ ≤ S.chassis.wt x m k r)
    {w} (h : w ∈ Set.Ioc 0 A.width) :
    ∃ T : Ticket m u (A.band i j w) (Hall S D r),
      A.Admit D x r i T := by
  obtain ⟨o⟩ := A.has i ho j hj w h
  obtain ⟨P⟩ : Nonempty (Promise A (A.band i j w) i (S.dial t (S.chassis.variant m k r))
      (S.chassis.summand m k r) (S.chassis.shift m k r) σ) := by
    rw [hv,hr,hs]
    exact promise o hsig
  obtain ⟨d⟩ := tr.desk k r σ hk hb P.E
  let f := S.chassis.rowDisp R D.geo D.tuner m k r
  have hf : P.base + f ≤ m.lg ^ 101 := by
    growth [A.hm,P.le,(tr.disp k r).2]
  have op := A.op i j h.1
  have cut := A.cap_le i hj.1 w
  let T : Ticket m u (A.band i j w) (Hall S D r) := {
    probe := fun a => d.send (P.ask a)
    base := P.base + f
    le := hf
    op := op
    short := by
      intro a ha
      rw [← P.time ha]
      obtain ⟨_,_,h₁,h₂,_⟩ := P.pair ha ha
      exact d.short ⟨_,_,h₁,h₂⟩
    sq := by
      intro a b ha hb
      have ds := d.pair (P.pair ha hb)
      rw [P.sq ha hb, P.time ha, P.time hb] at ds
      have eq : (A.band i j w).sq (P.base + f) a b =
          (A.band i j w).sq P.base a b + f * (a.h-b.h)^2 := by unfold Pin.sq; ring
      rw [eq]
      apply ds.trans
      have lt := max_le (ha.le.trans cut) (hb.le.trans cut)
      have nn : 0 ≤ max a.h b.h := le_max_of_le_left (ha.nonneg op)
      calc
        _ ≤ m.soot * (u*m.lg)^2 := by gcongr
        _ = u^2 * (m.soot * m.lg^2) := by ring
        _ ≤ u^2 * ((1 / m.M^100)^2) := by gcongr; exact soot_small A.hm
        _ = _ := by rw [← mul_pow,mul_one_div]
  }
  refine ⟨T, ?_⟩
  intro y z exact hy hc
  refine ⟨row_speed A.hm r hc ha hw, ?_⟩
  intro a ha
  obtain ⟨c,kc,pc⟩ := P.heard ha hy
  have lt : (P.ask a).t ≤ u * m.M := by
    rw [P.time ha]
    apply (ha.le.trans cut).trans
    growth [A.hu,A.hm]
  have h' := d.bill (song s t k y) (hc.2 r).1 (hc.2 r).2 A.hu kc lt
  rw [P.time ha] at h'
  have eq : (A.band i j w).bill T.base (z i) a =
      (A.band i j w).bill P.base (z i) a + f * a.h := by
    change (A.band i j w).bill (P.base + f) _ _ = _
    unfold bill
    ring
  rw [eq, ← zero_add (u / m.M^100)]
  exact (pc.shift _).trans (.abs h')

end Show
end OAI.NumberTheory.Langlands.LatticeModifications.Pin
