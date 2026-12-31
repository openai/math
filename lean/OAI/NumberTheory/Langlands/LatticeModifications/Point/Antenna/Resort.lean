module
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Chalet.Logfire
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Chalet.Icebox
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Chalet.Promoter
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Chalet.Lodge
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry.Provisions
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Shoulder
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Combo
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Linarith

/-! Choosing the year and launching the joint show. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna

open Wall Drift _root_.Filter MGL Supply

variable [GenericKit.{0}] {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {B : Backdrop} {hub : Col} {f : Face} {t : Tuner}
    (a a' : Antenna S B hub f t)
    [VelocityKit.{0}] [Serre.Available.{0}]

/-- One direction. Here q is a width ratio; i is heat scale. -/
@[expose] public def Season : Prop :=
  ∀ (z : ℝ), ∀ η > (0:ℝ), ∀ᶠ q : ℕ in atTop,
    ∃ β : ℕ, 0 < β ∧ ∀ᶠ i : ℕ in atTop,
      ∀ (D : Dress), D.W = q * (i:ℚ)^β → D.n = S.clock.totalDim + 2 →
        a.s.Wears D → a'.s.Wears D → Stars a a' D z η

namespace Chalet
variable {a a'} {c : a.Chalet}

public theorem season (hot : c.Warm a') (low : c.Chill a')
    (covers : Drift.Covers a.l)
    (reads : Reads c.cove c.foot) :
    Season a a' := by
  intro z η pos
  let ε := η / 6
  have small : 0 < ε := by unfold ε; positivity
  have cost : 6*ε ≤ η := by unfold ε; linarith
  obtain ⟨rr,sh,A,p,dim,g,race,team,γ,hγ,stoked⟩ := hot
  obtain ⟨o,load⟩ := g.load
  obtain ⟨d,hd,n,K,compact,neat⟩ := rink team covers reads
  let N : ℝ := portions sh.dim
  have hN : 0 < N := by unfold N portions; positivity
  let C := max (2*N/γ) (2*o.hot/γ)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left ..)
  obtain ⟨q₀,w,R,cool⟩ := low race team n C hC ε small z
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (max q₀ 1))] with q hq
  obtain ⟨pq,mq⟩ := max_le_iff.mp hq.le
  let b : Buffet := ⟨sh.dim,N,o.Z,o.hot,γ,C,q,0⟩
  have clean : b.Clean := ⟨hN,zero_lt_two.trans_le load.rich,load.hot,hγ,hC,mq⟩
  have hc : 2*b.N ≤ b.c*b.γ := (div_le_iff₀ hγ).mp (le_max_left ..)
  have hk : 2*b.hot ≤ b.c*b.γ := (div_le_iff₀ hγ).mp (le_max_right ..)
  have cq : Till.Cash b.q := .nat _
  obtain ⟨β,posβ,start⟩ :=
    stoked b clean rfl dim rfl cq _ (Pantry.tight load) n K compact d hd z
  let G := a.s.haul (b.N*b.q)
  have pow : Tendsto (fun x : ℝ => x^β) atTop atTop :=
    tendsto_pow_atTop posβ.ne'
  have fund := pow.eventually (clean.funds hc hk G R w small)
  have cr := pow.eventually (g.eventually_range (o:=o) (b:=b) rfl rfl rfl rfl cq)
  have save := g.eventually_wells b β hd small
  refine ⟨β,posβ,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (fund.and (cr.and (start.and (neat.and save))))] with i hi
  obtain ⟨funds,run,fire,⟨r,hr⟩,bill⟩ := hi
  let B := b.year β i
  have cash : Till.Cash B.B := Pantry.cash_pow (.nat i) β
  intro D width chunks lead partner
  have size : Together a a' B D := by
    refine ⟨⟨?_,?_⟩,lead,partner⟩
    · rw [width]; push_cast; rfl
    · rw [chunks, ← dim]
      exact (Nat.cast_succ _).symm
  exact promotes size cost (fire (.nat i) r hr D size)
    (cool B dim rfl rfl pq G funds K d i r hr D size) dim funds
    g load (run funds.toGood cash) bill

end Chalet

/-- Both lists. Pricing joint galleries on both sides, for the same enlargement. -/
private def Both (D : Dress) (z η : ℝ) : Prop :=
  ∃ G : Show S f D, Good a a' G z ∧
    (∀ P : a.s.Party a.o D, a.Watches G P → P.Revenue η) ∧
    (∀ P : a'.s.Party a'.o D, a'.Watches G P → P.Revenue η)

variable {a a'} {z η : ℝ}

private lemma combine {D}
    (h : Stars a a' D z η) (h' : Stars a' a D z η) :
    Both a a' D z η := by
  obtain ⟨G,g,k⟩ := h
  obtain ⟨G',g',k'⟩ := h'
  let shows := fun b : Bool => if b then G else G'
  have good (i) : Good a a' (shows i) z := by
    cases i
    · exact ⟨g'.fits,g'.thin,g'.right,g'.left⟩
    · exact g
  exact ⟨_,combo_good good,
    fun _ w => k _ (w.of_combo true),
    fun _ w => k' _ (w.of_combo false)⟩

private lemma joint (h : Season a a') (h' : Season a' a) (z : ℝ) (pos : 0 < η) :
    ∃ᶠ W : ℚ in atTop, ∀ (D : Dress), D.W = W → D.n = S.clock.totalDim + 2 →
      a.s.Wears D → a'.s.Wears D → Both a a' D z η := by
  obtain ⟨q,p,⟨b,pb,x⟩,⟨c,pc,y⟩⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((h z η pos).and (h' z η pos))).exists
  rw [frequently_atTop]
  intro W₀
  have large : Tendsto (fun i : ℕ => q * (i:ℚ)^(b*c)) atTop atTop :=
    ((tendsto_pow_atTop (mul_pos pb pc).ne').comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (Nat.cast_pos.mpr p)
  obtain ⟨i,s,x,y⟩ := ((large.eventually (eventually_ge_atTop W₀)).and
    (((tendsto_pow_atTop pc.ne').eventually x).and ((tendsto_pow_atTop pb.ne').eventually y))).exists
  refine ⟨_,s,?_⟩
  intro D width chunks u v
  refine combine (x D ?_ chunks u v) (y D ?_ chunks v u)
  · rw [width,Nat.cast_pow,mul_comm b c,pow_mul]
  · rw [width,Nat.cast_pow,pow_mul]

public theorem Season.profit (h : Season a a') (h' : Season a' a) :
    Profit a a' := by
  intro z η pos
  refine (joint h h' z pos).mono ?_
  intro W run
  refine ⟨S.clock.totalDim + 2,Nat.le_add_left ..,?_⟩
  intro D width chunks u v
  obtain ⟨G,g,k,_⟩ := run D width chunks u v
  exact ⟨G,g,k⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
