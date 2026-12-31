module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Kin
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Late
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Bitscope

/-! Economic bounds on panels observed from the Wheel. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}
open Worth Pane Pillar

abbrev rate (e : Eagle s Ω) (paint : Worth.Paint S r) (x : r.F → ℝ) (j : ℝ) :=
  e.O.gross (paint (x,j))

structure Patch (e : Eagle s Ω) (paint : Worth.Paint S r) (x : r.F → ℝ) (j : ℝ) : Prop where
  nn : 0 ≤ x
  pos : 0 < j
  wide : e.O.wide (paint (x,j))

variable {x : r.F → ℝ} {j : ℝ}

private lemma badges (α : Badges) : 0 ≤ r.here α.width :=
  fun _ => Rat.cast_nonneg.mpr <| Finset.sum_nonneg fun b _ => by
    rw [Badge.width]
    exact ite_nonneg b.pos.le le_rfl

private lemma enough {δ : ℝ} (hd : 0 < δ) (nn : 0 ≤ x) :
    ∀ᶠ z in 𝓝 x, 0 ≤ z → (1 - δ) • x ≤ z := by
  suffices ∀ᶠ z in 𝓝 x, ∀ i, 0 ≤ z i → (1-δ)*x i ≤ z i by
    exact this.mono fun _ h hz i => h i (hz i)
  apply eventually_all.mpr
  intro i
  rcases (show 0 ≤ x i from nn i).eq_or_lt with e|p
  · rw [← e,mul_zero]; exact .of_forall fun _ h => h
  have h := (continuous_apply i).continuousAt (x := x)
  exact (h.eventually (le_mem_nhds (show (1-δ)*x i < x i by nlinarith))).mono fun _ h _ => h

variable [Serre.Available.{0}] [PrintingKit]

abbrev net (Q : Ministry.Floor r h e) (a : Client M) n K j f w :=
  gap (head Q a) (deadline Q a n K j (addC f w)) -
  gap (head Q a) (deadline Q a n K j f)

namespace Bank

variable (B : Bank Q paint) (P : Patch e paint x j) {ε : ℝ} (he : 0 < ε)
include B P he

lemma sky :
    ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ K a m, Fly Q a m → obs r a.A ∈ U →
      net Q a n K j 0 1 ≤ mass Ω K * (m * (rate e paint x j + ε)) := by
  obtain ⟨U,u,h⟩ := B.ceiling P.nn P.pos P.wide ε he
  refine ⟨_,eventually_eventually_nhds.mpr u,?_⟩
  filter_upwards [h,cheap B.basic.eagle P.pos e.O.costs.zero_mem] with n v c K a m z obs
  refine le_of_tendsto (z.gain (c K) (coupon_step (c K) zero_le_one).1) ?_
  have t := (obs_payment z.buyer B.basic.printing).eventually obs
  filter_upwards [t,B.go z,v K] with i y ok v
  rw [mul_left_comm (mass Ω K) m]
  exact mul_le_mul_of_nonneg_left (v _ ok y) z.nonneg

lemma short (d : Bool) (t : ℝ) (ht : 0 < t) :
    ∃ U ∈ 𝓝 x, ∀ᶠ K in Mask.lit (mass Ω), ∀ a m, Fly Q a m → obs r a.A ∈ U → Cell r a.A →
      Spark (lens Q a d 0).M ((lens Q a d 0).L K j t)
        (mass Ω K * (m * (rate e paint x j - ε))) := by
  obtain ⟨δ,hd,_,h⟩ := B.bite P.nn P.pos P.wide ε he t ht
  refine ⟨_,eventually_eventually_nhds.mpr (enough hd P.nn),Mask.eventually_lit.mpr ?_⟩
  filter_upwards [h] with K k pos a m z obs cell
  obtain ⟨u,b,p,l,bp,lt,v⟩ := k pos
  have rch := B.reach z d .zero K
  refine ⟨b*u,mul_pos bp p, le_trans ?_ (clip_anti_right (rch.nest P.pos.le p.le l) _ _)⟩
  have e0 := sub_nonneg.mpr lt.le
  have sec := rch.sec e0 (sub_le_self _ bp.le) p.le
  rw [sub_sub_cancel] at sec
  rw [← sec]
  refine ge_of_tendsto (B.profit z d .zero K e0 p.le P.pos.le p.le) ?_
  filter_upwards [(obs_payment z.buyer B.basic.printing).eventually obs,
    B.go z,cell.lane,v] with i y ok lane v
  have hi := v _ ok ⟨_,Finset.Subset.refl _, y (badges _), lane⟩
  have end_eq (c : ℝ) : endpt e d 0 K c u = link s (Ω ⊓ K) c u := zero_add _
  rw [end_eq,end_eq,mul_left_comm _ m,mul_left_comm _ m,← mul_assoc (b*u)]
  exact mul_le_mul_of_nonneg_left hi z.nonneg

lemma low {l : ℝ} (lt : j < l) :
    ∃ U ∈ 𝓝 x, ∃ R ∈ Mask.lit (mass Ω), ∀ᶠ n in atTop, ∀ K ∈ R,
      ∀ a b m, Kin Q a b m → obs r a.A ∈ U →
        Spark (head Q a) (deadline Q a n K l 0)
          (mass Ω K * (m * (rate e paint x j - ε))) := by
  have p := lt_trans P.pos lt
  have v := B.basic.eagle
  obtain ⟨U,u,h⟩ := B.short P he false 1 one_pos
  refine ⟨U,u,_,h,?_⟩
  filter_upwards [B.slot false p, cheap v p e.O.costs.zero_mem,
    B.coupon p, (target_limit l).eventually (le_mem_nhds lt),
    v.air.depth_tendsto.eventually (eventually_ge_atTop 1)] with n link c sq le ge K k a b m z obs
  apply (z.same _ (c K) (sq K)).spark.mpr
  change Spark (head Q b) (deadline ..) _
  rw [← free_head z.twin.famous false, link K b m z.twin]
  have rch := B.reach z.twin false .zero K
  exact (k b m z.twin (z.obs_eq ▸ obs) z.bright).anti
    ((rch.anti P.pos.le le (zero_le_one.trans ge)).trans (rch.nest P.pos.le zero_le_one ge))

end Bank
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
