module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Profit

/-! # Gate visibility

One aperture for one peak; the charge can be tested with any slit. We
use a powered sensor from the satellite alone. Rather than change that
sensor as the aperture fills up, use a sharp ticket at the target rate,
and charge to any sensor cutting out on the sectors of a PG ray.

On a slit of width b, use root profits with lane R.h: each step
of depth R.b, the missed part of profit is zero (forced to buy all
bumps). Total profit thus detected for all but a tiny allowance for
buffering at slit end.
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}
variable {Z M : Type} {g : Country Z M}
variable {X Y : Cord d} [Rich X] [Rich Y]
variable {p : Tariff Z X} {t : Tariff Z Y} {r : Tariff (Z × Z) (X*Y)}
variable {R : Country.Ray Z} {Ω δ x v y l u s H}
variable (shine : g.Shines R Ω δ x v y l u s H)

section
include shine

private theorem catch_all (hl : 0 < l)
    (pp : p.Good) (sat : t.Satellite g y) (pair : p.Pair t r g)
    {q : Sensor Y s} (hq : Single q.pulse ⊤ s)
    {a : Patch (X*q.D)} (lane : a ≤ wall q.D (buy p R.h))
    (pull : (q.lens X).push a ≤ wall q.E (buy r (g.flag R.h Ω u R.t))) :
    a ≤ wall q.D (buy p R.all) := by
  rw [merge_all shine pp,wall_inf,wall_many]
  apply le_inf lane (Finset.le_inf _)
  intro i _
  have w := (wpos shine).le
  have hu := hl.trans (shine.L_in.1.trans shine.L_in.2)
  have fh := fair_h shine
  have fi := fair_screen shine w i
  have fj : Fair (core_fee R u i) := fair_badge w _
  have inward : lag (R.w u) (buy r (g.flag R.h Ω u R.t)) ≤
      box (buy p (R.h + R.screen i (R.w u))) (buy t (core_fee R u i)) := by
    have fk := fair_flag g fh Ω hu.le shine.t_pos.le
    rw [←dearer pair.toGood fk w, ←bought_toll pair.rectangle fi fj]
    exact pair.dominates (fair_plus fk w) (fair_toll fi fj) (shine.inward i _ fh)
  refine screen pp shine.b_pos.le w fh fi (fair_add fh (fair_bump shine i)) ?_ lane ?_
  · intro z
    simp only [plus,Pi.add_apply,Pi.sup_apply,Country.Ray.screen,badge]
    split
    · exact le_sup_of_le_right (by linarith only [(shine.bump i z).2])
    · exact le_sup_of_le_left (by linarith only [show R.bump i z ≤ 0 from not_lt.mp ‹_›])
  · have spot := Sensor.spots i hq sat shine hl (by rw [post_top]; exact le_top)
    apply le_trans _ (Sensor.retina q spot (rich_fee sat.toGood fj) (rich_fee pp fi))
    apply le_inf
    · refine (lag_le lane).trans ?_
      rw [←wall_lag, ←dearer pp fh w]
      apply wall_le _ (dear pp fi (fair_plus fh w) _)
      intro z
      simp only [plus,Pi.add_apply,Country.Ray.screen,badge]
      split
      · exact le_rfl
      · exact add_le_add le_rfl w
    · rw [←Reach.gc,Reach.comm]
      apply (lag_le pull).trans
      rw [←wall_lag]
      exact wall_le _ inward


variable [GeneralizedBooleanAlgebra M]

private theorem ray_bound {K} (hg : g.Sunny K) (hl : 0 < l)
    {a : ℝ} (hu : u < a) (hδ : 0 ≤ 1-δ-H) (hH : 0 < H)
    (sat : t.Satellite g y) (ready : GateReady g a x p t r)
    {q : Sensor Y s} (hq : Single q.pulse ⊤ s)
    (W b : ℝ) (hb : 0 < b) (hbW : b ≤ W) :
    ∀ᶠ N in atTop, ∀ π : Finpartition Ω,
      d.bill ((b-2*H)*((1-δ-H)*g.gross x)) ≤
      q.hit (lag (W-b) ⊤) (π.parts.inf fun c => buy r (g.mark c a N) ⊔ lag W ⊤) := by
  have up' := hl.trans (shine.L_in.1.trans shine.L_in.2)
  have hw := hb.trans_le hbW
  have o := sub_nonneg.mpr hbW
  filter_upwards [eventually_ge_atTop R.t, eventually_ge_atTop (W/(a-u))] with N n deep π
  let m := π.parts.inf fun c => buy r (g.mark c a N) ⊔ lag W ⊤
  let c := (q.lens X).pre (wall q.E m)
  let lane := wall q.D (buy p R.h)
  let f (z : ℝ) := toll (lag (W-b+z) lane) c
  have low : f 0 ≤ q.hit (lag (W-b) ⊤) m := by
    rw [Sensor.hit,wall_lag,wall_top]
    unfold f
    rw [add_zero]
    exact lower_toll (lag_le le_top) c
  refine le_trans (staircase shine.b_pos
    (mul_nonneg hδ (hg.gross_nn ready.root.pos)) f (fun _ _ => positive ..) ?_) low
  intro z hz hz'
  have nn := add_nonneg o hz
  let t₀ := lane ⊓ lift (W-b+z) c
  have drop : t₀ ≤ wall q.D (buy p R.all) := by
    apply catch_all shine hl ready.root.toGood sat ready.pair hq inf_le_left
    refine battery_buffer ready.pair.toGood (fair_h shine)
      (fun j => (shine.h_range j).2) hg π up'.le (up'.trans hu).le shine.t_pos.le
      (shine.t_pos.le.trans n) nn hw.le ?_ ?_
      (fun j => ready.falls (fair_h shine) shine.h_paid j up' hu.le shine.t_pos n) ?_ ?_
    · have w : u * R.t ≤ H := shine.w_small
      linarith only [w,hz']
    · rw [div_le_iff₀ (sub_pos.mpr hu),mul_comm N] at deep
      linarith only [deep,hz',hH]
    · apply le_trans ((q.lens X).push_le inf_le_left)
      have e : first R.h = Tariff.toll R.h (0 : Fee Z) := by
        ext
        simp [first,Tariff.toll]
      rw [e,bought_toll ready.pair.rectangle (fair_h shine) fair_zero,bought sat.toGood]
      exact q.send _
    · rw [←Reach.comm,Reach.gc,lag_gc]
      exact inf_le_right
  have pay := profit shine ready.root (battery q.power.battery) c nn
  rw [zero_toll.mpr drop, add_zero, add_assoc (W-b), mul_assoc] at pay
  exact pay

end


variable [GeneralizedBooleanAlgebra M]

private theorem choose_slit {K} (hg : g.Sunny K) {a b m ε} (ha : 0 < a)
    (hδ : 0 < 1-δ) (hS : 0 < g.mass Ω a) (he : 0 < ε) :
    ∃ H l u s : ℝ, 0 < H ∧ 0 ≤ 1-δ-H ∧ 0 < l ∧ l < u ∧ u < a ∧
      0 < s ∧ s < g.mass Ω u - g.mass Ω l ∧ s ≤ g.mass Ω a ∧
      g.mass Ω a * (b * (1-δ)*m - ε) ≤ s * ((b-2*H)*((1-δ-H)*m)) := by
  let S (H : ℝ) := g.mass Ω (a-H) - g.mass Ω H - H
  have S0 : S 0 = g.mass Ω a := by simp [S,Country.mass,hg.dim_pos.ne']
  have sc : Continuous S := by unfold S Country.mass; fun_prop
  have pc : Continuous (fun H => S H * ((b-2*H)*((1-δ-H)*m))) := by fun_prop
  have k : g.mass Ω a * (b * (1-δ)*m - ε) < S 0 * ((b-2*0)*((1-δ-0)*m)) := by
    rw [S0, mul_zero, sub_zero, sub_zero, ←mul_assoc b]
    exact mul_lt_mul_of_pos_left (sub_lt_self _ he) hS
  let L := 𝓝[>] (0:ℝ)
  have n : L ≤ 𝓝 0 := nhdsWithin_le_nhds

  have pos : ∀ᶠ H in L, 0 < H := self_mem_nhdsWithin
  obtain ⟨H,hH,i,j,v,w⟩ := (pos.and (((eventually_lt_nhds hδ).filter_mono n).and
    (((eventually_lt_nhds (half_pos ha)).filter_mono n).and
      ((((sc.tendsto 0).mono_left n).eventually
        (eventually_gt_nhds (hS.trans_eq S0.symm))).and
        (((pc.tendsto 0).mono_left n).eventually (eventually_gt_nhds k)))))).exists
  have u : H < a-H := by linarith only [j]
  have u' := sub_lt_self a hH
  refine ⟨H,H,a-H,S H,hH,sub_nonneg.mpr i.le,hH,u,u',v,sub_lt_self _ hH,?_,w.le⟩
  have coeff := mul_nonneg hg.factor_pos.le (hg.area_nn Ω)
  calc
    _ ≤ _ := sub_le_self _ hH.le
    _ ≤ g.mass Ω (a-H) := sub_le_self _ (mul_nonneg coeff (pow_nonneg hH.le _))
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hH.trans u).le u'.le _) coeff


theorem unscale {k : ℝ} (hk : 0 < k) {a b : Bud d.U}
    (h : k • a ≤ k • b) : a ≤ b := by
  simpa only [inv_smul_smul₀ hk.ne'] using
    smul_le_smul_of_nonneg_left h (inv_pos.mpr hk).le

omit [Rich Y] in
theorem gate [SemiRotorKit.{0,0}] (hd : d.Open)
    {K} (hg : g.Sunny K) (Ω : M) (ho : 0 < g.area Ω)
    (δ) (hδ : 0 ≤ δ) (hok : g.spoil Ω δ)
    (a y) (ha : 0 < a) (hy : K*a ≤ y)
    (t : Tariff Z Y) (sat : t.Satellite g y) :
    ∃ p : GatePulse Y, p.Bright g t Ω δ a := by
  have := rich_of Y hd sat.weighs
  have hS : 0 < g.mass Ω a :=
    mul_pos (mul_pos hg.factor_pos ho) (pow_pos ha _)
  obtain ⟨target,sharp⟩ := sensor hS (⊤ : Y.Cut)
  refine ⟨target.pulse,target.power,?_⟩
  intro X x p r ready W b ε hb hbW he
  have := rich_of X hd ready.root.weighs
  rcases le_or_gt (1-δ) 0 with h|h
  · have i : b * (1-δ)*g.gross x - ε ≤ 0 :=
      (sub_lt_self _ he).le.trans (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hb.le h) (hg.gross_nn ready.root.pos))
    exact .of_forall fun _ _ => (Bud.mono_bill i).trans
      ((map_zero _).trans_le (nonneg _ _ _))
  obtain ⟨H,l,u,s,hH,hδ',hl,hlu,hu,hs,hs',hst,k⟩ :=
    choose_slit hg (b := b) (m := g.gross x) ha h hS he
  have y' : K*u ≤ y := (mul_le_mul_of_nonneg_left hu.le hg.K_pos.le).trans hy
  obtain ⟨R,shine⟩ := hg.rays hδ hok hl hlu ready.root.pos y' y' hs hs' hH
  obtain ⟨q,hq⟩ := sensor hs (⊤ : Y.Cut)
  filter_upwards [ray_bound shine hg hl hu hδ' hH sat ready hq W b hb hbW] with N hN π
  rw [target.loss]
  apply unscale hS
  apply le_trans _ (q.stretch target hst sharp _ _)
  apply le_trans _ (smul_le_smul_of_nonneg_left (hN π) hs.le)
  rw [Desk.bill, Bud.smul_bill, Bud.smul_bill]
  exact Bud.mono_bill k

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
