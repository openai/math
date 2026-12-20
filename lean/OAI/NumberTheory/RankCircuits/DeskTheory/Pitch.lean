module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Palette
public import OAI.NumberTheory.RankCircuits.Place.API
public import OAI.NumberTheory.RankCircuits.Analytic.PNT

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open NumberField Filter Spectrum
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Scene} {α β : Type}
variable {p : Nat.Primes}

variable {P : Setup K S} {I J : Type}

namespace Fieldwork


open Real PNT

structure Pitch where
  η : ℝ
  pos : 0 < η
  small : η ≤ 1/4

namespace Pitch

variable (d : Pitch)

def k := 1+d.η

lemma wide : 1 < d.k := lt_add_of_pos_right _ d.pos

lemma kp : 0 < d.k := zero_lt_one.trans d.wide

def δ := log (1+d.η^2)

lemma depth : 0 < d.δ := log_pos (lt_add_of_pos_right _ (sq_pos_of_pos d.pos))

lemma depth_le : d.δ ≤ d.η^2 := by
  unfold δ
  linarith [log_le_sub_one_of_pos (show 0 < 1+d.η^2 by positivity)]

def tube (t : ℝ) : Band :=
  ⟨exp t,exp (t+d.δ),exp_pos _,exp_lt_exp.mpr (lt_add_of_pos_right _ d.depth)⟩

lemma a (t : ℝ) : (d.tube t).a = exp t := rfl

lemma b (t : ℝ) : (d.tube t).b = exp t * (1+d.η^2) := by
  simp [tube,δ,exp_add, exp_log (show 0 < 1+d.η^2 by positivity)]

lemma ell (t : ℝ) : (d.tube t).ell = d.δ := by simp [tube,Band.ell_eq]

def bill := 1+d.η^2+d.η/2

lemma cost (t : ℝ) : factor (d.tube t) d.k = exp t * d.bill := by
  rw [factor,a,b,k,bill,add_sub_cancel_left]
  have := d.pos
  field_simp
  ring

lemma bill_pos : 0 < d.bill := by unfold bill; have := d.pos; positivity

lemma bill_le : d.bill ≤ 1+d.η := by
  unfold bill
  nlinarith [d.small, d.pos]

def halo (t : ℝ) := expand (d.tube t) d.k d.wide

lemma fits (a : Entry K) (u : Unram K p) (t : ℝ) (j : ℤ)
    (l : log a.band.a + 2*d.η ≤ (j:ℝ)*logp p + t)
    (r : (j:ℝ)*logp p + t ≤ log a.band.b - 2*d.η) :
    Fits a (d.halo t) j p := by
  have p0 := Model.scale_pos p j
  have slack : log d.k ≤ d.η := by
    simpa [k] using log_le_sub_one_of_pos d.kp
  refine ⟨u, ?_, ?_⟩
  · rw [← log_lt_log_iff a.band.pos (Band.pos _), Band.a_scale _ p0,
      log_mul p0.ne' (d.halo t).pos.ne', log_zpow]
    change _ < (j:ℝ)*logp p + log (exp t/d.k)
    rw [log_div (exp_pos _).ne' d.kp.ne', log_exp]
    linarith [d.pos]
  · rw [← log_lt_log_iff (Band.pos' _) a.band.pos', Band.b_scale _ p0,
      log_mul p0.ne' (d.halo t).pos'.ne', log_zpow]
    change (j:ℝ)*logp p + log (exp _ * d.k) < _
    rw [log_mul (exp_pos _).ne' d.kp.ne',log_exp]
    nlinarith [d.pos,d.small,d.depth_le]

lemma cofinite_all {g : Nat.Primes → Prop} (h : ∀ᶠ p in cofinite, g p) (x : ℝ) :
    ∀ᶠ t in atTop, ∀ p, t + x < logp p → g p := by
  rw [eventually_cofinite] at h
  obtain ⟨m,hm⟩ := (Set.Finite.image logp h).bddAbove
  filter_upwards [eventually_ge_atTop (m-x)] with t ht p hp
  by_contra np
  have : logp p ≤ m := hm ⟨p,np,rfl⟩
  linarith

def lx (a : Band) := log a.a + 2*d.η
def ly (a : Band) := log a.b - 2*d.η

def sky (a : Band) (t : ℝ) := primesOC (t + -d.ly a) (t + -d.lx a)

def soil (a : Band) (t : ℝ) := primesOC (t + d.lx a) (t + d.ly a)

lemma sky_fits (a : Entry K) :
    ∀ᶠ t in atTop, ∀ p ∈ d.sky a.band t, Fits a (d.halo t) (-1) p := by
  filter_upwards [cofinite_all (cofinite_unram K) (-d.ly a.band)] with t ht p hp
  rw [sky,mem_primesOC,lx,ly] at hp
  apply d.fits _ (ht p hp.1) <;> push_cast <;> linarith

lemma soil_fits (a : Entry K) :
    ∀ᶠ t in atTop, ∀ p ∈ d.soil a.band t, Fits a (d.halo (-t)) 1 p := by
  filter_upwards [cofinite_all (cofinite_unram K) (d.lx a.band)] with t ht p hp
  rw [soil,mem_primesOC,lx,ly] at hp
  apply d.fits _ (ht p hp.1) <;> push_cast <;> linarith

lemma sky_pay (pnt : Basic) (a : Entry K) :
    Tendsto (fun t => ∑ p ∈ d.sky a.band t, coin (d.tube t) d.k (-1) a p)
      atTop (𝓝 ((a.order:ℝ) * max 0 (exp (-d.lx a.band) - exp (-d.ly a.band)) / d.bill)) := by
  rcases le_total (-d.ly a.band) (-d.lx a.band) with le|le
  · rw [max_eq_right (sub_nonneg.mpr (exp_le_exp.mpr le))]
    have g := ((pnt.tendsto_add_sum le).const_mul (a.order:ℝ)).div_const d.bill
    convert g using 1
    ext t
    simp only [sky, coin, Shadow.toll,cost]
    norm_num
    rw [← Finset.sum_div,← Finset.mul_sum]
    simp [logp, div_eq_mul_inv]
    ring
  · have empty (t : ℝ) : d.sky a.band t = ∅ := by
      ext p
      simp [sky]
      intro h
      linarith
    rw [max_eq_left (sub_nonpos.mpr (exp_le_exp.mpr le))]
    simp [empty]

def limitPay (η : ℝ) (a : Entry K) : ℝ :=
  (a.order:ℝ) * max 0
    (exp (-(log a.band.a + 2*η)) - exp (-(log a.band.b - 2*η))) / (1+η^2+η/2)

lemma limitPay_zero (a : Entry K) :
    limitPay 0 a = (a.order:ℝ) * a.band.mu := by
  simp [limitPay,exp_neg,exp_log a.band.pos,exp_log a.band.pos']
  exact .inl (max_eq_right a.band.mu_pos.le)

lemma choose_sky [Fintype I] (e : I → Entry K) {r : ℝ} (lt : r < mu e) :
    ∃ d : Pitch, r < wt K * ∑ i, limitPay d.η (e i) := by
  have h : Tendsto (fun η => wt K * ∑ i, limitPay η (e i))
      (𝓝[>] 0) (𝓝 (wt K * ∑ i, limitPay 0 (e i))) := by
    apply ContinuousAt.continuousWithinAt
    unfold limitPay
    fun_prop (disch := norm_num)
  simp_rw [limitPay_zero] at h
  obtain ⟨η,gt,η0,η1⟩ := ((h.eventually (lt_mem_nhds lt)).and
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1/4 by norm_num))).exists
  exact ⟨⟨η,η0,η1.le⟩,gt⟩

lemma sky_palette [Fintype I] [PrismAPI] [IsGalois ℚ K] (pnt : Basic)
    (P : Setup K S) {e : I → Entry K} (sep : Separate e)
    {r : ℝ} (lt : r < mu e) :
    ∃ d : Pitch, ∀ᶠ t in atTop, ∃ σ, Offer P e (d.tube t) σ r := by
  obtain ⟨d,h⟩ := choose_sky e lt
  refine ⟨d, ?_⟩
  have lim := (tendsto_finsetSum Finset.univ (fun i _ => d.sky_pay pnt (e i))).const_mul (wt K)
  filter_upwards [eventually_all.mpr (fun i => d.sky_fits (e i)),
    lim.eventually (lt_mem_nhds h)] with t fits paid
  exact palette d.wide sep fits r paid.le

end Pitch

end Fieldwork

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
