module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon.Shadow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon.Analytic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RankAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Period probing from the tape
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon

open Analysis.Langlands

open ArithmeticIntersections Arith

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes} {h : P.Eval p → G}
variable [LengthComplete R.G]

open Set Filter _root_.MeasureTheory
open scoped Topology

private lemma margin {a b : ℝ} (hab : a < b) {s : Set ℝ} (hs : IsCompact s)
    (sub : s ⊆ Ioo a b) :
    ∃ δ > 0, a + δ < b - δ ∧ s ⊆ Ioo (a + δ) (b - δ) := by
  let g x := min (x - a) (b - x)
  obtain ⟨y, hy, miny⟩ := (hs.insert ((a+b)/2)).exists_isMinOn
    ⟨_, mem_insert _ _⟩ (f := g) (by unfold g; fun_prop)
  have hy' : y ∈ Ioo a b := (insert_subset (by constructor <;> linarith) sub) hy
  have pos : 0 < g y := lt_min (by linarith [hy'.1]) (by linarith [hy'.2])
  obtain ⟨δ, hd, lt⟩ := exists_between pos
  refine ⟨δ, hd, ?_, ?_⟩
  · obtain ⟨_, _⟩ := lt_min_iff.mp lt
    linarith
  intro z hz
  obtain ⟨_, _⟩ := lt_min_iff.mp (lt.trans_le (miny (mem_insert_of_mem _ hz)))
  constructor <;> linarith

omit [BorelSpace G] [IsTopologicalGroup G] in
private lemma far {d : TimeGroup G} {a δ b x Y : ℝ} {k : ℤ}
    (hx : x < δ/2) (hy : Y - k • time d ∈ Ioo (a - δ) (a + δ/2))
    {B : Box L} (lo : B.band.lo = Y) (len : B.band.len = x) (age : B.age = b)
    (z : TimeGroup G) (pos : 0 < B.profile (z * d ^ k)) :
    time z ∈ Ioo (a - δ) (a + δ) ∧ B.profile (z * d ^ k) = b := by
  have t : (z * d ^ k).1.toAdd = time z + k • time d := by simp [time]
  rw [B.profile_apply] at pos ⊢
  split at pos
  · rename_i mem
    rw [ite_eq_left mem]
    change B.band.lo < _ ∧ _ ≤ B.band.hi at mem
    rw [t] at mem
    unfold FBand.len at len
    exact ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, age⟩
  · exact False.elim (lt_irrefl _ pos)

omit [CompactSpace G] in
private lemma pair {d : TimeGroup G} {a c : ℝ} (hc : 0 < c)
    {f g : TimeGroup G → ℝ}
    (hf : Test (strip a (time d)) f) (hg : Test (strip a (time d)) g) :
    ∃ F H : Profile G, (F ⊔ H).toFun = pairTest d c f g ∧
      (∀ z, 0 < F z → z ∈ tsupport f ∧ F z ≤ c) ∧
      (∀ z, 0 < H (z * d) → z ∈ tsupport g ∧ H (z * d) ≤ c) := by
  let mk (u : TimeGroup G → ℝ) (hu : Test (strip a (time d)) u) : Profile G :=
    ⟨_, (IsSignal.of_continuous hu.cont hu.compact).const_smul c,
      fun z => mul_nonneg hc.le (hu.range z).1⟩
  have good u hu (z) (pos : 0 < mk u hu z) :
      z ∈ tsupport u ∧ mk u hu z ≤ c :=
    ⟨subset_tsupport u ((pos_of_mul_pos_right pos hc.le).ne'),
      (mul_le_mul_of_nonneg_left (hu.range z).2 hc.le).trans (mul_one _).le⟩
  refine ⟨mk f hf, (mk g hg).right d, ?_, good f hf, ?_⟩
  · ext z
    change max (c * f z) (c * g (z * d⁻¹)) = c * (f z + g (z * d⁻¹))
    rcases eq_or_ne (f z) 0 with hz|hz
    · rw [hz, mul_zero, zero_add, max_eq_right (mul_nonneg hc.le (hg.range _).1)]
    have hi : time z < a + time d := (hf.sub (subset_tsupport f hz)).2
    have : g (z * d⁻¹) = 0 := by
      by_contra hn
      have : a < time z + -time d := (hg.sub (subset_tsupport g hn)).1
      linarith
    rw [this, mul_zero, add_zero, max_eq_left (mul_nonneg hc.le (hf.range _).1)]
  intro z
  rw [Profile.right_apply, mul_inv_cancel_right]
  exact good g hg z

abbrev rev (ν : Nat.Primes → Measure G) (f : TimeGroup G → ℝ) :=
  horizonSum ν (fun z => f z⁻¹)

theorem period [EvalRank] (v : l.ValidAt p h) {m : PrimeMotion P G}
    (probe : l.Probe m)
    {e : P.Eval p} {d : TimeGroup G} (al : Aligns l e d) (td : time d = logPrime p) :
    PeriodProbe (rev m.measure) d := by
  have pd : 0 < time d := td.symm ▸ logPrime_pos p
  refine ⟨pd, ?_⟩
  intro U hU a k lim f g hf hg disj c hc w hw
  obtain ⟨F, H, eq, testF, testH⟩ := pair hc.1 hf hg
  rw [← eq, show w = logPrime p + (w - time d) by rw [← td]; ring]
  apply probe (logPrime_pos p) _ hU _ _ (sub_pos.mpr hw)
  · rw [eq]
    exact continuous_const.smul (hf.cont.add (hg.cont.comp
      (continuous_id.mul continuous_const)))
  obtain ⟨δ, hd, gap, sub⟩ := margin (lt_add_of_pos_right a pd)
    ((hf.compact.union hg.compact).image continuous_time)
    (image_subset_iff.mpr (union_subset hf.sub hg.sub))
  have test {z} (hz : z ∈ tsupport f ∪ tsupport g) :
      time z ∈ Ioo (a+δ) (a + time d - δ) :=
    sub ⟨z, hz, rfl⟩
  have fit {z} (hz : z ∈ tsupport f ∪ tsupport g) :
      time z ∈ Ioc (a-δ) (a-δ + logPrime p) :=
    ⟨by linarith [(test hz).1], by linarith [(test hz).2]⟩
  filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with x hx
  filter_upwards [Ioc_mem_nhdsGT hc.1] with b hb
  have nh : Ioo (a - δ) (a + δ/2) ∈ 𝓝 a := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [lim.eventually nh] with y hy
  intro B lo len age
  have box := far (k := k y) (d := d) hx.2 hy lo len age
  apply triple v al hc.2 (x := a - δ) (k := k y)
    (age.le.trans (hb.2.trans hc.2.le))
  · intro z
    rw [mul_one]
    exact fun pos => ⟨fit (.inl (testF z pos).1), (testF z pos).2⟩
  · exact fun z pos => ⟨fit (.inr (testH z pos).1), (testH z pos).2⟩
  · intro z pos
    obtain ⟨⟨lo, hi⟩, eq⟩ := box z pos
    exact ⟨⟨lo, by linarith⟩, eq.le.trans hb.2⟩
  · exact fun z s r => disjoint_left.mp disj (testF z s).1 (testH z r).1
  intro z pos h
  exact (box z pos).1.2.not_gt (test (h.imp (fun s => (testF z s).1) (fun s => (testH z s).1))).1

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Horizon
