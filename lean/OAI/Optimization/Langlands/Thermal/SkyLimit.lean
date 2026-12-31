module

public import OAI.Optimization.Langlands.Thermal.Weather.SkyCuts
public import OAI.NumberTheory.Langlands.RankedLimit
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Saturation, completeness and the lens

Keep a countable record of distances to an approximating sequence, and
one extra observable for use later (such as gap divided by temperature).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands

variable {C : Climate}

theorem sky_diag {X : ℕ → Type*} {T : Type*} [TopologicalSpace T] [FirstCountableTopology T]
    {r : ∀ n, X n → T} {x : ℕ → ∀ n, X n} {y : ℕ → T} {a : T}
    (h : ∀ k, Tendsto (fun n => r n (x k n)) sky (𝓝 (y k))) (hy : Tendsto y atTop (𝓝 a)) :
    ∃ z : ∀ n, X n, Tendsto (fun n => r n (z n)) sky (𝓝 a) := by
  have nh (n) : Nonempty (X n) := ⟨x 0 n⟩
  obtain ⟨s, b⟩ := (𝓝 a).exists_antitone_basis
  obtain ⟨z, hz⟩ := UFrame.omega.saturation_nat (P := fun n j w => r n w ∈ s j) (fun m => by
    obtain ⟨k, hk⟩ := (hy.eventually (eventually_eventually_nhds.mpr (b.mem m))).exists
    exact ((h k).eventually hk).mono fun n hn => ⟨x k n, fun _ h => b.antitone h.le hn⟩)
  exact ⟨z, b.tendsto_right_iff.mpr fun j _ => hz j⟩

namespace Weather

variable (A : Weather C)

def stretch (n) (x y : A.L n) : ℝ :=
  (A.F n).μ none (x ⊔ y) - (A.F n).μ none (x ⊓ y)

theorem lim_stretch (x y : A.Rep) :
    Tendsto (fun n => A.stretch n (x.val n) (y.val n)) sky (𝓝 (dist (A.cls x) (A.cls y))) := by
  rw [dist_eq_rdist, rdist_eq, ← cls_sup, ← cls_inf, rk_cls, rk_cls]
  exact (A.lim_mass ..).sub (A.lim_mass ..)

theorem saturate (f : ∀ n, A.L n → EReal) {x : ℕ → A.Rep} {t : ℕ → EReal} {a : EReal}
    (h : ∀ k, Tendsto (fun n => f n ((x k).val n)) sky (𝓝 (t k)))
    (ht : Tendsto t atTop (𝓝 a)) (cx : CauchySeq (A.cls ∘ x)) :
    ∃ z : A.Rep, Tendsto (A.cls ∘ x) atTop (𝓝 (A.cls z)) ∧
      Tendsto (fun n => f n (z.val n)) sky (𝓝 a) := by
  let y := A.cls ∘ x
  choose d hd using fun j =>
    cauchySeq_tendsto_of_complete
      ((uniformContinuous_const (b := y j) |>.dist uniformContinuous_id).comp_cauchySeq cx)
  have dz : Tendsto d atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨m, hm⟩ := Metric.cauchySeq_iff.mp cx (ε/2) (by positivity)
    filter_upwards [eventually_ge_atTop m] with j hj
    apply lt_of_le_of_lt _ (half_lt_self he)
    apply le_of_tendsto ((hd j).dist tendsto_const_nhds)
    filter_upwards [eventually_ge_atTop m] with k hk
    simpa [y] using (hm j hj k hk).le
  let r (n) (w : A.L n) :=
    (f n w, (A.F n).gap w, fun j => A.stretch n ((x j).val n) w)
  have step (k) : Tendsto (fun n => r n ((x k).val n)) sky
      (𝓝 (t k, 0, fun j => dist (y j) (y k))) :=
    (h k).prodMk_nhds ((A.lim_zero _).prodMk_nhds
      (tendsto_pi_nhds.mpr fun j => A.lim_stretch ..))
  obtain ⟨w, hw⟩ := sky_diag step (ht.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr hd)))
  let z : A.Rep := ⟨w, tendsto_nhds_unique (A.lim_gap w) hw.snd_nhds.fst_nhds⟩
  refine ⟨z, tendsto_iff_dist_tendsto_zero.mpr (dz.congr fun j => ?_), hw.fst_nhds⟩
  exact tendsto_nhds_unique (tendsto_pi_nhds.mp hw.snd_nhds.snd_nhds j) (A.lim_stretch (x j) z)

instance : CompleteSpace A.Cut := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro y hy
  choose x e using fun j => A.onto (y j)
  obtain rfl : y = A.cls ∘ x := (funext e).symm
  obtain ⟨z, h, -⟩ := A.saturate (fun _ _ => 0) (fun _ => tendsto_const_nhds)
    tendsto_const_nhds hy
  exact ⟨_, h⟩

instance : RankCC A.Cut := RankMetric.rankCC_of_completeSpace _

instance : CompleteLattice A.Cut := Ranked.completeLattice _

instance : CutOK A.Cut where
  rk_bot := A.massLim_bot none

abbrev lens : Lens C where
  K := A.Cut
  norm := A.unit
  ν := A.ν
  bot l := (A.ν_cls l ⊥).trans (A.massLim_bot l)
  mono l := by
    intro _ _ h
    obtain ⟨x, y, e, rfl, rfl⟩ := A.onto_le h
    rw [ν_cls, ν_cls]
    exact A.massLim_mono l e
  valuation l x y := by
    obtain ⟨x, rfl⟩ := A.onto x
    obtain ⟨y, rfl⟩ := A.onto y
    rw [← cls_inf, ← cls_sup, ν_cls, ν_cls, ν_cls, ν_cls]
    exact A.valuation_rep ..
  root x := by
    obtain ⟨x, rfl⟩ := A.onto x
    exact A.ν_cls none x
  balance x := by
    obtain ⟨x, rfl⟩ := A.onto x
    simp only [ν_cls, balance_rep, rk_cls]

variable (f : ∀ n, A.L n → ℝ)

def taste (x : A.Rep) : EReal := limUnder sky fun n => ↑(f n (x.val n))

theorem lim_taste (x : A.Rep) :
    Tendsto (fun n => (f n (x.val n) : EReal)) sky (𝓝 (A.taste f x)) :=
  sky_limit _

theorem closed_tastes :
    IsClosed (Set.range (fun x => (A.cls x, A.taste f x))) := by
  apply IsSeqClosed.isClosed
  intro u a hu h
  choose x e using hu
  obtain rfl : u = fun j => (A.cls (x j), A.taste f (x j)) := (funext e).symm
  obtain ⟨z, d, k⟩ := A.saturate (fun n y => ↑(f n y)) (fun i => A.lim_taste f (x i))
     h.snd_nhds h.fst_nhds.cauchySeq
  exact ⟨z, Prod.ext (tendsto_nhds_unique d h.fst_nhds)
    (tendsto_nhds_unique (A.lim_taste f z) k)⟩

def savor (x : A.Cut) : EReal :=
  sSup {t | (x, t) ∈ Set.range (fun y => (A.cls y, A.taste f y))}

theorem taste_le (y) : A.taste f y ≤ A.savor f (A.cls y) :=
  le_sSup ⟨y, rfl⟩

theorem attain (x) : ∃ y, A.cls y = x ∧ A.taste f y = A.savor f x := by
  have c := (A.closed_tastes f).preimage ((continuous_const (y := x)).prodMk continuous_id)
  obtain ⟨u, rfl⟩ := A.onto x
  obtain ⟨y, e⟩ := c.csSup_mem ⟨A.taste f u, u, rfl⟩ (OrderTop.bddAbove _)
  exact ⟨y, congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem usc : UpperSemicontinuous (A.savor f) := by
  refine upperSemicontinuous_iff_isClosed_preimage.mpr fun b => ?_
  convert isClosedMap_fst_of_compactSpace _ ((A.closed_tastes f).inter
    (isClosed_le (continuous_const (y := b)) continuous_snd)) using 1
  ext x
  constructor
  · intro h
    obtain ⟨y, rfl, e⟩ := A.attain f x
    exact ⟨(_, _), ⟨⟨y, rfl⟩, show b ≤ A.taste f y from e.symm ▸ h⟩, rfl⟩
  · rintro ⟨_, ⟨⟨y, rfl⟩, d⟩, rfl⟩
    exact le_trans d (A.taste_le f y)

theorem closed_scores : IsClosed (Set.range (A.taste f)) := by
  apply IsSeqClosed.isClosed
  intro t a ht h
  choose x e using ht
  let r (n) (w : A.L n) := ((A.F n).gap w, (f n w : EReal))
  have step (k) : Tendsto (fun n => r n ((x k).val n)) sky (𝓝 (0, t k)) := by
    rw [← e]
    exact (A.lim_zero _).prodMk_nhds (A.lim_taste f _)
  obtain ⟨z, d⟩ := sky_diag step (tendsto_const_nhds.prodMk_nhds h)
  exact ⟨⟨z, tendsto_nhds_unique (A.lim_gap z) d.fst_nhds⟩,
    tendsto_nhds_unique (A.lim_taste f _) d.snd_nhds⟩

theorem savor_bounded (b : ∀ x, A.taste f x ≠ ⊤) :
    ∃ k : ℝ, ∀ y, A.savor f y ≤ k := by
  obtain ⟨x, e⟩ := (A.closed_scores f).csSup_mem (Set.range_nonempty _) (OrderTop.bddAbove _)
  obtain ⟨k, hk, -⟩ := EReal.exists_between_coe_real (lt_top_iff_ne_top.mpr (b x))
  rw [e] at hk
  refine ⟨k, fun y => ?_⟩
  obtain ⟨z, -, h⟩ := A.attain f y
  exact h.symm.trans_le ((le_sSup (Set.mem_range_self z)).trans hk.le)

theorem savor_super (b : ∀ x, A.taste f x ≠ ⊤) (h : ∀ n, Supermodular (f n)) :
    Supermodular (A.savor f) := by
  intro u v
  obtain ⟨x, rfl, e⟩ := A.attain f u
  obtain ⟨y, rfl, d⟩ := A.attain f v
  rw [← e, ← d, ← cls_sup, ← cls_inf]
  refine le_trans ?_ (add_le_add (A.taste_le f _) (A.taste_le f _))
  have lim (s t : A.Rep) :
      Tendsto (fun n => ((f n (s.val n):EReal) + f n (t.val n))) sky
        (𝓝 (A.taste f s + A.taste f t)) :=
    (EReal.continuousAt_add (.inl (b s)) (.inr (b t))).tendsto.comp
      ((A.lim_taste f s).prodMk_nhds (A.lim_taste f t))
  refine le_of_tendsto_of_tendsto' (lim ..) (lim ..) fun n => ?_
  rw [← EReal.coe_add, ← EReal.coe_add]
  exact EReal.coe_le_coe (h n ..)

/-- Negative toll on gaps. -/
def tax (n) (x : A.L n) : ℝ := -((A.F n).gap x / δ n)

def charge (x : A.Cut) : EReal := -A.savor A.tax x

theorem tax_nonpos (x) : A.taste A.tax x ≤ 0 :=
  le_of_tendsto' (A.lim_taste ..) (fun n => EReal.coe_nonpos.mpr
    (neg_nonpos.mpr (div_nonneg ((A.bal n).gap_nonneg _) (δpos n).le)))

theorem charge_nonneg (x) : 0 ≤ A.charge x := by
  obtain ⟨y, -, h⟩ := A.attain A.tax x
  rw [charge, ← h]
  exact EReal.neg_nonneg.mpr (A.tax_nonpos y)

end Weather
end OAI.Optimization.Langlands.Thermal
