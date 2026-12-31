module

public import OAI.NumberTheory.Langlands.Profile.Mass
public import OAI.NumberTheory.Langlands.ProfileFiber
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Cross
public import OAI.NumberTheory.Langlands.FundamentalCurve.Rect

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.Profile.ConvDense
import OAI.NumberTheory.Langlands.Profile.Trim

/-!
# Roof for prior removal

Split up the prior into finitely many sectors, with a pilot covering each
(near pointwise true heights in the integral at χ). Here we arrange
also the margins to allow a common probe, a tiny neighborhood-like bar.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections TimeGroup Set Filter
open scoped _root_.Topology

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [T2Space X] [MulAction (TimeGroup G) X] [ContinuousSMul (TimeGroup G) X]

structure Fan (χ : X) (G : Type) where
  n : ℕ
  cell : X → Fin n
  meas (i) : MeasurableSet {x | cell x = i}

variable {χ : X}

namespace Fan

def part (d : Fan χ G) (i : Fin d.n) (P : Profile G) :=
  P.restrict ((d.meas i).preimage
    (show Measurable (fun z : TimeGroup G => z • χ) by fun_prop))

end Fan

structure Roof (χ : X) (r : ℝ) (p : Nat.Primes) (H : Profile G) (δ : ℝ)
    extends Fan χ G where
  Q : Profile G
  F : Profile G
  probe : Profile G
  box : Box r
  pilot : Fin n → Profile G
  s : Fin n → NNReal
  Q_mass : Q.mass = H.mass
  le : F ≤ H
  close : H.mass - F.mass ≤ δ
  mass_pos : 0 < probe.mass
  under : probe ≤ box.profile
  bound (i x) : (pilot i).fiber χ x ≤ s i
  cost (x) : box.upperDepth p (s (cell x)) ≤ Q.fiber χ x + 3 * δ
  rect (i) : SecondRect (toFan.part i F) probe (pilot i)

namespace Fan
variable (d : Fan χ G) (i : Fin d.n) (P : Profile G)

section
omit [IsTopologicalGroup G] [CompactSpace G] [T2Space X]
lemma apply (z : TimeGroup G) :
    d.part i P z = if d.cell (z • χ) = i then P z else 0 := by
  rw [part, Profile.coe_restrict]
  split
  · exact indicator_of_mem (by assumption) _
  · exact indicator_of_notMem (by assumption) _

lemma le : d.part i P ≤ P := fun z => by
  rw [apply]; split
  · exact le_rfl
  · exact P.nonneg _

lemma mono : Monotone (d.part i) := fun _ _ h z => by
  rw [apply, apply]
  split
  · exact h _
  · exact le_rfl

lemma le_add (R : Profile G) : d.part i (P + R) ≤ d.part i P + R := fun z => by
  rw [apply, Profile.add_apply, Profile.add_apply, apply]
  split
  · exact le_rfl
  · exact add_nonneg le_rfl (R.nonneg _)

def root : Fin d.n := d.cell χ

lemma sup : Finset.univ.sup (fun j => d.part j P) = P := by
  refine le_antisymm (Finset.sup_le fun j _ => d.le j P) ?_
  intro z
  have h := Finset.le_sup (f := fun j => d.part j P) (Finset.mem_univ (d.cell (z • χ))) z
  rwa [apply, ite_eq_left rfl] at h

end

omit [T2Space X] in
lemma sum_mass : ∑ j, (d.part j P).mass = P.mass := by
  rw [← Profile.mass_sum]
  congr 1
  ext z
  rw [Profile.sum_apply]
  simp [apply]

lemma fiber [T2Space G] [SecondCountableTopology G] (x) :
    (d.part (d.cell x) P).fiber χ x = P.fiber χ x := by
  rw [part, Profile.fiber_restrict _ _ (d.meas _), indicator_of_mem]
  exact rfl

end Fan

namespace Roof
variable [T2Space G] [SecondCountableTopology G] {r δ : ℝ}

omit [T2Space G] in
private theorem approximate (H : Profile G) (hd : 0 < δ) :
    ∃ Q F : Profile G, ∃ η > (0 : ℝ),
      Continuous Q ∧ Q.mass = H.mass ∧ F ≤ H ∧ H.mass - F.mass ≤ δ ∧
      ∀ z, 0 < F z → F z + η ≤ Q z := by
  obtain ⟨e, hm, _, _, _, hc, _⟩ := Profile.exists_approx_identity (G := G)
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp (hc H) δ hd).exists
  let Q := (e n).convolve H
  have tend : Tendsto Q.trim (𝓝[>] 0) (𝓝 Q) := by
    apply Profile.tendsto_of_dominated Q _ (Eventually.of_forall Q.trim_le)
    apply Eventually.of_forall
    intro z
    simp only [Profile.trim_apply]
    have t : Continuous (fun r => max (Q z - max r 0) 0) := by fun_prop
    simpa [ContinuousWithinAt, Q.nonneg] using t.continuousWithinAt (x := 0) (s := Ioi 0)
  obtain ⟨η, he, hη⟩ := ((tend.eventually (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball.mpr hn))).and self_mem_nhdsWithin).exists
  change dist (Q.trim η) H < δ at he
  refine ⟨Q, Q.trim η ⊓ H, η, hη, Profile.continuous_convolve ..,
    by simp [Q, hm], inf_le_right, ?_, ?_⟩
  · rw [← Profile.dist_of_le inf_le_right]
    simpa using (Profile.dist_inf_le _ _ H).trans he.le
  · intro z hz
    have h : _ ≤ _ := min_le_left (Q.trim η z) (H z)
    exact (add_le_add h le_rfl).trans (Q.trim_pos (hz.trans_le h))

private theorem fan (χ : X) (Q : Profile G) (hd : 0 < δ) :
    ∃ d : Fan χ G, ∃ s : Fin d.n → NNReal, ∀ x,
      Q.fiber χ x + δ ≤ s (d.cell x) ∧ s (d.cell x) ≤ Q.fiber χ x + 2*δ := by
  obtain ⟨C, h⟩ := Q.fiber_bdd χ
  obtain ⟨n, hn⟩ := exists_nat_gt (C / δ)
  let f x := Q.fiber χ x / δ
  have nn x : 0 ≤ f x := div_nonneg (Q.fiber_nonneg ..) hd.le
  have lt x : ⌊f x⌋₊ < n :=
    (Nat.floor_lt (nn x)).mpr ((div_le_div_of_nonneg_right
      ((le_abs_self _).trans (h x)) hd.le).trans_lt hn)
  let c x : Fin n := ⟨_, lt x⟩
  have m (i : Fin n) : MeasurableSet {x | c x = i} := by
    have e : {x | c x = i} = f ⁻¹' Ico i.val (i.val + 1 : ℝ) := by
      ext x
      exact Fin.ext_iff.trans (Nat.floor_eq_iff (nn x))
    rw [e]
    exact measurableSet_Ico.preimage ((Q.fiber_measurable χ).div_const _)
  refine ⟨⟨n, c, m⟩, fun i => ⟨(i.val + 2)*δ, by positivity⟩, fun x => ?_⟩
  change _ ≤ (⌊f x⌋₊ + 2)*δ ∧ (⌊f x⌋₊ + 2)*δ ≤ _
  have l := (le_div_iff₀ hd).mp (Nat.floor_le (nn x))
  have u := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (f x))
  constructor <;> linarith only [l,u]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem margin (χ : X) (Q F : Profile G) (c : Continuous Q)
    {η} (he : 0 < η) (hd : 0 < δ) :
    ∀ᶠ z in 𝓝 (1 : TimeGroup G), ∀ x, 0 < F x →
      Q x - η/2 ≤ Q (z*x) ∧ Q.fiber χ ((z*x) • χ) ≤ Q.fiber χ (x • χ) + δ := by
  let h (x : TimeGroup G) := Q.fiber χ (x • χ)
  have hc : Continuous h := Q.fiber_smul_continuous χ c
  have o : IsOpen {p : TimeGroup G × TimeGroup G |
      Q p.2 - η/2 < Q (p.1*p.2) ∧ h (p.1*p.2) < h p.2 + δ} :=
    by rw [ofPred_and]; apply IsOpen.inter <;> apply isOpen_lt <;> fun_prop
  obtain ⟨U,V,u,_,i,j,k⟩ := generalized_tube_lemma (isCompact_singleton (x := 1))
    F.hasCompactSupport o (by rintro ⟨_,x⟩ ⟨rfl,_⟩; simpa using And.intro he hd)
  filter_upwards [u.mem_nhds (i rfl)] with z hz x hx
  have hv := k (mk_mem_prod hz (j (subset_tsupport _ hx.ne')))
  exact ⟨hv.1.le, hv.2.le⟩

open _root_.MeasureTheory

omit [T2Space G] [SecondCountableTopology G] in
private theorem get_probe (p : Nat.Primes) {ι : Type} [Finite ι]
    (s : ι → NNReal) {U : Set (TimeGroup G)} (hu : U ∈ 𝓝 1)
    (hr : 0 < r) (hd : 0 < δ) {η : ℝ} (he : 0 < η) :
    ∃ (b : Box r) (P : Profile G), 0 < P.mass ∧ P ≤ b.profile ∧
      (∀ z, 0 < P z → z ∈ U ∧ 1 ≤ z.scale ∧ P z ≤ η) ∧
      ∀ i, b.upperDepth p (s i) ≤ s i + δ := by
  obtain ⟨T,ht,R,hR,h⟩ := mem_nhds_prod_iff.mp hu
  change T ∈ 𝓝 (0 : ℝ) at ht
  obtain ⟨V,v,o,one⟩ := mem_nhds_iff.mp hR
  obtain ⟨c,cpos,ct⟩ := Metric.mem_nhds_iff.mp ht
  have ev : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ i,
      ((s i : ℝ) + a * logPrime p)*Real.exp a < s i + δ := by
    rw [eventually_all]
    intro i
    have cont : Continuous (fun a => ((s i : ℝ) + a * logPrime p)*Real.exp a) := by fun_prop
    exact cont.continuousWithinAt.eventually (gt_mem_nhds (by simpa))
  have ev' : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < min (min r η) c :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min (lt_min hr he) cpos))
  obtain ⟨a,⟨ka,apos⟩,lt⟩ := ((ev.and self_mem_nhdsWithin).and ev').exists
  obtain ⟨l,lc⟩ := lt_min_iff.mp lt
  obtain ⟨lr,le⟩ := lt_min_iff.mp l
  let b : Box r := ⟨⟨0,a,apos,by simpa using lr.le⟩,a,apos⟩
  refine ⟨b, b.bar o.measurableSet, ?_, Box.bar_le_profile _, ?_, fun i => (ka i).le⟩
  · rw [Box.mass_bar]
    exact mul_pos b.mass_pos (ENNReal.toReal_pos (o.measure_pos _ ⟨_,one⟩).ne'
      (measure_ne_top _ _))
  · intro z hz
    have m := (b.bar_pos_iff _).mp hz
    obtain ⟨zl,zu⟩ : z.1.toAdd ∈ Ioc 0 a := m.1
    rw [b.bar_mem _ m]
    have zt : z.1.toAdd ∈ Metric.ball 0 c := by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos zl]
      exact zu.trans_lt lc
    exact ⟨h ⟨ct zt,v m.2⟩, Real.one_le_exp zl.le, le.le⟩

theorem create (χ : X) (hr : 0 < r) (p : Nat.Primes) (H : Profile G) (hd : 0 < δ) :
    Nonempty (Roof χ r p H δ) := by
  obtain ⟨Q,F,η,he,c,m,l,gap,hF⟩ := approximate H hd
  obtain ⟨d,s,k⟩ := fan χ Q hd
  obtain ⟨b,P,pos,under,supp,bound⟩ := get_probe p s (margin χ Q F c he hd) hr hd (half_pos he)
  have meas i := measurableSet_le (Q.fiber_measurable χ)
    (measurable_const (a := (s i : ℝ)))
  have meas' i := (meas i).preimage (show Measurable (fun z : TimeGroup G => z • χ) by fun_prop)
  refine ⟨⟨d,Q,F,P,b,fun i => Q.restrict (meas' i),s,m,l,gap,pos,under,?_,?_,?_⟩⟩
  · intro i x
    rw [Profile.fiber_restrict _ _ (meas i)]
    exact indicator_apply_le' (fun h => h) (fun _ => (s i).coe_nonneg)
  · intro x
    exact (bound _).trans (by linarith only [(k x).2])
  · intro i z x hx hz
    rw [d.apply] at hx ⊢
    split at hx
    · rename_i e
      rw [ite_eq_left e]
      subst i
      obtain ⟨mz,one,tiny⟩ := supp z hz
      obtain ⟨near,fiber⟩ := mz x hx
      rw [Profile.coe_restrict, indicator_of_mem]
      · linarith only [near,hF x hx,tiny,div_le_self hx.le one]
      · exact fiber.trans (k _).1
    · exact (lt_irrefl _ hx).elim

end Roof
end OAI.NumberTheory.Langlands.FundamentalCurve
