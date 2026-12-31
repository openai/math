module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.EtchBend

/-!
# Rapid approximation and passage to limits
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open MeasureTheory.Langlands

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

open _root_.MeasureTheory Filter Topology

def Rapid (u : ℕ → L.Cut X i) (x : L.Cut X i) : Prop :=
  Summable (fun n => dist (L.facet .low (u n)) (L.facet .low x))

open Arith.Bundle.Panel

variable (x y : L.Cut X i)

theorem integral_spread :
    AddsTo c.sky.κ (fun z => L.base.occ (x ⊔ y) z - L.base.occ (x ⊓ y) z)
      (dist (L.facet .low x) (L.facet .low y)) := by
  have k (w : L.Cut X i) :
      AddsTo c.sky.κ (L.base.occ w) (L.facet .low w).colen := by
    rw [colen_facet]
    exact .of_integrable (L.base.occ w).integrable
  have h := (k (x ⊔ y)).sub (k (x ⊓ y))
  rw [facet_sup,facet_inf,colen,colen,sub_sub_sub_cancel_left] at h
  rwa [dist_eq_rdist,rdist_eq]

theorem dist_pushed (f : Port i j) :
    dist (L.facet .low ((L.base.slot X).push f x)) (L.facet .low ((L.base.slot X).push f y)) =
      dist (L.facet .low x) (L.facet .low y) := by
  rw [← (L.integral_spread ((L.base.slot X).push f x) _).eq, ← (L.integral_spread x y).eq,
    ← Rack.push_sup, ← Rack.push_inf]
  refine integral_congr_ae ?_
  filter_upwards [L.law.occ_push f (x ⊔ y),L.law.occ_push f (x ⊓ y)] with z a b
  rw [a,b]

-- Same argument as ae_summable in PoolComplete
omit [Kit] in
private theorem ae_vanish {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {f : ℕ → Z → ℝ} {a : ℕ → ℝ} (ha : Summable a)
    (h : ∀ n, AddsTo μ (f n) (a n)) (hn : ∀ n, 0 ≤ᵐ[μ] f n) :
    ∀ᵐ z ∂μ, Tendsto (fun n => f n z) atTop (𝓝 0) := by
  have m (n) : AEMeasurable (fun z => ENNReal.ofReal (f n z)) μ :=
    (h n).integrable.aemeasurable.ennreal_ofReal
  have nn (n) : 0 ≤ a n := (h n).eq ▸ integral_nonneg_of_ae (hn n)
  have g : ∫⁻ z, ∑' n, ENNReal.ofReal (f n z) ∂μ ≠ ⊤ := by
    rw [lintegral_tsum m]
    simp_rw [← fun n => ofReal_integral_eq_lintegral_ofReal (h n).integrable (hn n),
      (h _).eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg nn ha]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum m) g, ae_all_iff.mpr hn] with z hz he
  have u := (ENNReal.summable_toReal hz.ne).tendsto_atTop_zero
  simpa only [ENNReal.toReal_ofReal (show 0 ≤ f _ z from he _)] using u

variable {L x y} {u v : ℕ → L.Cut X i}

theorem Rapid.inf (h : L.Rapid u x) (k : L.Rapid v y) :
    L.Rapid (fun n => u n ⊓ v n) (x ⊓ y) := by
  refine (Summable.add h k).of_nonneg_of_le (fun _ => dist_nonneg) ?_
  intro n
  rw [facet_inf,facet_inf]
  exact le_trans (le_add_of_nonneg_right dist_nonneg) (dist_sup_add_dist_inf ..)

theorem Rapid.push (h : L.Rapid u x) (f : Port i j) :
    L.Rapid (fun n => (L.base.slot X).push f (u n)) ((L.base.slot X).push f x) := by
  simp only [Rapid,dist_pushed]
  exact h

theorem Rapid.const (x : L.Cut X i) : L.Rapid (fun _ => x) x := by simp [Rapid]

theorem Rapid.occ (h : L.Rapid u x) :
    ∀ᵐ z ∂c.sky.κ, Tendsto (fun n => L.base.occ (u n) z) atTop (𝓝 (L.base.occ x z)) := by
  let e (n : ℕ) z := L.base.occ (u n ⊔ x) z - L.base.occ (u n ⊓ x) z
  have spread (n : ℕ) :
      ∀ᵐ z ∂c.sky.κ, dist (L.base.occ (u n) z) (L.base.occ x z) ≤ e n z := by
    filter_upwards [L.law.occ_mono (show u n ≤ u n ⊔ x from le_sup_left),
      L.law.occ_mono (show x ≤ u n ⊔ x from le_sup_right),
      L.law.occ_mono (show u n ⊓ x ≤ u n from inf_le_left),
      L.law.occ_mono (show u n ⊓ x ≤ x from inf_le_right)] with z a b d k
    rw [Real.dist_eq,abs_sub_le_iff]
    exact ⟨sub_le_sub a k, sub_le_sub b d⟩
  have nn (n) : 0 ≤ᵐ[c.sky.κ] e n :=
    (spread n).mono fun _ k => dist_nonneg.trans k
  filter_upwards [ae_all_iff.mpr spread,ae_vanish h (fun n => L.integral_spread (u n) x) nn]
    with z s l
  exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) s l)

def Draft (L : Loom c A b) (x : L.Cut X i) : Prop :=
  ∃ m : Mot T b i, Permitted c.q (board c) m ∧ L.pen.pan m = L.facet .low x

theorem draft_near (x : L.Cut X i) {ε : ℝ} (he : 0 < ε) :
    ∃ y : L.Cut X i, L.Draft y ∧ dist (L.facet .low y) (L.facet .low x) ≤ ε := by
  obtain ⟨a,hp,hpair,lt,_⟩ := (L.pair .low x).approx
  obtain ⟨n,hn⟩ := (lt.eventually (Metric.ball_mem_nhds _ he)).exists
  obtain ⟨y,hy,_⟩ := L.has_pair (X := X) (hpair n)
  refine ⟨y,⟨a n,hp n,hy.symm⟩,?_⟩
  rw [hy]
  exact (Metric.mem_ball.mp hn).le

theorem rapid_draft (x : L.Cut X i) :
    ∃ u, L.Rapid u x ∧ ∀ n, L.Draft (u n) := by
  choose u d hu using fun n : ℕ => draft_near x (by positivity : 0 < (1/2 : ℝ)^n)
  exact ⟨u,(summable_geometric_of_lt_one (by norm_num) (by norm_num)).of_nonneg_of_le
    (fun _ => dist_nonneg) hu,d⟩

variable [Bend]

theorem Draft.bent {y : L.Cut X j} (h : L.Draft x) (k : L.Draft y) :
    L.Bent x y := by
  obtain ⟨m,pm,xm⟩ := h
  obtain ⟨n,pn,yn⟩ := k
  let D := inflate c.q X.thick ⊔ (m.extent ⊔ n.extent)
  have d : Native c.q D := (native _ _).sup (pm.extent.sup pn.extent)
  intro Y f le
  exact Etch.bent
    ⟨pm,xm,d,le_sup_left,le_trans le_sup_left le_sup_right⟩
    ⟨pn,yn,d,le_sup_left,le_trans le_sup_right le_sup_right⟩ f le

variable (L)

theorem bent (x : L.Cut X i) (y : L.Cut X j) : L.Bent x y := by
  intro Y f le
  obtain ⟨a,r,da⟩ := rapid_draft x
  obtain ⟨d,s,dd⟩ := rapid_draft y
  filter_upwards [r.occ,s.occ,
    ((r.push (.left i j)).inf (s.push (.right i j))).occ,
    (r.inf (.const (L.base.half X))).occ,
    (r.inf (.const (L.base.into f ⊤))).occ,
    ae_all_iff.mpr (fun n => (da n).bent (dd n) f le)] with _ l m p b t c
  exact Crook.limit c l m p b t

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
