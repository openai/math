module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Mill.Energy
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceCap
public import OAI.NumberTheory.Langlands.EN.EmitterCore
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.Solar.SolarJ
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.EN.World.SplitCost
import OAI.NumberTheory.Langlands.EN.WorldCost
import OAI.NumberTheory.Langlands.CapMetric
import OAI.NumberTheory.Langlands.EN.Em.Lattice
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.ProfileDense

/-! # Mixture by world minimization -/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Mill

open Langlands

open Langlands.EN MT _root_.Filter Langlands.Lab
open scoped Topology

variable (M : Mill) {X : L}

private abbrev mass := ∑ i : M.specs.ι, M.specs.w i
private lemma inv_ok : 0 ≤ M.mass⁻¹ := inv_nonneg.mpr M.pos.le

private def ave (f : M.specs.ι → ℝ) :=
  M.mass⁻¹ * ∑ i, M.specs.w i * f i

private lemma ave_mono {f g} (h : ∀ i, f i ≤ g i) : M.ave f ≤ M.ave g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (M.valid.nonneg i)) M.inv_ok

private lemma ave_const (t : ℝ) : M.ave (fun _ => t) = t := by
  rw [ave, ← Finset.sum_mul, ← mul_assoc, inv_mul_cancel₀ (by exact M.pos.ne'), one_mul]

private lemma ave_le {f t} (h : ∀ i, f i ≤ t) : M.ave f ≤ t :=
  (M.ave_mono h).trans_eq (M.ave_const _)

private lemma ave_eq {f t} (h : ∀ i, f i = t) : M.ave f = t :=
  (congrArg M.ave (funext h)).trans (M.ave_const _)

private lemma ave_add_mul (f g) (a : ℝ) :
    M.ave (fun i => f i + a*g i) = M.ave f + a*M.ave g := by
  unfold ave
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  rw [mul_left_comm a]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _


private lemma ave_sq {f t} (ht : 0 ≤ t) (h : t ≤ M.ave f) :
    t^2 ≤ M.ave (fun i => f i ^ 2) := by
  have e : M.ave (fun i => -(t^2)+(2*t)*f i) ≤ M.ave (fun i => f i ^ 2) :=
    M.ave_mono (fun i => by linarith only [sq_nonneg (f i - t)])
  apply le_trans _ e
  rw [ave_add_mul, ave_const]
  linarith only [mul_le_mul_of_nonneg_left h ht]

private abbrev ray := M.Z.cool.comp (M.D.W.sun M.a)
private abbrev parcel (X) := M.D.W.Refs M.specs X
private def route (x : M.parcel X) : State M.Z.geo X :=
  M.ray (dilate M.mass⁻¹ (M.D.W.minimizer M.specs x))

private lemma route_lon (x : M.parcel X) :
    lon (M.route x) = M.ave (fun i => lon (x i)) := by
  rw [route, Solar.lon_map, lon_dilate _ M.inv_ok, M.D.W.lon_minimizer M.valid, ave]

private lemma route_norm (x : M.parcel X) :
    dist (M.route x) 0 ≤ M.ave (fun i => dist (x i) 0) := by
  rw [route, Solar.norm, dist_dilate_zero _ M.inv_ok, ave]
  apply mul_le_mul_of_nonneg_left _ M.inv_ok
  simpa only [World.minimizer_zero] using
    (M.D.W.dist_minimizer_le M.valid x (fun _ => 0))


private lemma route_cost (x : M.parcel X) {P : ℝ} (h : ∀ i, cost M.δ (x i) ≤ P) :
    cost M.δ (M.route x) ≤ P := by
  apply le_trans _ (M.ave_le h)
  unfold cost
  rw [route_lon, ave_add_mul]
  gcongr
  · exact M.nonneg
  · exact M.ave_sq dist_nonneg (M.route_norm x)

private lemma route_disp (x : M.parcel X) (A : AL) (f : Map X A.lab)
    (y : M.parcel A.lab) {r : ℝ} (h : ∀ i, disp A f (x i) (y i) ≤ r) :
    disp A f (M.route x) (M.route y) ≤ r := by
  apply (M.ray.disp_le ..).trans
  apply le_trans _ (M.ave_le h)
  rw [disp_dilate _ _ _ _ M.inv_ok, ave]
  exact mul_le_mul_of_nonneg_left (M.D.W.disp_minimizer M.valid A f x y) M.inv_ok

private lemma route_tensor {Y} (x : M.parcel X) (y : M.parcel Y) :
    M.route (fun i => x i ⊗ₑ y i) = M.route x ⊗ₑ M.route y := by
  rw [route, M.D.W.minimizer_tens M.valid x y, dilate_tens, Solar.map_tens]
  rfl

private lemma route_limit {x : ℕ → M.parcel X} {y}
    (h : ∀ i, Tendsto (fun n => x n i) atTop (𝓝 (y i))) :
    Tendsto (fun n => M.route (x n)) atTop (𝓝 (M.route y)) :=
  ((M.ray.continuous _).tendsto _).comp (tendsto_const_nhds.dilate
    (M.D.W.tendsto_minimizer M.valid h))

private lemma route_test (g : State M.D.W.gen X) (x : M.parcel X)
    {E J : ℝ} (budget : M.D.W.height g ≤ E)
    (test : ∀ i, J ≤ (M.D.W.sunAt (M.specs.site i)).J g (x i))
    (s : ℝ) (hs : 0 ≤ s) :
    s*(J - E/M.mass) ≤ pairing (M.route x) (M.ray (dilate s g)) := by
  apply le_trans _ (M.ray.pairing_le ..)
  rw [pairing_comm, pairing_dilate _ _ hs, pairing_dilate_right _ _ M.inv_ok]
  apply mul_le_mul_of_nonneg_left _ hs
  have h := (M.D.W.isHN M.valid x).support g
  rw [World.cost_def] at h
  replace h := h.trans (EReal.sub_le_sub budget le_rfl)
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff] at h
  rw [div_eq_inv_mul]
  apply le_trans (sub_le_sub ((M.ave_const J).symm.trans_le (M.ave_mono test)) le_rfl)
  rw [ave, ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ M.inv_ok
  exact neg_le_neg_iff.mp (by simpa only [neg_sub] using h)

private lemma route_beam (g : State M.D.W.gen X) (x : M.parcel X)
    (E J : ℝ) (budget : M.D.W.height g ≤ E)
    (test : ∀ i (s : ℝ), 0 ≤ s →
      s*J ≤ pairing (x i) (M.D.W.sunAt (M.specs.site i) (dilate s g)))
    (s : ℝ) (hs : 0 ≤ s) :
    s*(J - E/M.mass) ≤ pairing (M.route x) (M.ray (dilate s g)) := by
  refine M.route_test g x budget (fun i => ?_) s hs
  apply ge_of_tendsto ((M.D.W.sunAt _).tendsto_J ..)
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [le_div_iff₀' ht, pairing_comm]
  exact test i t ht.le


private lemma route_at (g : State M.D.W.gen X) (hg : M.D.W.height g = 0)
    (x : M.parcel X)
    (hx : ∀ i, x i = M.D.W.sunAt (M.specs.site i) g) :
    M.route x = M.ray g := by
  have n : dist (M.route x) 0 ≤ dist g 0 :=
    (M.route_norm x).trans_eq (M.ave_eq fun i => by rw [hx, Solar.norm])
  have h := M.route_test g x (E := 0) (J := dist g 0 ^ 2)
    (by rw [hg, EReal.coe_zero]) (fun i => by rw [hx, Solar.J_map_self]) 1 zero_le_one
  rw [zero_div, sub_zero, one_mul, one_dilate] at h
  have k : dist (M.route x) (M.ray g) ^ 2 ≤ 0 := by
    rw [dist_sq_eq, Solar.norm]
    linarith only [h, pow_le_pow_left₀ dist_nonneg n 2]
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (k.antisymm (sq_nonneg _)))

private lemma route_emits {A : AL} (x y : M.parcel A.lab)
    (h : ∀ i, Emits A (x i) (y i)) :
    Emits A (M.route x) (M.route y) :=
  disp_eq_zero.mp ((M.route_disp x A (.id _) y
    (fun i => (h i).disp_zero.le)).antisymm dist_nonneg)

private lemma route_capped {A : AL} (x : M.parcel A.lab)
    (h : ∀ i, Capped A (x i)) :
    Capped A (M.route x) :=
  ((M.D.W.capped_minimizer M.valid A x h).dilate _).solar _

open _root_.MeasureTheory Analysis.Langlands.Square

open Bank.OK

private lemma tone (B : Bank) [B.OK] (A : AL)
    {p q} (hp : Reg p) (hq : Reg q) (h : p ≤ q) :
    B.shade A p ≤ B.shade A q :=
  shade_mono A hp hq (Eventually.of_forall h)

private lemma inf_shade (B : Bank) [B.OK] [ShadeJoinAPI B] [EmCore B.geo]
    (A : AL) {p q} (hp : Reg p) (hq : Reg q) :
    B.shade A (p ⊓ q) = B.shade A p ⊓ B.shade A q := by
  have hi := hp.inf hq
  have hs := hp.sup hq
  have e : B.shade A p ⊔ B.shade A q = B.shade A (p ⊔ q) :=
    le_antisymm (sup_le (tone B A hp hs le_sup_left) (tone B A hq hs le_sup_right))
      (ShadeJoinAPI.least hp hq le_sup_left le_sup_right)
  apply eq_of_le_of_rk_ge
  · exact le_inf (tone B A hi hp inf_le_left) (tone B A hi hq inf_le_right)
  suffices rk (B.shade A p ⊔ B.shade A q) + rk (B.shade A (p ⊓ q)) =
      rk (B.shade A p) + rk (B.shade A q) from
    (add_left_cancel ((Ranked.rk_sup_add_rk_inf ..).trans this.symm)).le
  rw [e]
  simp only [Em.rk_eq]
  rw [lon_shade A hs, lon_shade A hi, lon_shade A hp, lon_shade A hq, ← mul_add, ← mul_add,
    ← integral_add (hs.integrable le_top) (hi.integrable le_top),
    ← integral_add (hp.integrable le_top) (hq.integrable le_top)]
  simp [max_add_min]


private abbrev targetBank (i : M.specs.ι) := makeBank (M.ct i)
private abbrev home := makeBank M.ca
private abbrev port := zoomBank M.home M.Z

private abbrev shades (A : AL) (p : Profile) : M.parcel A.lab :=
  fun i => ((M.targetBank i).shade A p).state

private def out (A : AL) (p : Profile) : Em M.port.geo A where
  state := M.route (M.shades A p)
  capped := M.route_capped _ (fun i => ((M.targetBank i).shade A p).capped)
  emits := M.route_emits _ _ (fun i => ((M.targetBank i).shade A p).emits)

variable [InputAPI]

private lemma out_mono (A : AL) {p q} (hp : Reg p) (hq : Reg q) (h : p ≤ q) :
    M.out A p ≤ M.out A q :=
  M.route_emits (M.shades A q) (M.shades A p) fun i => tone (M.targetBank i) A hp hq h

private lemma out_tap (A : AL) {p} (hp : IsTap p) :
    (M.out A p).state = (M.port.shade A p).state := by
  obtain ⟨g,hg,val⟩ := M.paid.lens A.lab hp
  have e v hv :
      ((makeBank (M.D.input v hv)).shade A p).state = (M.D.W.sun v) g := by
    have k := val v hv zero_le_one
    rw [one_dilate, one_smul] at k
    exact (shade_lens _ A hp).trans k.symm
  apply (M.route_at g hg (M.shades A p) (fun i => e _ _)).trans
  apply Eq.trans _ (InputAPI.zoom_shade M.home M.Z A hp.reg).symm
  exact (congrArg (fun x => M.Z.cool x) (e _ M.ha)).symm

private lemma out_reg [ShadeJoinAPI M.port] [EmCore M.port.geo]
    (A : AL) {p} (hp : Reg p) : M.out A p = M.port.shade A p := by
  have : M.port.OK := InputAPI.zoom_ok M.home M.Z
  refine reg_induction (fun q => M.out A q = M.port.shade A q) ?_ ?_ ?_ hp
  · exact fun _ h => Em.ext (M.out_tap A h)
  · intro u v hu hv eu ev
    have hi := hu.inf hv
    apply eq_of_le_of_rk_ge
    · rw [inf_shade _ A hu hv, ← eu, ← ev]
      exact le_inf (M.out_mono A hi hu inf_le_left) (M.out_mono A hi hv inf_le_right)
    rw [Em.rk_eq, Em.rk_eq, lon_shade A hi]
    exact ((M.route_lon (M.shades A _)).trans (M.ave_eq
      (fun i => lon_shade (B := M.targetBank i) A hi))).symm.le
  · intro u v hu hv h ih
    apply Em.ext
    have k : Tendsto (fun n => (M.out A (v n)).state) atTop (𝓝 (M.out A u).state) :=
      M.route_limit (x := fun n => M.shades A (v n)) (y := M.shades A u)
        (fun i => (M.targetBank i).tendsto_shade A hu hv h)
    simp_rw [ih] at k
    exact tendsto_nhds_unique k (M.port.tendsto_shade A hu hv h)


public theorem mixture [ShadeJoinAPI M.net.dst] [EmCore M.net.dst.geo] : M.Mixture where
  disp_le x A f y _ h := M.route_disp x A f y h
  cost_le x _ h := M.route_cost x h
  shade A _ hp := by
    have : ShadeJoinAPI M.port := ‹ShadeJoinAPI M.net.dst›
    have : EmCore M.port.geo := ‹EmCore M.net.dst.geo›
    exact congrArg Em.state (M.out_reg A hp)
  tensor x y := M.route_tensor x y
  beam_test g x E J budget test s hs := M.route_beam g x E J budget test s hs

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Mill
