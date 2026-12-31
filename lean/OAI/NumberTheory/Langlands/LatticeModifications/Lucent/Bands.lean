module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Spot
import OAI.NumberTheory.Langlands.LatticeModifications.SimplexVolume

/-!
# The mark lemma
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open CategoryTheory.Langlands

open Filter Set
open scoped Topology


open Crystal
universe u
variable {I : Type u} {U : UFrame I} {J : Type} {V : UFrame J}
  {P : Depot J} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}]
  {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {F : Type} [Preorder F] [Zero F]

open Sky MeasureTheory
variable {o : Venue K} {f : Flight o} {A B : ℝ}

local notation "P₀" => P.outer I
local notation "v₀" => v.outer V
local notation "P₁" => deck (P.outer I)
local notation "v₁" => high (v.outer V)
variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, Subsingleton (Eval (C i))]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
variable [(V.prod U).CI]
variable {X Y Z : Estate C V P v K F}

namespace Spot
variable (x : Spot o X B) (f : Flight o)

/-- Small endpoint in the receiving jet flag feeds a half-space packet. -/
lemma fan (b : ℝ) {t k : ℝ} (ht : 0 < t) (hk : 0 < k) {H} (hh : t*b ≤ H) :
    (x.spectrum f).plane (k • t • o.z) (k * (t*b) - 1) ≤
      (x.screen f).lo ⊔ x.see (x.flag.cut b H) := by
  rw [lo, plane, plane, see, lift, lift, lift, ← rise_sup]
  apply rise_mono
  filter_upwards [(x.stand f).feasible (k • t • o.z),
    e.slim.eventually (ge_mem_nhds (one_div_pos.mpr hk)),
    (f.b_small B).eventually (ge_mem_nhds (one_div_pos.mpr hk))] with i hi he hb
  rw [raw_const, mul_zero, add_zero]
  let h := e.η i * k
  have hp : 0 ≤ h := mul_nonneg (e.pos _).le hk.le
  have hu : 0 ≤ 1-h := sub_nonneg.mpr ((le_div_iff₀ hk).mp he)
  have hy : f.y i ∈ wing K := o.valid.toWing (f.mem _)
  have eq : 1-h+h = 1 := sub_add_cancel ..
  have mem := o.valid.convex_wing hy (o.ray ht) hu hp eq
  have le : (1-h) • f.y i + h • t • o.z ≤ f.y i + e.η i • k • t • o.z := by
    rw [← smul_assoc (e.η i) k, smul_eq_mul]
    exact add_le_add (fun j => mul_le_of_le_one_left (hy.2 j).le (sub_le_self _ hp)) le_rfl
  have hg : f.b B i + e.η i * (k * (t*b) - 1) ≤ (1-h) * f.b B i + h * (t*b) := by
    dsimp [h]
    linarith [mul_le_mul_of_nonneg_left ((le_div_iff₀ hk).mp hb) (e.pos i).le]
  exact (x.lines.anti mem hi le _).trans ((x.lines.mono mem hg).trans
    ((x.lines.chord hy (o.ray ht) _ _ hu hp eq).trans
      (sup_le_sup le_rfl ((x.fits ht).trans (x.flag.mono_cut le_rfl hh)))))

lemma catches {b b' H} (hb : b' < b) (hh : 0 < H) :
    (x.spectrum f).mask (simplex o.z b') ≤ x.image f (x.flag.cut b H) := by
  obtain ⟨t, ht, ht'⟩ : ∃ t : ℝ, 0 < t ∧ t*b ≤ H := by
    refine ⟨H / (max b 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) hh.le

  let k := 2 / (t * (b - b'))
  have hk : 0 < k := div_pos (by norm_num) (mul_pos ht (sub_pos.mpr hb))
  refine le_inf (le_trans ?_ (sup_le le_sup_left (x.fan f b ht hk ht'))) ?_
  · rw [lo, (x.spectrum f).le_iff ((x.spectrum f).read_mask (measurableSet_simplex ..))
      ((x.spectrum f).sup ((x.spectrum f).read_const _) ((x.spectrum f).read_plane ..))]
    refine .of_forall fun w => ?_
    rw [Pi.sup_apply]
    by_cases hw : w ∈ simplex o.z b'
    · rw [indicator_of_mem hw]
      apply le_sup_of_le_right
      rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have hk' : k * (t * (b - b')) = 2 :=
        div_mul_cancel₀ _ (mul_pos ht (sub_pos.mpr hb)).ne'
      linarith [mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hw.2 ht) hk]
    · rw [indicator_of_notMem hw]; exact le_sup_left
  · rw [hi, ← Spectrum.mask_univ]
    exact Spectrum.mask_mono _ (measurableSet_simplex ..) MeasurableSet.univ (subset_univ _)


lemma simplex_rate {b} (hb : b ≤ B) :
    (elen _).eGap ((x.spectrum f).mask (simplex o.z b)) (x.screen f).lo =
      ENNReal.ofReal (X.coeff * simplexVol o.z b) := by
  rw [lo, ← Spectrum.mask_empty,
    Spectrum.eGap_mask _ (measurableSet_simplex ..) MeasurableSet.empty,
    sdiff_empty, (x.dome f).μ, Measure.smul_apply, Measure.restrict_apply (measurableSet_simplex ..),
    inter_eq_self_of_subset_left (simplex_mono _ hb), volume_simplex o.pos,
    ENNReal.ofReal_mul x.price.le, smul_eq_mul]

lemma layer_rate :
    (elen _).eGap (x.screen f).hi (x.screen f).lo =
      ENNReal.ofReal (x.flag.shaft B).rate := by
  rw [hi, lo, ← Spectrum.mask_empty, ← Spectrum.mask_univ,
    Spectrum.eGap_mask _ MeasurableSet.univ MeasurableSet.empty, sdiff_empty,
    (x.dome f).μ, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, volume_simplex o.pos, rate, ENNReal.ofReal_mul x.price.le, smul_eq_mul]


end Spot

omit [Serre.Available] in
lemma eq_fill {D : Ac} [Abel D] [EMeasured D] {W : D} {l g h : Sb W} {r : ℝ}
    (lo : l ≤ g) (hi : g ≤ h)
    (lower : ENNReal.ofReal r ≤ (elen _).eGap g l)
    (upper : (elen _).eGap h l ≤ ENNReal.ofReal r) : h = g := by
  refine le_antisymm ((elen_faithful _).eGap_eq_zero.mp (nonpos_iff_eq_zero.mp ?_)) hi
  apply (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal r) ENNReal.ofReal_ne_top).mp
  rw [zero_add]
  exact (add_le_add le_rfl lower).trans (((elen _).eGap_chain hi lo).trans_le upper)

namespace Spot
variable (x : Spot o X B) (f : Flight o)

lemma marks {b H} (hb : b ≤ B) (hh : 0 < H) :
    x.image f (x.flag.cut b H) = (x.screen f).mask (simplex 1 b) := by
  rw [mask, o.preSimplex]
  let m (r) := (x.spectrum f).mask (simplex o.z r)
  let y := x.image f (x.flag.cut b H)
  have lo : (x.screen f).lo ≤ m b ⊓ y := by
    refine le_inf ?_ (x.layer f _).1
    rw [x.lo, ← Spectrum.mask_empty]
    exact Spectrum.mask_mono _ MeasurableSet.empty (measurableSet_simplex ..) (empty_subset _)
  have lower : ENNReal.ofReal (X.coeff * simplexVol o.z b) ≤
      (elen _).eGap (m b ⊓ y) (x.screen f).lo := by
    have : Nonempty ι := Fintype.card_pos_iff.mp x.hd

    refine le_of_tendsto (ENNReal.tendsto_ofReal (tendsto_const_nhds.mul
      (((continuous_simplexVol o.z).tendsto b).mono_left
        (show 𝓝[<] b ≤ _ from nhdsWithin_le_nhds)))) ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : r < b)
    rw [← x.simplex_rate f (hr.le.trans hb)]
    apply (elen _).eGap_mono_left
    exact le_inf (Spectrum.mask_mono _ (measurableSet_simplex ..) (measurableSet_simplex ..)
      (simplex_mono _ hr.le)) (x.catches f hr hh)
  refine (eq_fill lo inf_le_right lower ?_).trans
    (eq_fill lo inf_le_left lower (x.simplex_rate f hb).le).symm
  rw [← x.rate]
  exact x.tail f ((x.flag.shaft b).holds_win _).tail

end Spot

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
