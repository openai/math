module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Tune
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Gamma
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.MeshBill
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Prices
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Fits

/-!
# Calibration

Each pitch dominates some multiple of the gamma law on a fine mesh.
Billing bounds the volume by the mean product of these multiples.
Hence the volume can't exceed 1, and if it equals 1, each pitch is
on average calibrated.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

open Filter
open scoped BigOperators Classical Topology

private structure Band where
  δ : ℝ
  pos : 0 < δ
  n : ℕ
  many : 0 < n

namespace Band

variable (b : Band)

private def g (j : ℕ) := j * b.δ
private theorem gp (j) : 0 ≤ b.g j := mul_nonneg (Nat.cast_nonneg _) b.pos.le
private theorem g_succ (j) : b.g (j+1) = b.g j + b.δ := by simp [g, add_mul]
private theorem glt (j) : b.g j < b.g (j+1) :=
  b.g_succ j ▸ lt_add_of_pos_right _ b.pos
private def G := (Finset.range b.n).image (fun j ↦ b.g (j+1))

private theorem mem {j} (hj : j < b.n) : b.g (j+1) ∈ b.G :=
  Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr hj, rfl⟩
private theorem ne : b.G.Nonempty := ⟨_, b.mem b.many⟩

private theorem G_pos : ∀ h ∈ b.G, 0 < h := by
  intro h hh
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh
  exact (b.gp j).trans_lt (b.glt j)

private def r := Real.exp (-b.δ)
private theorem rp : 0 < b.r := Real.exp_pos _
private theorem op : 0 < 1 - b.r :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr b.pos))

variable (d : ℕ) (p : Pitch)

private def m :=
  b.r * (1 - b.r)⁻¹ * p.cheap d b.δ b.G b.ne

private theorem mp : 0 ≤ b.m d p :=
  mul_nonneg (mul_nonneg b.rp.le (inv_nonneg.mpr b.op.le)) (p.cheap_nonneg b.pos b.G_pos)

private theorem exp_eq (j) :
    b.r * (Real.exp (-b.g j) - Real.exp (-b.g (j+1))) =
      (1-b.r) * Real.exp (-b.g (j+1)) := by
  rw [mul_sub, sub_mul, b.g_succ, neg_add', sub_eq_add_neg (-b.g j), Real.exp_add, one_mul]
  unfold r
  ring

private theorem step {j} (hj : j < b.n) :
    b.m d p * (gamma d (b.g j) - gamma d (b.g (j+1))) ≤
      p.atGap (b.g (j+1)) - p.atGap (b.g (j+1) + b.δ) := by
  have cheap : p.cheap d b.δ b.G b.ne ≤ p.tilt d b.δ (b.g (j+1)) :=
    Finset.inf'_le _ (b.mem hj)
  obtain ⟨hn,hg⟩ := gamma_drop d (b.gp j) (b.glt j).le
  refine (mul_le_mul_of_nonneg_left hg (b.mp d p)).trans ?_
  unfold m
  have op := b.op
  have gp := (b.gp j).trans_lt (b.glt j)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cheap
    (mul_nonneg b.rp.le (inv_nonneg.mpr op.le))) (hn.trans hg)).trans ?_
  rw [show Real.exp (-b.g j) - Real.exp (-b.g (j+1)) = _ from
    (eq_div_iff b.rp.ne').mpr ((mul_comm ..).trans (b.exp_eq j))]
  unfold Pitch.tilt levy
  rw [Real.exp_neg]
  have rp := b.rp
  exact le_of_eq (by field_simp)

private theorem drop {i j} (h : i ≤ j) (hj : j ≤ b.n) :
    b.m d p * (gamma d (b.g i) - gamma d (b.g j)) ≤
      p.atGap (b.g (i+1)) - p.atGap (b.g (j+1)) := by
  induction j, h using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have s := b.step d p hj
    rw [← b.g_succ] at s
    linarith only [s,ih (Nat.le_of_succ_le hj)]

private def tailErr := gamma d (b.g b.n)

private theorem tail_nonneg : 0 ≤ b.tailErr d := gamma_nonneg d (b.gp _)

private theorem tail_le : b.tailErr d ≤ 1 := gamma_le_one d (b.gp _)

private def κ := (1 - b.tailErr d) * b.r
private theorem κ_nonneg : 0 ≤ b.κ d :=
  mul_nonneg (sub_nonneg.mpr (b.tail_le d)) b.rp.le

private def mass := b.m d p * (1 - b.tailErr d)

private theorem mass_nonneg : 0 ≤ b.mass d p :=
  mul_nonneg (b.mp d p) (sub_nonneg.mpr (b.tail_le d))

private theorem mass_le : b.mass d p ≤ 1 := by
  have h := b.drop d p (Nat.zero_le b.n) le_rfl
  rw [show b.g 0 = 0 by simp [g], gamma_zero] at h
  exact h.trans (sub_le_iff_le_add.mpr
    ((p.le_one _).trans (le_add_of_nonneg_right (p.nonneg _))))

private theorem drop' {i j} (h : i ≤ j) (hj : j ≤ b.n) :
    b.mass d p * (gamma d (b.g i) - gamma d (b.g j)) ≤
      p.atGap (b.g (i+1)) - p.atGap (b.g (j+1)) := by
  refine LE.le.trans ?_ (b.drop d p h hj)
  have hi : b.g i ≤ b.g j := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) b.pos.le
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (b.mp d p) (sub_le_self 1 (b.tail_nonneg d)))
    (gamma_drop d (b.gp i) hi).1

private theorem error {j} (hj : j ≤ b.n) :
    b.mass d p + |p.atGap (b.g (j+1)) - gamma d (b.g j)| ≤ 1 + b.tailErr d := by
  have hl := b.drop' d p hj le_rfl
  have hu := b.drop' d p (Nat.zero_le j) hj
  rw [show b.g 0 = 0 by simp [g], gamma_zero] at hu
  have em := sub_nonneg.mpr (b.mass_le d p)
  have ep := mul_nonneg em (gamma_nonneg d (b.gp j))
  have et := mul_nonneg em (b.tail_nonneg d)
  have en := mul_nonneg em (sub_nonneg.mpr (gamma_le_one d (b.gp j)))
  change _ * (_ - b.tailErr d) ≤ _ at hl
  rw [← le_sub_iff_add_le', abs_le]
  constructor
  · linarith only [hl, en, et, p.nonneg (b.g (b.n+1))]
  · linarith only [hu, ep, p.le_one (b.g (0+1)), b.tail_nonneg d]

private theorem mass_eq :
    b.mass d p = b.κ d * (1-b.r)⁻¹ * p.cheap d b.δ b.G b.ne := by
  unfold mass m κ
  ring

end Band

variable {S : Type} [Fintype S] {I : Type*} {L : I → Type} [∀ i, Fintype (L i)]
  {U : UFrame I} {d : ℕ} {p : (i : I) → L i → S → Pitch} {t : Tune S}

private theorem avg_le {α : Type} [Fintype α] {f : α → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hf : ∀ i, f i ≤ a) : 𝔼 i, f i ≤ a := by
  obtain h|h := (Finset.univ (α:=α)).eq_empty_or_nonempty
  · simpa [h] using ha
  · exact Finset.expect_le h (fun _ _ ↦ hf _)

private theorem budget (ht : Tremolo U d t p)
    (k : S) (b : Band) {j : ℕ} (hj : j ≤ b.n) :
    let g := b.g (j+1)
    Fits U (fun i ↦ t.volume + 𝔼 l, |(p i l k).atGap g - gamma d g|)
      (fun _ ↦ 1 + (b.tailErr d + |gamma d (b.g j) - gamma d g| +
        (1 - b.κ d ^ Fintype.card S) * t.volume)) := by
  intro g
  have h := (ht.mesh_bill b.pos b.G b.ne b.G_pos).const_mul
    (b.κ d ^ Fintype.card S) (pow_nonneg (b.κ_nonneg d) _)
  intro ε he
  filter_upwards [h ε he] with i hi
  have ct (l) : (∏ k, b.mass d (p i l k)) + |(p i l k).atGap g - gamma d g| ≤
      1 + b.tailErr d + |gamma d (b.g j) - gamma d g| := by
    have hp : (∏ k, b.mass d (p i l k)) ≤ b.mass d (p i l k) :=
      (Finset.prod_le_prod_of_subset_of_le_one₀ (s := {k}) (Finset.subset_univ _)
        (fun _ _ ↦ b.mass_nonneg _ _) (fun _ _ _ ↦ b.mass_le _ _)).trans_eq
        (Finset.prod_singleton ..)
    refine (add_le_add hp (abs_sub_le _ (gamma d (b.g j)) _)).trans ?_
    rw [← add_assoc]
    exact add_le_add (b.error d _ hj) le_rfl
  have ca := avg_le (add_nonneg (add_nonneg zero_le_one (b.tail_nonneg d)) (abs_nonneg _)) ct
  rw [Finset.expect_add_distrib] at ca
  have eq : 𝔼 l, ∏ k, b.mass d (p i l k) =
      b.κ d ^ Fintype.card S * ((1 - Real.exp (-b.δ))⁻¹ ^ Fintype.card S *
      bill d p b.δ b.G b.ne i) := by
    simp only [Band.mass_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      bill, Finset.mul_expect, mul_assoc]
    rfl
  rw [eq] at ca
  linarith only [hi, ca]

private theorem calibration (ht : Tremolo U d t p) (k : S) {g : ℝ} (hg : 0 < g) :
    Fits U (fun i ↦ t.volume + 𝔼 l, |(p i l k).atGap g - gamma d g|)
      (fun _ ↦ 1) := by
  let b (j : ℕ) : Band :=
    ⟨g / (j + 1 : ℝ), by positivity, (j+1)^2, by positivity⟩
  have arg (j) : (b j).g (j+1) = g := by
    simp only [b, Band.g, Nat.cast_add, Nat.cast_one]
    field_simp
  have ep (j) : (b j).g (b j).n = (j+1 : ℝ) * g := by
    simp only [b, Band.g, Nat.cast_add, Nat.cast_one, Nat.cast_pow]
    field_simp
  have hinc : Tendsto (fun j : ℕ ↦ (j+1 : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun j ↦ (b j).δ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hinc
  have he : Tendsto (fun j ↦ (b j).tailErr d) atTop (𝓝 0) := by
    simp_rw [Band.tailErr, ep]
    exact (tendsto_gamma _).comp (hinc.atTop_mul_const hg)
  have hk : Tendsto (fun j ↦ (b j).κ d) atTop (𝓝 1) := by
    simpa [Band.κ, Band.r] using ((tendsto_const_nhds (x := 1)).sub he).mul hd.neg.rexp
  have hjg : Tendsto (fun j ↦ gamma d ((b j).g j)) atTop (𝓝 (gamma d g)) := by
    apply (continuous_gamma d).tendsto' _ _ rfl |>.comp
    have e (j) : (b j).g j = g - (b j).δ := (eq_sub_iff_add_eq).mpr
      (((b j).g_succ j).symm.trans (arg j))
    simp_rw [e]
    simpa using hd.const_sub g
  let loss (j) := (b j).tailErr d + |gamma d ((b j).g j) - gamma d g| +
      (1 - (b j).κ d ^ Fintype.card S) * t.volume
  have hl : Tendsto loss atTop (𝓝 0) := by
    simpa [loss] using (he.add (hjg.sub_const (gamma d g)).abs).add
      (((hk.pow (Fintype.card S)).const_sub 1).mul_const t.volume)
  apply Fits.limit_const hl
  refine Eventually.of_forall fun j ↦ ?_
  have jn : j ≤ (b j).n := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  simpa only [loss, arg] using budget ht k (b j) jn

public theorem Tremolo.volume_le [Nonempty S] (ht : Tremolo U d t p) :
    t.volume ≤ 1 := by
  have h : Fits U (fun _ ↦ t.volume) (fun _ ↦ 1) :=
    (calibration ht (Classical.ofNonempty) zero_lt_one).mono
      (fun _ ↦ le_add_of_nonneg_right (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)) le_rfl
  exact h.le tendsto_const_nhds tendsto_const_nhds

public theorem Tremolo.pitch (ht : Tremolo U d t p) (htop : t.volume = 1)
    (k : S) {g : ℝ} (hg : 0 ≤ g) :
    Tendsto (fun i ↦ 𝔼 l, |(p i l k).atGap g - gamma d g|) U.f (𝓝 0) := by
  suffices Fits U (fun i ↦ t.volume + 𝔼 l, |(p i l k).atGap g - gamma d g|)
      (fun _ ↦ 1) by
    refine Fits.squeeze_zero ?_ (Eventually.of_forall fun _ ↦
      Finset.expect_nonneg (fun _ _ ↦ abs_nonneg _))
    simpa [htop, Pi.zero_def] using (Fits.refl U (fun _ ↦ -(1:ℝ))).add this
  obtain rfl|hg := hg.eq_or_lt
  · have he : Tendsto (fun g ↦ 1 - gamma d g) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((continuous_gamma d).tendsto 0).const_sub 1).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    apply Fits.limit_const he
    filter_upwards [self_mem_nhdsWithin] with g (hg : 0 < g)
    apply ((calibration ht k hg).add (Fits.refl U (fun _ ↦ 1 - gamma d g))).mono _ le_rfl
    intro i
    dsimp only
    rw [add_assoc, add_le_add_iff_left, ← sub_le_iff_le_add', ← Finset.expect_sub_distrib]
    refine avg_le (sub_nonneg.mpr (gamma_le_one _ hg.le)) (fun l ↦ ?_)
    rw [gamma_zero, abs_of_nonpos (sub_nonpos.mpr ((p i l k).le_one _))]
    linarith only [(p i l k).anti hg.le, neg_le_abs ((p i l k).atGap g - gamma d g)]
  exact calibration ht k hg

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
