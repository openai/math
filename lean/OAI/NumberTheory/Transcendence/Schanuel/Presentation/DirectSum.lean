module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Lattice
public import OAI.Analysis.MatrixNorm.BlockDiagonal

import Mathlib.Analysis.SumIntegralComparisons

/-!
# Direct sums of presentation representatives

A register-indexed family (possibly asymptotically unbounded length) of
states has a candidate "batch" or direct sum, which we also want to manipulate
as one state, with the lattice, tensor and arrow calculus intact. Here we work
at the level of representatives. We provide a **predicate**, the candidate being
an explicit argument. Thus e.g. the batch after applying a family of gates can
be inferred by pushing the batch by the blocked matrix, rather than needing
a general direct-sum operator defined on arbitrary families.

The predicate essentially requires **literal** arrows along
component inclusions and projections. We can operate on such arrows uniformly,
while a volume-based defect allowed in each arrow would not work so well.
This file covers lattice/arrow operations on batch representatives, the
raw volume estimate of the tagged batch and scalar transfer.
The general transfers of volume and metric will come later.
-/

@[expose] public noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch

open OAI.Analysis.MatrixNorm

open Matrix Filter
open scoped Kronecker

/-! ### Component inclusions and projections -/

section
variable {J : Type*} [DecidableEq J]
variable (X : Type*) [DecidableEq X]

/-- Projection onto component j. -/
def eye (j : J) : Matrix X (J × X) ℂ :=
  (1 : Matrix (J × X) (J × X) ℂ).submatrix (Prod.mk j) id

/-- Inclusion from component j. -/
def pin (j : J) : Matrix (J × X) X ℂ :=
  (1 : Matrix (J × X) (J × X) ℂ).submatrix id (Prod.mk j)

lemma eye_apply (j : J) (x y) : eye X j x y = if (j,x) = y then 1 else 0 := one_apply
lemma pin_apply (j : J) (x y) : pin X j x y = if x = (j,y) then 1 else 0 := one_apply

variable [Fintype X]

lemma pin_mulVec (j : J) (x : X → ℂ) (k y) :
    (pin X j *ᵥ x) (k,y) = if k = j then x y else 0 := by
  simp [mulVec, dotProduct, pin_apply, ite_and]

variable [Fintype J]

lemma eye_mulVec (j : J) (x : J × X → ℂ) (y) :
    (eye X j *ᵥ x) y = x (j,y) := by
  simp [mulVec, dotProduct, eye_apply]

lemma pin_eye (J) [Fintype J] [DecidableEq J] : ∑ j : J, pin X j * eye X j = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Matrix.sum_apply, mul_apply, eye_apply, pin_apply, ite_and, one_apply]

variable {X} {Y : Type*} [Fintype Y] [DecidableEq Y]

lemma eye_block (M : J → Matrix Y X ℂ) (j : J) :
    eye Y j * rowBlockDiagonal M = M j * eye X j := by
  ext y ⟨k,x⟩
  simp only [mul_apply, eye_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  simp [rowBlockDiagonal_apply, ite_and]

lemma block_pin (M : J → Matrix Y X ℂ) (j : J) :
    rowBlockDiagonal M * pin X j = pin Y j * M j := by
  ext ⟨k,y⟩ x
  simp [mul_apply, pin_apply, rowBlockDiagonal_apply, ite_and]
  split <;> simp_all

end

variable {ι : Type} {W : Env ι}

abbrev Index (J : Reg ι) := ∀ i, J i
instance (J : Reg ι) : Nonempty (Index J) := ⟨fun _ => Classical.ofNonempty⟩

/-- Representative at register dimension scale. -/
abbrev Sample (W : Env ι) (X : Reg ι) := Rep W X.bulk X

lemma dim_one_le (J : Reg ι) (i) : 1 ≤ J.dim i :=
  Nat.one_le_cast.mpr Fintype.card_pos

lemma fits (W : Env ι) (J X : Reg ι) : W.Fits X.bulk (J.prod X).bulk :=
  Pace.fits_of_le fun i => by
    rw [Reg.bulk_prod, Bulk.mul_apply]
    exact le_mul_of_one_le_left (X.bulk.pos i).le (dim_one_le J i)

lemma fits_more (J : Reg ι) {X Y : Reg ι} (h : W.Fits X.bulk Y.bulk) :
    W.Fits (J.prod X).bulk (J.prod Y).bulk := by
  rw [Reg.bulk_prod, Reg.bulk_prod]
  exact (W.fits_refl _).mul h

/-- A family of representatives p laced to a batch q. -/
structure Laced (J X : Reg ι) (p : Index J → Sample W X) (q : Sample W (J.prod X)) : Prop where
  curtain : ∃ f : ∀ i, J i → PP (X i), ∀ j i, (p j).pp i = f i (j i)
  fromEye (j) : q.Lit ((p j).rescale (fits W J X)) (fun i => eye _ (j i))
  viaPin (j) : ((p j).rescale (fits W J X)).Lit q (fun i => pin _ (j i))

section
variable {d : Bulk ι} {X Y : Frame ι} [Kit]
  {p p' : Rep W d X} {q q' : Rep W d Y} {M : Mats Y X}

lemma lit_join (h : p.Lit q M) (k : p'.Lit q' M) :
    (p.merge p' 1).Lit (q.merge q' 1) M := by
  apply Rep.merge_lit.mpr
  simp only [Pi.one_apply, Matrix.mul_one]
  exact ⟨h.post (Rep.lit_merge_left ..), k.post (Rep.lit_merge_right ..)⟩

lemma lit_meet (h : p.Lit q M) (k : p'.Lit q' M) :
    (p.guardAlong p' 1).Lit (q.guardAlong q' 1) M := by
  apply Rep.lit_guardAlong.mpr
  simp only [Pi.one_apply, Matrix.one_mul]
  exact ⟨h.pre (Rep.guardAlong_lit_left ..), k.pre (Rep.guardAlong_lit_right ..)⟩

lemma lit_shift (h : p.Lit q M) (s : ℝ) :
    (p.shift s).Lit (q.shift s) M := by
  rw [Rep.shift, Rep.shift, Rep.push_lit]
  simp_rw [← dilation_mul]
  exact (Rep.lit_push ..).comp h

end

section
variable {c d e : Bulk ι} {X Y : Frame ι}

lemma rescale_merge (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) (h : W.Fits d e) :
    (p.merge q M).rescale h = (p.rescale h).merge (q.rescale h) M := by
  ext; simp

lemma rescale_guard (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X) (h : W.Fits d e) :
    (p.guardAlong q M).rescale h = (p.rescale h).guardAlong (q.rescale h) M := by
  ext; simp

lemma rescale_shift (p : Rep W d X) (s : ℝ) (h : W.Fits d e) :
    (p.shift s).rescale h = (p.rescale h).shift s := by
  ext; simp

lemma rescale_push (p : Rep W d X) (M : Mats Y X) (hs : ∀ i, Surj (M i)) (h : W.Fits d e) :
    (p.push Y M hs).rescale h = (p.rescale h).push Y M hs := by
  ext; simp

lemma rescale_rescale (p : Rep W c X) (h : W.Fits c d) (k : W.Fits d e) :
    (p.rescale h).rescale k = p.rescale (h.trans k) := rfl

end

namespace Laced

variable [Kit] {J X Y : Reg ι} {p p' : Index J → Sample W X}
  {q q' : Sample W (J.prod X)}

lemma join (h : Laced J X p q) (k : Laced J X p' q') :
    Laced J X (fun j => (p j).merge (p' j) 1) (q.merge q' 1) where
  curtain := by
    obtain ⟨f, hf⟩ := h.curtain
    obtain ⟨g, hg⟩ := k.curtain
    exact ⟨fun i t => (f i t).merge (g i t) 1, fun j i => by simp [hf, hg]⟩
  fromEye j := by rw [rescale_merge]; exact lit_join (h.fromEye j) (k.fromEye j)
  viaPin j := by rw [rescale_merge]; exact lit_join (h.viaPin j) (k.viaPin j)

lemma meet (h : Laced J X p q) (k : Laced J X p' q') :
    Laced J X (fun j => (p j).guardAlong (p' j) 1) (q.guardAlong q' 1) where
  curtain := by
    obtain ⟨f, hf⟩ := h.curtain
    obtain ⟨g, hg⟩ := k.curtain
    exact ⟨fun i t => (f i t).guardAlong (g i t) 1, fun j i => by simp [hf, hg]⟩
  fromEye j := by rw [rescale_guard]; exact lit_meet (h.fromEye j) (k.fromEye j)
  viaPin j := by rw [rescale_guard]; exact lit_meet (h.viaPin j) (k.viaPin j)

lemma shift (h : Laced J X p q) (s : ℝ) :
    Laced J X (fun j => (p j).shift s) (q.shift s) where
  curtain := by
    obtain ⟨f, hf⟩ := h.curtain
    exact ⟨fun i t => (f i t).shift (W.t i) s, fun j i => by simp [hf]⟩
  fromEye j := by rw [rescale_shift]; exact lit_shift (h.fromEye j) _
  viaPin j := by rw [rescale_shift]; exact lit_shift (h.viaPin j) _

lemma push (h : Laced J X p q) (e : W.Fits X.bulk Y.bulk)
    (M : ∀ i, J i → Matrix (Y i) (X i) ℂ) (hs : ∀ i t, Surj (M i t))
    (hs' : ∀ i, Surj (rowBlockDiagonal (M i))) :
    Laced J Y (fun j => ((p j).rescale e).push Y _ (fun i => hs i (j i)))
      ((q.rescale (fits_more J e)).push (J.prod Y) _ hs') where
  curtain := by
    obtain ⟨f, hf⟩ := h.curtain
    exact ⟨fun i t => (f i t).push _ (hs i t), fun j i => by simp [hf]⟩
  fromEye j := by
    rw [rescale_push, rescale_rescale, Rep.push_lit]
    simp_rw [eye_block]
    have H := (h.fromEye j).rescale (fits_more J e)
    rw [rescale_rescale] at H
    exact (Rep.lit_push _ Y _ (fun i => hs i (j i))).comp H
  viaPin j := by
    have H := (Rep.lit_push _ (J.prod Y) _ hs').comp ((h.viaPin j).rescale (fits_more J e))
    simp only [block_pin] at H
    rw [rescale_rescale] at H
    rw [rescale_push, rescale_rescale, Rep.push_lit]
    exact H

end Laced

/-! ## Tagged sum as candidate -/

def Cheap (W : Pace ι) (J : Reg ι) : Prop :=
  W.Mild (fun i => Real.log (J.dim i))

section
variable {I X : Type} [Fintype I] [Nonempty I]

/-- Reindexed tagged sum. -/
@[implicit_reducible]
def sack (f : I → PP X) : PP (I × X) :=
  (PP.sigma f).reindex (Equiv.sigmaEquivProd I X)

lemma sack_size [Fintype X] (f : I → PP X) :
    (sack f).size = ∑ t, (f t).size := by
  rw [sack, PP.size_reindex, PP.size_sigma]

lemma sack_rad (f : I → PP X) {r : ℝ} (h : ∀ t, (f t).portLayout.rad ≤ r) :
    (sack f).portLayout.rad ≤ r :=
  PortLayout.rad_sigma_le _ h

lemma sack_vol [Fintype X] [Totals] (f : I → PP X) (b : VolumeData)
    {r : ℝ} (h : ∀ t, (f t).portLayout.rad ≤ r) :
    |(sack f).vol b - (∑ t, (f t).vol b) / Fintype.card I| ≤
      ((sack f).size / Fintype.card (I × X)) * r * Real.log (Fintype.card I) := by
  rw [sack_size]
  unfold sack PP.vol
  rw [Totals.reindex, ← Finset.sum_div, div_div, Fintype.card_prod, Nat.cast_mul,
    mul_comm (Fintype.card X : ℝ), ← sub_div, abs_div,
    abs_of_nonneg (show (0:ℝ) ≤ Fintype.card I * Fintype.card X by positivity),
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (Totals.sigma b f h) (by positivity)

end

variable {J X : Reg ι}

lemma choose_worst (J : Reg ι) (f : ∀ i, J i → ℝ) : ∃ j : Index J, ∀ i t, f i t ≤ f i (j i) :=
  Classical.skolem.mp fun i => Finite.exists_max (f i)

variable {p : Index J → Sample W X} {f : ∀ i, J i → PP (X i)}

/-- Lacing by tagged sum. First construct the representative. -/
@[implicit_reducible]
def parcel (hf : ∀ j i, (p j).pp i = f i (j i)) : Sample W (J.prod X) where
  pp i := sack (f i)
  size := by
    obtain ⟨j,hj⟩ := choose_worst J (fun i t => (f i t).size)
    apply (p j).size.of_le
    intro i
    rw [hf, sack_size, Reg.bulk_prod, Bulk.mul_apply]
    simp only [Reg.bulk_apply]
    rw [← div_div]
    apply div_le_div_of_nonneg_right _ (X.dim_pos i).le
    rw [div_le_iff₀' (J.dim_pos i)]
    exact (Finset.sum_le_sum (fun t _ => hj i t)).trans (by simp [Frame.dim])
  rad := by
    obtain ⟨j,hj⟩ := choose_worst J (fun i t => (f i t).portLayout.rad)
    apply (p j).rad.of_le
    intro i
    rw [hf]
    exact div_le_div_of_nonneg_right (sack_rad _ (hj i)) (W.eps_pos i).le

open Topology

lemma parcel_vol [Totals] (hf : ∀ j i, (p j).pp i = f i (j i))
    (hc : Cheap W.toPace J) :
    (parcel hf).vol = trim W.U (fun i => (∑ t, (f i t).vol (W.bell i)) / J.dim i) := by
  obtain ⟨j,hj⟩ := choose_worst J (fun i t => (f i t).portLayout.rad)
  let s i := (sack (f i)).size / (J.prod X).dim i
  have hm : W.Mild s := (parcel hf).size
  have h := (hm.mul (p j).rad (fun i => div_nonneg (PortLayout.rad_nonneg _) (W.eps_pos i).le)).mul hc
    (fun i => Real.log_nonneg (dim_one_le J i))
  simp only [hf] at h
  have t := h.tendsto (fun i => mul_nonneg (mul_nonneg
    (div_nonneg (PP.size_nonneg _) ((J.prod X).dim_pos i).le)
    (div_nonneg (PortLayout.rad_nonneg _) (W.eps_pos i).le)) (Real.log_nonneg (dim_one_le J i)))
  rw [Rep.vol, trim_eq_iff]
  apply squeeze_zero_norm _ t
  intro i
  rw [Real.norm_eq_abs, ← mul_assoc, mul_left_comm (W.eps i), mul_comm (W.eps i),
    div_mul_cancel₀ _ (W.eps_pos i).ne']
  exact sack_vol (f i) (W.bell i) (hj i)

/-! ## Scalar array transfer -/

/-- Averages on batch indices. -/
def Mean (U : Filter ι) (J : Reg ι) (x : Index J → ℝ) (a : ℝ) : Prop :=
  ∃ r : ∀ i, J i → ℝ, (∀ j, Tendsto (fun i => r i (j i)) U (𝓝 (x j))) ∧
    Tendsto (fun i => (∑ t, r i t) / J.dim i) U (𝓝 a)

namespace Mean

variable {U : Filter ι} {x y : Index J → ℝ} {a b : ℝ}

lemma const (c : ℝ) : Mean U J (fun _ => c) c := by
  refine ⟨(fun _ _ => c), fun _ => tendsto_const_nhds,
    tendsto_const_nhds.congr fun i => ?_⟩
  simp [Frame.dim]

lemma add (h : Mean U J x a) (k : Mean U J y b) :
    Mean U J (fun j => x j + y j) (a+b) := by
  obtain ⟨r, hr, hr'⟩ := h
  obtain ⟨s, hs, hs'⟩ := k
  refine ⟨(fun i t => r i t + s i t), fun j => (hr j).add (hs j), ?_⟩
  simpa only [Finset.sum_add_distrib, add_div] using hr'.add hs'

lemma mul (h : Mean U J x a) (c : ℝ) :
    Mean U J (fun j => c * x j) (c*a) := by
  obtain ⟨r, hr, hr'⟩ := h
  refine ⟨(fun i t => c * r i t), fun j => (hr j).const_mul c, ?_⟩
  simpa only [← Finset.mul_sum, mul_div_assoc] using hr'.const_mul c

lemma sub (h : Mean U J x a) (k : Mean U J y b) :
    Mean U J (fun j => x j - y j) (a-b) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

lemma sum {K : Type*} (s : Finset K) (x : K → Index J → ℝ) (a : K → ℝ)
    (h : ∀ k, Mean U J (x k) (a k)) :
    Mean U J (fun j => ∑ k ∈ s, x k j) (∑ k ∈ s, a k) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (U := U) (J := J) 0
  | insert w s hw ih =>
    simp only [Finset.sum_insert hw]
    exact (h w).add ih

variable [U.NeBot]

lemma le_some (h : Mean U J x a) : ∃ j, a ≤ x j := by
  obtain ⟨r, hr, k⟩ := h
  obtain ⟨j, hj⟩ := choose_worst J r
  refine ⟨j, le_of_tendsto_of_tendsto' k (hr j) (fun i => ?_)⟩
  rw [div_le_iff₀' (J.dim_pos i)]
  exact (Finset.sum_le_sum (fun t _ => hj i t)).trans (by simp [Frame.dim])

lemma le (h : Mean U J x a) (k : Mean U J y b) (g : ∀ j, x j ≤ y j) : a ≤ b := by
  obtain ⟨j, hj⟩ := (h.sub k).le_some
  exact sub_nonpos.mp (hj.trans (sub_nonpos.mpr (g j)))

lemma unique (h : Mean U J x a) (k : Mean U J x b) : a = b :=
  le_antisymm (h.le k fun _ => le_rfl) (k.le h fun _ => le_rfl)

open MeasureTheory

/-- Integrate an antitone family; the one-sided limit inequality suffices,
so no uniform tail control needed. -/
lemma integral_le
    {F : Index J → ℝ → ℝ} {g : ℝ → ℝ}
    (h : ∀ t, Mean U J (fun j => F j t) (g t))
    (hmono : ∀ j, Antitone (F j)) (hnn : ∀ j t, 0 ≤ F j t)
    (hi : ∀ j, IntegrableOn (F j) (Set.Ioi 0) volume)
    (hg : IntegrableOn g (Set.Ioi 0) volume)
    (hx : Mean U J x a) (hf : ∀ j, (∫ t in Set.Ioi 0, F j t) ≤ x j) :
    (∫ t in Set.Ioi 0, g t) ≤ a := by
  suffices ∀ δ : ℝ, 0 < δ → (∫ t in Set.Ioi 0, g t) ≤ δ * g 0 + a by
    have hc : Tendsto (fun δ => δ * g 0 + a) (𝓝[>] 0) (𝓝 a) := by
      have t : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (t.mul_const (g 0)).add_const a
    exact ge_of_tendsto hc (eventually_mem_nhdsWithin.mono this)
  intro δ hδ
  have hma : AntitoneOn (fun t => g (δ*t)) (Set.Ici 0) :=
    fun _ _ _ _ e => (h _).le (h _) (fun j => hmono j (mul_le_mul_of_nonneg_left e hδ.le))
  have nn (t) : 0 ≤ g (δ*t) := (const 0).le (h _) fun j => hnn j _
  have hs := hma.summable_of_integrableOn_Ioi_zero
    ((integrableOn_Ioi_comp_mul_left_iff _ _ hδ).mpr (by simpa)) (fun t _ => nn t)
  have hit := hma.integral_le_tsum hs (fun t _ => nn t)
  rw [integral_comp_mul_left_Ioi _ _ hδ, mul_zero, smul_eq_mul, hs.tsum_eq_zero_add,
    Nat.cast_zero, mul_zero] at hit
  rw [inv_mul_le_iff₀ hδ, mul_add] at hit
  apply hit.trans
  apply add_le_add le_rfl
  apply le_of_tendsto' (((summable_nat_add_iff 1).mpr hs).hasSum.tendsto_sum_nat.const_mul δ)
  intro n
  apply ((sum _ (fun i j => F j (δ * ↑(i+1 : ℕ))) _ (fun i => h _)).mul δ).le hx
  intro j
  have anti : Antitone (fun t => F j (δ*t)) :=
    fun _ _ e => hmono j (mul_le_mul_of_nonneg_left e hδ.le)
  have e := (anti.antitoneOn (Set.Icc 0 (n : ℝ))).sum_range_le_integral
    ((integrableOn_Ioi_comp_mul_left_iff _ _ hδ).mpr (by simpa using hi j)) (fun t _ => hnn j _)
  rw [integral_comp_mul_left_Ioi _ _ hδ, mul_zero, smul_eq_mul, le_inv_mul_iff₀ hδ] at e
  exact e.trans (hf j)

end Mean

end OAI.NumberTheory.Transcendence.Schanuel.Presentation.Batch
