module

public import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Fourier
import Mathlib.Analysis.Normed.Group.Tannery

/-! # End of the Rankin calculation

We remove the content index using the Hecke relation. At positive cutoff
all sums that are rearranged converge absolutely. This yields a series
over one positive integer index, involving Eichler primitives
at a height proportional to cutoff times index. Only now do we take
cutoff to zero, using the cusp limits of those primitives and absolute
convergence of the L-series (including the endpoint at 2).
-/

@[expose] public section
noncomputable section

open scoped ComplexConjugate MatrixGroups
open CongruenceSubgroup UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Rankin

open _root_.OAI.NumberTheory.Transcendence.MixedTate.Modular MeasureTheory Set Filter Topology
open scoped Real

/-! ### Hecke decomposition -/

def divisors (p : Pair) : Finset ℕ := (p.1.val.gcd p.2.val).divisors

lemma mem_divisors (p : Pair) (e : ℕ) :
    e ∈ divisors p ↔ e ∣ p.1.val ∧ e ∣ p.2.val := by
  rw [divisors,Nat.mem_divisors,and_iff_left
    (Nat.gcd_pos_of_pos_left _ p.1.pos).ne', Nat.dvd_gcd_iff]

def projection (q : ℕ+ × Pair) := inflate q.1 q.2

lemma projection_divisor (q : ℕ+ × Pair) : q.1.val ∈ divisors (projection q) :=
  (mem_divisors ..).mpr ⟨dvd_mul_right ..,dvd_mul_right ..⟩

abbrev divisional (p : Pair) := {q // projection q = p}

def forgetPair (p : Pair) (q : divisional p) : divisors p :=
  ⟨q.val.1.val, by
    have h := projection_divisor q.val
    rwa [q.property] at h⟩

lemma forgetPair_bijective (p : Pair) : Function.Bijective (forgetPair p) := by
  constructor
  · rintro ⟨⟨e,c,d⟩,h⟩ ⟨⟨e',c',d'⟩,h'⟩ he
    have : e = e' := Subtype.ext (congrArg (Subtype.val (p := fun n => n ∈ divisors p)) he)
    subst e'
    obtain ⟨hc,hd⟩ : e*c = e*c' ∧ e*d = e*d' := Prod.mk.inj (h.trans h'.symm)
    obtain rfl := mul_left_cancel hc
    obtain rfl := mul_left_cancel hd
    rfl
  · rintro ⟨e,he⟩
    obtain ⟨hc,hd⟩ := (mem_divisors ..).mp he
    let k : ℕ+ := ⟨e,Nat.pos_of_dvd_of_pos hc p.1.pos⟩
    let c : ℕ+ := ⟨p.1.val / e,Nat.div_pos (Nat.le_of_dvd p.1.pos hc) k.pos⟩
    let d : ℕ+ := ⟨p.2.val / e,Nat.div_pos (Nat.le_of_dvd p.2.pos hd) k.pos⟩
    exact ⟨⟨(k,c,d),Prod.ext (Subtype.ext (Nat.mul_div_cancel' hc))
      (Subtype.ext (Nat.mul_div_cancel' hd))⟩,rfl⟩

lemma divided_depth (q : ℕ+ × Pair) :
    (projection q).1.val / q.1.val * ((projection q).2.val / q.1.val) = depth q.2 := by
  simp only [projection,inflate,PNat.mul_coe,Nat.mul_div_cancel_left _ q.1.pos,depth]

variable (f : Newform)

/-- Summing with any test weight; the hypothesis `h` also justifies the rearrangement. -/
lemma hecke_sum (w : Pair → ℂ) (s : ℂ)
    (h : HasSum (fun q : ℕ+ × Pair =>
      q.1.val * f.eps q.1.val * f.a (depth q.2) * w (projection q)) s) :
    HasSum (fun p => f.a p.1.val * f.a p.2.val * w p) s := by
  apply ((Equiv.sigmaFiberEquiv projection).hasSum_iff.mpr h).sigma
  intro p
  let g (e : ℕ) := e * f.eps e * f.a (p.1.val / e * (p.2.val / e))
  have hg : (∑ e ∈ divisors p, g e) = f.a p.1.val * f.a p.2.val :=
    (f.hecke _ _ p.1.pos p.2.pos).symm
  have hs : HasSum (fun e : divisors p => g e.val) (f.a p.1.val * f.a p.2.val) := by
    rw [← hg, ← Finset.sum_attach]
    exact hasSum_fintype _
  let e := Equiv.ofBijective _ (forgetPair_bijective p)
  apply ((e.hasSum_iff.mpr hs).mul_right (w p)).congr_fun
  rintro ⟨q,hq⟩
  have hd := divided_depth q
  rw [hq] at hd
  change _ * f.a (depth q.2) * w (projection q) = g q.1.val * w p
  rw [hq, ← hd]
  rfl

/-! ### Abel limits at a finite cusp -/

variable {M : ℕ}

def radialEichler (r : ZMod M) (y : ℝ) :=
  f.eichler (r.val / (M:ℂ) + (2*y:ℝ) * Complex.I)

variable [EichlerTheory] [NeZero M]

omit [EichlerTheory] in
lemma scale_right {b : ℝ} (hb : 0 < b) :
    Tendsto (fun y => y*b) (𝓝[>] 0) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, by
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact mul_pos hy hb⟩
  simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
    ((tendsto_id : Tendsto (fun y : ℝ => y) (𝓝 0) (𝓝 0)).mul_const b))

lemma radial_limit (r : ZMod M) :
    Tendsto (radialEichler f r) (𝓝[>] 0) (𝓝 (f.J r)) := by
  have h := EichlerTheory.cusp (M := M) f r.val
  simp only [Int.cast_natCast,ZMod.natCast_zmod_val] at h
  exact h.comp (show Tendsto (fun y : ℝ => 2*y) _ _ by
    simp_rw [mul_comm (2:ℝ)]; exact scale_right (by norm_num))

open ZMod (stdAddChar)

lemma radial_sum (r : ZMod M) {y : ℝ} (hy : 0 < y) :
    HasSum (fun d : ℕ+ =>
      f.a d.val / d.val * (stdAddChar (r * d.val : ZMod M) * dec y d.val))
      (radialEichler f r y) := by
  have hz : 0 < (r.val / (M:ℂ) + (2*y:ℝ) * Complex.I).im := by
    generalize r.val = n
    simp [Complex.div_im]
    positivity
  apply (sum_pos ((EichlerTheory.summable f hz).hasSum) (by simp)).congr_fun
  intro d
  have h := ZMod.stdAddChar_coe (N := M) ((r.val:ℤ) * d.val)
  simp only [Int.cast_mul,Int.cast_natCast,ZMod.natCast_zmod_val] at h
  rw [h, dec, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  linear_combination -4 * (π:ℂ) * (d.val:ℂ) * y * Complex.I_sq

def twistCombo (m : ℕ) (a : ZMod M) (F : ZMod M → ℂ) :=
  F a - F 1 + (-1:ℂ)^m * (F (-a) - F (-1))

def radialCombo (m : ℕ) (f : Newform) (a : ZMod M) (y : ℝ) :=
  twistCombo m a (fun r => radialEichler f r y)

variable (m : ℕ) (a : ZMod M)

lemma combo_limit :
    Tendsto (radialCombo m f a) (𝓝[>] 0) (𝓝 (twistCombo m a f.J)) :=
  ((radial_limit f a).sub (radial_limit f 1)).add
    (((radial_limit f (-a)).sub (radial_limit f (-1))).const_mul _)

def comboTerm (m : ℕ) (f : Newform) (a : ZMod M) (y : ℝ) (d : ℕ+) :=
  f.a d.val / d.val * twist m a 1 d.val * dec y d.val

lemma combo_sum {y : ℝ} (hy : 0 < y) :
    HasSum (comboTerm m f a y) (radialCombo m f a y) := by
  have h r := radial_sum (M := M) f r hy
  apply (((h a).sub (h 1)).add (((h (-a)).sub (h (-1))).mul_left _)).congr_fun
  intro d
  unfold comboTerm twist
  rw [neg_mul a, neg_mul (1:ZMod M)]
  ring

lemma combo_bound : ∃ C : ℝ, ∀ y, 0 < y → ‖radialCombo m f a y‖ ≤ C := by
  have ht := (combo_limit f m a).norm
  obtain ⟨δ,hδ,hle⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (ht.eventually (gt_mem_nhds (lt_add_one _)))
  refine ⟨max (‖twistCombo m a f.J‖+1) (∑' d, ‖comboTerm m f a δ d‖), fun y hy => ?_⟩
  rcases lt_or_ge y δ with h|h
  · exact le_max_of_le_left (le_of_lt (hle ⟨hy,h⟩))
  · apply le_max_of_le_right
    refine (combo_sum f m a hy).norm_le_of_bounded
      (combo_sum f m a hδ).summable.norm.hasSum ?_
    intro d
    simp only [comboTerm,norm_mul,Complex.norm_real,Real.norm_of_nonneg (dec_pos ..).le]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [dec,dec,Real.exp_le_exp,neg_mul,neg_mul]
    exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr (by positivity))

/-! ### Removing the cutoff -/

def dir (m : ℕ) (f : Newform) (c : ℕ+) :=
  f.a c.val / (c.val:ℂ)^(m+2)

omit [EichlerTheory] in
lemma dir_sum : HasSum (dir m f) (f.L (m+2)) := by
  have h := lseries_summable f (s := ((m+2:ℕ):ℂ)) (by
    rw [Complex.natCast_re]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
  apply (sum_pos h.hasSum (by simp)).congr_fun
  intro c
  rw [dir,lseries_term,Complex.cpow_natCast]

lemma transformed {δ : ℝ} (hδ : 0 < δ) :
    HasSum (fun c => dir m f c * radialCombo m f a (δ * c.val))
      (∑' p, atom m f δ a p) := by
  apply (hecke_sum f (testWeight m δ a) _ (atom_sum m f hδ a).hasSum).prod_fiberwise
  intro c
  apply ((combo_sum f m a (by positivity : 0 < δ * c.val)).mul_left _).congr_fun
  intro d
  simp only [testWeight,depth,dec_mul,dir,comboTerm]
  rw [div_mul_eq_div_div]
  ring

lemma transformed_limit :
    Tendsto (fun δ => ∑' c, dir m f c * radialCombo m f a (δ*c.val))
      (𝓝[>] 0) (𝓝 (f.L (m+2) * twistCombo m a f.J)) := by
  obtain ⟨C,hC⟩ := combo_bound f m a
  rw [← ((dir_sum f m).mul_right (twistCombo m a f.J)).tsum_eq]
  apply tendsto_tsum_of_dominated_convergence
    ((dir_sum f m).summable.norm.mul_right C)
  · intro c
    exact ((combo_limit f m a).comp
      (scale_right (by positivity : 0 < (c.val:ℝ)))).const_mul _
  · filter_upwards [self_mem_nhdsWithin] with δ hδ c
    change 0 < δ at hδ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _ (by positivity)) (norm_nonneg _)

theorem RankinSpec.assemblyStep : RankinSpec where
  formula m f hN M hM q hq he u a hu ha ha1 F := by
    have : Fact (1 < M) := ⟨by omega⟩
    have h : Good f q u a := ⟨hN,hq,he,hu,ha,ha1⟩
    obtain ⟨hi,ht⟩ := h.limit_unfold m F
    refine ⟨hi,tendsto_nhds_unique ht ?_⟩
    rw [mul_assoc _ (f.L _)]
    apply ((transformed_limit f m a).const_mul (pref m f u)).congr'
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact ((contribution_eq m F h hδ).trans
      (congrArg _ (transformed f m a hδ).tsum_eq.symm)).symm

end OAI.NumberTheory.Transcendence.MixedTate.Rankin
