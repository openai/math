module

public import OAI.NumberTheory.Transcendence.Mobile.Ideal
public import OAI.NumberTheory.Transcendence.Compiler.Samples
import OAI.NumberTheory.Transcendence.Mobile.Resample
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds

/-!
# Polynomiality after localization

This file handles two uses of low degree.

* In flat gauges, produce the expansion used for terminal behavior.
* For amplification of good behavior, show polynomial dependence
  of an entire sample-sliced recipe on the sample grid coordinates
  after labels have been made zero (at a fine localization). Here
  degree relative to row degree matters, for resampling with a
  prescribed number of samples.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction
open Compiler (Kernel Expands)
open MvPolynomial (totalDegree eval C)

variable {e : Layout}

abbrev Coeff (e : Layout) := MvPolynomial e.B ℂ
abbrev PBlock (e : Layout) := Matrix e.MonIdx e.MonIdx e.Coeff

/-- A block of degree factor ≤ `k`. -/
structure BlockDeg (k : ℕ) (A : e.PBlock) : Prop where
  triangular : ∀ m n, A m n ≠ 0 → n.val.degree ≤ m.val.degree
  row : ∀ m n, (A m n).totalDegree ≤ m.val.degree * k

namespace BlockDeg
variable {A B : e.PBlock} {k l : ℕ}

lemma zero : BlockDeg k (0 : e.PBlock) where
  triangular := by simp
  row := by simp

lemma add (ha : BlockDeg k A) (hb : BlockDeg k B) : BlockDeg k (A+B) where
  triangular m n h := by
    by_cases h' : A m n = 0
    · exact hb.triangular m n (by simpa [h'] using h)
    · exact ha.triangular m n h'
  row m n := (MvPolynomial.totalDegree_add ..).trans (max_le (ha.row m n) (hb.row m n))

lemma sum {I : Type} [Fintype I] {A : I → e.PBlock} (h : ∀ i, BlockDeg k (A i)) :
    BlockDeg k (∑ i, A i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero (fun i _ => h i)

lemma mul (ha : BlockDeg k A) (hb : BlockDeg l B) : BlockDeg (k+l) (A*B) where
  triangular m n h := by
    rw [mul_apply] at h
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact (hb.triangular _ _ (right_ne_zero_of_mul hi)).trans
      (ha.triangular _ _ (left_ne_zero_of_mul hi))
  row m n := by
    rw [mul_apply, Nat.mul_add]
    apply (MvPolynomial.totalDegree_finsetSum ..).trans
    apply Finset.sup_le; intro i _
    by_cases h : A m i = 0
    · simp [h]
    · exact (MvPolynomial.totalDegree_mul ..).trans (add_le_add (ha.row ..)
        ((hb.row ..).trans (Nat.mul_le_mul_right l (ha.triangular _ _ h))))

lemma base (A : Matrix e.MonIdx e.MonIdx ℂ)
    (h : ∀ m n, A m n ≠ 0 → n.val.degree ≤ m.val.degree) :
    BlockDeg k (A.map C) where
  triangular m n h' := h m n (by intro he; simp [he] at h')
  row := by simp

lemma shift {z : e.B → e.Coeff} (hz : ∀ i, (z i).totalDegree ≤ k) :
    BlockDeg k (shiftMat z) where
  triangular _ _ h := degree_le_of_affMat h
  row m n := by
    rw [shiftMat, affMat]
    apply totalDegree_subMat_le
    intro i
    apply coeff_affine_prop (fun f => totalDegree f ≤ k) (by simp)
    · intro j
      rw [Matrix.one_apply]
      split <;> simp
    · cases i <;> simp [hz]

end BlockDeg

/-- Polynomial model for a shift by a signed linear function plus constant. -/
def shiftPoly (A : Matrix e.B e.B ℂ) (b : Bool) (c : e.B → ℂ) : e.PBlock :=
  shiftMat (affine (signed b A) c)

lemma shiftPoly_deg (A : Matrix e.B e.B ℂ) (b c) :
    BlockDeg 1 (shiftPoly A b c) :=
  BlockDeg.shift (totalDegree_affine_le _ _)

lemma eval_shiftPoly (A : Matrix e.B e.B ℂ) (b c) (x : e.B → ℂ) :
    (shiftPoly A b c).map (eval x) = shiftMat (signed b (A *ᵥ x) + c) := by
  rw [shiftPoly, map_shiftMat]
  congr 1
  funext i
  rw [Function.comp_apply, eval_affine]
  cases b <;> simp [neg_mulVec]

/-! ## Flat block expansion -/

lemma eval_const {I J : Type} (A : Matrix I J ℂ) (x : e.B → ℂ) :
    (A.map C).map (eval x) = A := by ext; simp

lemma expands_of_colored {S B U V : Type} {W : S → B → ℂ}
    {K : Kernel B V U} {A : Matrix (S × V) (S × U) ℂ}
    (h : ∀ i j, blk A i j ≠ 0 → W i = W j ∧
      ∃ (t : K.Tag) (c : ℂ), blk A i j = c • (K.ker t).map (eval (W j))) :
    Expands W K A := by
  classical
  have he (i j : S) : ∃ f : K.Tag → ℂ, (∀ t, f t ≠ 0 → W i = W j) ∧
      ∀ v u, blk A i j v u = ∑ t, f t * eval (W i) (K.ker t v u) := by
    by_cases hz : blk A i j = 0
    · exact ⟨fun _ => 0, by simp, by simp [hz]⟩
    obtain ⟨hw, t, c, hb⟩ := h i j hz
    exact ⟨fun x => if t = x then c else 0, fun _ _ => hw, by simp [hb, ite_mul, hw]⟩
  choose f hf heq using he
  exact ⟨fun t => Matrix.of (fun i j => f i j t), fun t i j => hf i j t, heq⟩

lemma flat_poly (m : e.Machine ℂ) (P : GL e.B ℂ) {r} (t : e.Tile r) (a) :
    ∃ Q : e.PBlock, (∀ i j, (Q i j).totalDegree ≤ e.deg) ∧
      ∀ W, Q.map (eval W) = flatBlock m P t W a := by
  cases a
  case pulse b =>
    refine ⟨shiftPoly (glCast ℂ t.frame)⁻¹.val b (fun i => t.carry i), ?_, ?_⟩
    · intro i j
      exact ((shiftPoly_deg ..).row i j).trans (by simpa using i.le)
    · intro W
      rw [eval_shiftPoly, flatBlock, Tile.addend, smul_signed, gsmul]
  all_goals
    simp only [flatBlock]
    refine ⟨Matrix.map _ C, ?_, fun W => eval_const _ W⟩
    simp

namespace Net
variable {w : e.WorldData} {R : ℝ} (f : Net w R) {m : e.Machine ℂ}

lemma opcode_expands (l : Lifts m R) (hm : f.Local m) (a) :
    ∃ K : Kernel e.B e.MonIdx e.MonIdx, K.LowDeg e.deg ∧
      K.size = Fintype.card (e.Tile (7 * R)) ∧
      Expands (fun s => l.point (w.P false) s.1.tag) K (worn f.flat m.op a) := by
  choose Q hq he using fun t : e.Tile (7 * R) => flat_poly m (w.P false) t a
  refine ⟨⟨_, Q⟩, hq, rfl, expands_of_colored ?_⟩
  intro i j h
  obtain ⟨hw, t, c, hb⟩ := f.flat_colored l hm a i j h
  rw [← he] at hb
  exact ⟨congrArg _ hw, t, c, hb⟩

lemma flat_expands (l : Lifts m R) (hm : f.Local m) :
    ∃ K : Kernel e.B e.MonIdx e.MonIdx, K.LowDeg (e.recipe.length * e.deg) ∧
      K.size = (Fintype.card (e.Tile (7 * R))) ^ e.recipe.length ∧
      Expands (fun s => l.point (w.P false) s.1.tag) K
        (twist (f.flat false) (f.flat false) m.full) := by
  rw [twist_full]
  generalize e.recipe = li
  induction li with
  | nil =>
    simp only [List.length_nil, zero_mul, pow_zero, List.map_nil, List.prod_nil]
    exact ⟨Kernel.constant _ 1, Kernel.constant_lowDeg _ _, Kernel.size_constant .., Expands.one⟩
  | cons a li ih =>
    obtain ⟨K, dk, sk, hk⟩ := f.opcode_expands l hm a
    obtain ⟨L, dl, sl, hl⟩ := ih
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm _ e.deg]
    exact ⟨_, dk.mul dl, by rw [Kernel.size_mul, sk, sl, pow_succ'], hk.mul hl⟩

end Net

/-! ## Zero-label family and slicing by sample -/

abbrev Points (e : Layout) := e.SampleIdx → e.B → ℂ

/-- Run a machine with zero labels, de Rham samples a linear image of point samples. -/
def Machine.playfield (m : e.Machine ℂ) (N : Matrix e.B e.B ℂ) (W : e.Points) :
    e.Machine ℂ :=
  { m with tagLabel := 0
           η := fun i => N *ᵥ W i }

def Slices (k : ℕ) (A : e.Points → e.FullMat ℂ) : Prop :=
  ∀ u v : e.Aux, ∃ Q : e.PBlock,
    BlockDeg k Q ∧
    ∀ W i j, blk (A W) (form i u) (form j v) =
      if i = j then Q.map (eval (W j)) else 0

lemma Slices.mul {k l} {A B : e.Points → e.FullMat ℂ}
    (hA : Slices k A) (hB : Slices l B) : Slices (k+l) (fun W => A W * B W) := by
  intro u v
  choose P dp hp using fun w => hA u w
  choose Q dq hq using fun w => hB w v
  refine ⟨∑ w, P w * Q w, BlockDeg.sum (fun w => (dp w).mul (dq w)), ?_⟩
  intro W i j
  rw [blk_mul, sum_sector, Finset.sum_comm]
  simp only [hp, hq, hMul_ite, Matrix.mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split
  · simp only [← RingHom.mapMatrix_apply, _root_.map_sum, _root_.map_mul]
  · simp

/-- Criterion with support given by a predicate on auxiliaries. -/
lemma slices_of {k} {A : e.Points → e.FullMat ℂ}
    (h : ∀ u v : e.Aux, ∃ (p : Prop) (_ : Decidable p) (Q : e.PBlock),
      BlockDeg k Q ∧
      ∀ W i j, blk (A W) (form i u) (form j v) =
        if i = j ∧ p then Q.map (eval (W j)) else 0) :
    Slices k A := by
  intro u v
  obtain ⟨p, _, Q, dq, hq⟩ := h u v
  by_cases hp : p
  · exact ⟨Q, dq, by simp [hq, hp]⟩
  · exact ⟨0, BlockDeg.zero, by simp [hq, hp]⟩

lemma form_eq_iff (i j : e.SampleIdx) (u v) :
    form i u = form j v ↔ i = j ∧ u = v :=
  (e.sectorEquiv.symm.injective.eq_iff (a := (i,u)) (b := (j,v))).trans (by simp)

lemma slices_one : Slices 0 (fun _ : e.Points => 1) := by
  apply slices_of
  intro u v
  refine ⟨u = v, inferInstance, Matrix.map 1 C, BlockDeg.base 1 ?_, ?_⟩
  · intro i j h
    have : i = j := by by_contra he; simp [he] at h
    subst i; exact le_rfl
  · intro W i j
    simp only [blk_one, form_eq_iff, eval_const]

instance k_pos : NeZero e.k := by
  have : (0:ℝ) < e.k := (Real.exp_pos _).trans_le e.valid.k_ge
  exact ⟨by exact_mod_cast this.ne'⟩

instance deg_pos : NeZero (e.D e.B) := by
  constructor
  have hb := e.valid.b_pos
  have hk := NeZero.pos e.k
  unfold Config.D
  positivity

namespace Machine
variable (m : e.Machine ℂ) (N : Matrix e.B e.B ℂ)

lemma slices_write : Slices 0 (fun W => (m.playfield N W).op .write) := by
  apply slices_of
  intro u v
  refine ⟨u = v, inferInstance, (writeMat m.ctl.pen).map C,
    BlockDeg.base _ (fun _ _ h => degree_le_of_affMat h), ?_⟩
  intro W i j
  simp only [op, blk_routed, Equiv.Perm.one_apply, form_eq_iff, eval_const]
  rfl

lemma slices_scan (b a) : Slices 0 (fun W => (m.playfield N W).op (.scan b a)) := by
  apply slices_of
  intro u v
  refine ⟨u = v, inferInstance, (m.scanMat b a (form (fun _ => 0) v)).map C,
    BlockDeg.base _ (fun _ _ h => degree_le_of_affMat h), ?_⟩
  intro W i j
  simp only [op, blk_routed, Equiv.Perm.one_apply, form_eq_iff, eval_const]
  rfl

lemma slices_pulse (b) : Slices 1 (fun W => (m.playfield N W).op (.pulse b)) := by
  apply slices_of
  intro u v
  let v' := aux ((m.playfield N 0).pulsePerm b (form (fun _ => 0) v))
  refine ⟨u = v', inferInstance, shiftPoly N b 0, shiftPoly_deg N b 0, ?_⟩
  intro W i j
  have e' : (m.playfield N W).pulsePerm b (form j v) = form j v' := rfl
  simp only [op, blk_routed, e', form_eq_iff, eval_shiftPoly, add_zero]
  rfl

variable {m} {w : e.WorldData} {R : ℝ} {f : Net w R}
    (h : m.move = f.move)
include h

lemma slices_step (s a) : Slices 0 (fun W => (m.playfield N W).op (.step s a)) := by
  apply slices_of
  intro u v
  let t : e.SampleIdx := fun _ => 0
  let P := blk (m.move s a) (form t u).2 (form t v).2
  refine ⟨(form t u).1 = (form t v).1, inferInstance, P.map C, BlockDeg.base _ ?_, ?_⟩
  · intro i j hp
    unfold P at hp
    rw [h, Net.blk_move, Matrix.smul_apply, smul_eq_mul] at hp
    exact degree_le_of_affMat (right_ne_zero_of_mul hp)
  · intro W i j
    have e' : (form i u).1 = (form j v).1 ↔ i = j ∧ (form t u).1 = (form t v).1 := by
      simp [form]
    simp only [op, blk_copied, e', eval_const]
    rfl

lemma slices_sweep (b) : Slices 0 (fun W => (m.playfield N W).run (e.sweepList b)) := by
  unfold sweepList
  generalize (Finset.univ : Finset e.B).toList = li
  induction li with
  | nil => exact slices_one
  | cons a li ih =>
    exact (slices_step N h true a).mul
      ((slices_scan m N b a).mul ((slices_step N h false a).mul ih))

lemma slices : Slices 2 (fun W => (m.playfield N W).full) := by
  simp only [full, recipe, run_append, run_cons, run_nil, mul_one]
  exact (((((slices_write m N).mul (slices_pulse m N true)).mul
    (slices_sweep N h true)).mul (slices_pulse m N false)).mul
    (slices_sweep N h false)).mul (slices_write m N)

end Machine

/-! ## Resampling the clean slices -/

open MatrixApprox

/-- Smaller degree, also the number of useful grid points per axis. -/
def edge (e : Layout) : ℕ := 20 * Fintype.card e.B * e.k

lemma deg_eq (e : Layout) : e.deg = 10 * e.edge := by unfold deg Config.D edge; ring

abbrev SubSamples (e : Layout) := e.B → Fin e.edge

def front1 (e : Layout) : Fin e.edge ↪ Fin e.deg :=
  Fin.castLEEmb (by rw [e.deg_eq]; omega)

def front (e : Layout) : e.SubSamples ↪ e.SampleIdx where
  toFun i := e.front1 ∘ i
  inj' _ _ h := funext (fun _ => e.front1.injective (congrFun h _))

def keep (e : Layout) : Finset e.SampleIdx := Finset.univ.map e.front

lemma front_kept (e : Layout) (i) : e.front i ∈ e.keep := by
  simp [keep]

/-- Grid points at log-scale `h`. -/
def Lattice (h : ℝ) (W : e.Points) : Prop :=
  ∃ z : e.B → Fin e.deg → ℂ, (∀ b, Grid.Tame h (z b)) ∧ W = fun i b => z b (i b)

namespace Lattice
variable {W : e.Points} {h : ℝ}

lemma mono (hw : Lattice h W) {r} (hr : h ≤ r) : Lattice r W := by
  obtain ⟨z, hz, he⟩ := hw
  exact ⟨z, fun b => (hz b).mono hr, he⟩

lemma bound (hw : Lattice h W) (i) : VecSmall h (W i) := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact fun b => (hz b).norm_le _

lemma exists_standard (e : Layout) : ∃ W : e.Points, Lattice e.deg W :=
  ⟨_, (show Lattice _ (fun i b => ((i b).val : ℂ)) from
    ⟨_, fun _ => Grid.tame_natCast _, rfl⟩)⟩

lemma small_grid (hw : Lattice h W) :
    ∃ z : e.B → Fin e.edge → ℂ,
      (∀ b, Grid.Tame h (z b)) ∧ ∀ i, W (e.front i) = fun b => z b (i b) := by
  obtain ⟨z, hz, rfl⟩ := hw
  exact ⟨fun b => z b ∘ e.front1, fun b =>
    ⟨(hz b).nonneg, fun _ => (hz b).norm_le _,
      fun _ _ ne => (hz b).sep _ _ (e.front1.injective.ne ne)⟩, fun _ => rfl⟩

lemma solves (hw : Lattice h W) {d} (hd : d < e.edge) :
    Compiler.Samples.Resolves d (Fintype.card e.B * (((d:ℝ)+1) * (2*h+3))) (W ∘ e.front) := by
  obtain ⟨z, hz, he⟩ := hw.small_grid
  rw [Function.comp_def]
  simp_rw [he]
  exact Compiler.Samples.resolves_grid hz (by simpa)

lemma resampling {Y : e.Points} (hw : Lattice h W) (hy : Lattice h Y) (hh : 1 ≤ h) :
    ∃ L R : Matrix e.SampleIdx e.SampleIdx ℂ,
      MatSmall ((e.deg:ℝ)^6*h) L ∧ MatSmall ((e.deg:ℝ)^6*h) R ∧
      ∀ f : e.Coeff, f.totalDegree ≤ e.deg / 2 → ∀ i j,
        ∑ t, L i t * eval (W t) f * R t j =
          if j ∈ e.keep ∧ i = j then eval (Y i) f else 0 := by
  have hl : 20 * Fintype.card e.B ≤ e.edge :=
    Nat.le_mul_of_pos_right _ (NeZero.pos _)
  have hs := e.valid.b_pos
  have hd := e.deg_eq
  obtain ⟨z, hz, he⟩ := hw
  obtain ⟨y, hy, he'⟩ := hy.small_grid
  obtain ⟨A, B, ha, hb, hab⟩ := Mobile.resample (by omega) (by omega) hh (by omega) hz hy
  let L : Matrix e.SampleIdx e.SampleIdx ℂ :=
    Matrix.of fun i t => Function.extend e.front (fun j => A j t) (fun _ => 0) i
  let R : Matrix e.SampleIdx e.SampleIdx ℂ :=
    Matrix.of fun t i => Function.extend e.front (B t) (fun _ => 0) i
  have ba i t : L (e.front i) t = A i t :=
    e.front.injective.extend_apply (fun j => A j t) (fun _ => 0) i
  have bb i t : R t (e.front i) = B t i :=
    e.front.injective.extend_apply (B t) (fun _ => 0) i
  have za i (hi : ¬∃ j, e.front j = i) t : L i t = 0 :=
    Function.extend_apply' (fun j => A j t) (fun _ => 0) i hi
  have zb i (hi : ¬∃ j, e.front j = i) t : R t i = 0 :=
    Function.extend_apply' (B t) (fun _ => 0) i hi
  refine ⟨L, R, ?_, ?_, ?_⟩
  · intro i t
    by_cases hi : ∃ j, e.front j = i
    · obtain ⟨i, rfl⟩ := hi; rw [ba]; exact ha i t
    · rw [za i hi, norm_zero]; positivity
  · intro t i
    by_cases hi : ∃ j, e.front j = i
    · obtain ⟨i, rfl⟩ := hi; rw [bb]; exact hb t i
    · rw [zb i hi, norm_zero]; positivity
  · intro f hf i j
    by_cases hj : ∃ a, e.front a = j
    · obtain ⟨j, rfl⟩ := hj
      by_cases hi : ∃ a, e.front a = i
      · obtain ⟨i, rfl⟩ := hi
        simp [ba, bb, he, he', front_kept, hab f hf]
      · have : i ≠ e.front j := fun h => hi ⟨j,h.symm⟩
        simp [za i hi, this]
    · have : j ∉ e.keep := by simp [keep]; exact fun a ha => hj ⟨a,ha⟩
      simp [zb j hj, this]

end Lattice

/-- Equality in the output rows of interest. -/
def LowRows (A B : e.FullMat ℂ) : Prop :=
  ∀ i j m n, m.val.degree ≤ 2 * e.edge → blk A i j m n = blk B i j m n

lemma Slices.mix {A : e.Points → e.FullMat ℂ} (ha : Slices 2 A)
    {W Y : e.Points} {h : ℝ} (hh : 1 ≤ h)
    (hw : Lattice h W) (hy : Lattice h Y) :
    ∃ L R : Matrix e.SampleIdx e.SampleIdx ℂ,
      MatSmall ((e.deg:ℝ)^6*h) L ∧ MatSmall ((e.deg:ℝ)^6*h) R ∧
      LowRows (mixer L * A W * mixer R) (A Y * mask e.keep) := by
  obtain ⟨L, R, hl, hr, he⟩ := hw.resampling hy hh
  refine ⟨L, R, hl, hr, ?_⟩
  suffices ∀ i j u v (m n : e.MonIdx), m.val.degree ≤ 2 * e.edge →
      blk (mixer L * A W * mixer R) (form i u) (form j v) m n =
      blk (A Y * mask e.keep) (form i u) (form j v) m n from
    fun s t => this s.1.tag t.1.tag (aux s) (aux t)
  intro i j u v m n hm
  obtain ⟨Q, dq, hq⟩ := ha u v
  rw [mixer_right, blk_mask]
  simp only [form_tag, mixer_left, hq, smul_ite, smul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, mul_comm (R _ _)]
  rw [he (Q m n) ((dq.row m n).trans (by have := e.deg_eq; omega))]
  by_cases h : j ∈ e.keep
  · by_cases hij : i = j <;> simp [h, hij]
  · simp [h]

end OAI.NumberTheory.Transcendence.Mobile.Layout
