/-
This extends the cusp comparison argument for thermal activation in
*Arithmetic estimates* §F and *p-adic Schanuel* appendix.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.FiniteTemperature
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.PhaseShift
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MatrixControls
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.Perfectness
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.LiftedPrices
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.HigherShiftProof

/-!
# Shift proof

Peel signs by recursion to handle site-variation; settle remainder
exactly by splitting on X. Reuses/adapts CameraProof, Redemption etc.

-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena Filter
open scoped unitInterval NNReal Topology

namespace CuspComparison
namespace Iris
open GateCosts OAI.NumberTheory.Transcendence.Schanuel ComplexGL
open scoped Alphabet

variable [OriginalSpaceLaws] [Digit] {F : ThermalInput} [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  {n : ℕ} {X Q : Type} [Alphabet X] [Fintype X]
  [Fintype Q] [DecidableEq Q] [Nonempty Q] [F.Admit Q]
  {z : Frame F n → X → ℂ} {w : Frame F n → Q → ℂ} {c d : ℝ}

@[expose] public def Limits {α : Type} (c : ℝ) (z : Frame F n → α → ℂ) :=
  0 ≤ c ∧ ∀ t x, ‖z t x‖ ≤ c

variable (B : Parts F n Q)

include B in
omit [OriginalSpaceLaws] [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.Admit Q] in
public lemma bound (zc : Limits c z) (wd : Limits d w) :
    GateCosts.Ceiling (gate z w) n (2*(c*d)) := by
  have cd := mul_nonneg zc.1 wd.1
  have h j i : drift (gate z w j) i ≤ 2*(c*d) * F.unit n := by
    have := F.b_pos i
    have : Nonempty (Site F n i) := ⟨⟨0, by unfold pageLen; positivity⟩⟩
    rw [mul_comm]
    refine ((B.bars X).rms _ _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num) ?_ (by positivity) (by norm_num))
        (F.unit_pos n).le)
    exact Real.sqrt_le_iff.mpr ⟨cd, Finset.expect_le Finset.univ_nonempty fun _ _ =>
      Finset.expect_le Finset.univ_nonempty fun _ _ => pow_le_pow_left₀ (norm_nonneg _)
        ((norm_mul ..).trans_le (mul_le_mul (zc.2 ..) (wd.2 ..) (norm_nonneg _) zc.1)) _⟩
  have l j : Light (gate z w j) := ⟨_, .of_forall (h j)⟩
  exact .constant l fun j => (div_le_iff₀ (F.unit_pos _)).mpr
    (le_of_tendsto' (l j).tendsto (h j))

section
variable (u : ℝ) (x : F.room (F.old X))
abbrev tint (w : Frame F n → Q → ℂ) (z : Frame F n → X → ℂ) :=
  (optic F X Q n).Deal (x ⊠ frost F Q u) (gate z w)

variable (P : Prices F)
include P B in
lemma uniform (v : Frame F n → ℂ) (hc : 0 ≤ c) (hv : ∀ t, ‖v t‖ ≤ c)
    (wd : Limits d w) : tint u x w (fun t _ => v t) (2*(c*d)) := by
  let z t (_ : X) := v t
  let g : FourierGates (Page F n Q) := fun j i =>
    spread F n i fun s => OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.wave fun q => F.k * (v (j,⟨i,s⟩) * w (j,⟨i,s⟩) q)
  have form j : gate z w j = Tube.blocks (fun i _ => g j i) :=
    funext fun i => mail_block _ i
  have e : gate z w = FourierGates.both 1 g := funext fun j =>
    (form j).trans (funext fun i => block_const (g j i))
  have same j : drift (gate z w j) = drift (g j) := by
    funext i
    rw [form, drift_blocks]
    simp only [drift,sd,center, ← Finset.univ_product_univ, Finset.expect_product,
      Fintype.expect_const]

  have lim : GateCosts.Ceiling g n (2*(c*d)) := by
    simpa only [GateCosts.Ceiling,Light,peak,same] using
      (bound B (z := z) ⟨hc,fun t _ => hv t⟩ wd)
  show (optic F X Q n).Deal _ (gate z w) _
  rw [e]
  exact Cart.Deal.right (d := black F n X)
    ((P.fourierGateBounds.quantum _ _ _ ((P.ice Q).snow n u)).matched g _ lim) x

variable (O : JointTest)

include O P B in
lemma signs (h : LowerHere x u) (wd : Limits d w) (hw : ∀ t, EvenList (w t))
    (v : Frame F n → ℂ) (hc : 0 ≤ c) (hv : ∀ t, ‖v t‖ ≤ c)
    (hz : ∀ t a, z t a = v t ∨ z t a = -v t) : tint u x w z (2*(c*d)) := by
  classical
  let z' t (_ : X) := v t
  have perms (t a) : ∃ e : Equiv.Perm Q, ∀ q, z t a * w t q = v t * w t (e q) := by
    rcases hz t a with k|k
    · exact ⟨.refl _, by simp [k]⟩
    · obtain ⟨e,he⟩ := hw t
      exact ⟨e,by simp [k,he]⟩
  choose e k using perms
  choose g elite gcon using fun t a => twisted (Uni.perm (e t a).symm)
  let p : FourierGates (fun _ : F.J => F.page n X ◇ F.page n Q) :=
    fun j => mail (localize fun s => g (j,s))
  have free : (optic F X Q n).Deal (x ⊠ frost F Q u) p 0 := by
    obtain ⟨b,rfl,lh⟩ := h
    let := groupFor X
    have host := (O F n X).basic b u lh
    have deal := ((O F n X).run _ _ _ _ _ host).slots Q _ _ ((P.ice Q).snow n u)
      (fun j i s => g (j,⟨i,s⟩)) (fun _ _ _ _ => elite ..)
    exact deal
  have con : p * gate z' w * p⁻¹ = gate z w := by
    funext j
    simp only [p,gate,Pi.mul_apply,Pi.inv_apply, ← map_inv, ← map_mul]
    apply congrArg
    funext slot₀
    simp only [Pi.mul_apply, Pi.inv_apply, localize, verse, gcon, perm_conj, wire_wave]
    apply congrArg
    funext q
    simpa [GateCosts.slot,z'] using congrArg (fun r : ℂ => F.k * r)
      (k (j,(GateCosts.slot slot₀).1) (GateCosts.slot slot₀).2 q).symm
  have paid : tint u x w z' _ := uniform B u x P v hc hv wd
  simpa only [zero_add,add_zero,con] using (free.mul paid).mul free.inv

lemma tint.plus {u x} {y : Frame F n → X → ℂ} {a b}
    (p : tint u x w z a) (q : tint u x w y b) : tint u x w (z+y) (a+b) := by
  have e : gate (z+y) w = gate z w * gate y w := by
    funext j
    simp only [gate,Pi.mul_apply, ← map_mul]
    apply congrArg
    funext
    simp only [Pi.mul_apply,verse, ← wave_add]
    apply congrArg
    funext
    simp [localize,add_mul,mul_add]
  unfold tint
  rw [e]
  exact Cart.Deal.mul p q

lemma tint.convert {u x} {y : Frame F n → X → ℂ} {a b}
    (p : tint u x w z a) (e : ∀ t k, y t k = z t k) (h : a ≤ b) :
    tint u x w y b := by
  rw [funext₂ e]
  exact Cart.Deal.weaken p h

open Classical
variable (h : LowerHere x u) (wd : Limits d w) (hw : ∀ t, EvenList (w t))
include O P B h wd hw

lemma rough (zc : Limits c z) (s : Finset X) :
    tint u x w (fun t k => if k ∈ s then z t k else 0) (s.card * (2*(c*d))) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using uniform B u x P (fun _ => 0) (le_refl 0) (by simp) wd
  | @insert a s ha ih =>
    let v t := z t a / 2
    have hc := div_nonneg zc.1 (by norm_num : (0:ℝ) ≤ 2)
    have hv t : ‖v t‖ ≤ c/2 := by simpa [v] using div_le_div_of_nonneg_right (zc.2 t a) (by norm_num : (0:ℝ) ≤ 2)
    refine ((ih.plus (uniform B u x P v hc hv wd)).plus
      (signs (z := fun t k => if k = a then v t else -v t) B u x P O h wd hw v hc hv
        (fun t k => by split <;> simp))).convert ?_ ?_
    · intro t k
      by_cases e : k = a
      · simp [e,ha,v]
      · simp [e]
    · rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)

lemma peel (e : ℂ) (he : ‖e‖ = 1) (y : Frame F n → X → ℝ) (hc : 0 ≤ c)
    (hy : ∀ t k, |y t k| ≤ c) (m : ℕ) :
    tint u x w (fun t k => y t k * e) ((1 + Fintype.card X / (2:ℝ)^m) * (2*(c*d))) := by
  induction m generalizing y c with
  | zero =>
    have dc := mul_nonneg hc wd.1
    refine (rough (z := fun t k => y t k * e) B u x P O h wd hw
      ⟨hc,by simpa [he] using hy⟩ (Finset.univ)).convert (by simp) ?_
    simp only [pow_zero, div_one, Finset.card_univ]
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  | succ m ih =>
    let p t k := if 0 ≤ y t k then c/2 else -(c/2)
    have hc' : 0 ≤ c/2 := by positivity
    have rem t k : |y t k - p t k| ≤ c/2 := by
      unfold p
      split_ifs with hi <;> rw [abs_le] <;> constructor <;> linarith only [abs_le.mp (hy t k), hi]
    have r := ih (fun t k => y t k - p t k) hc' rem
    refine (r.plus (signs (z := fun t k => p t k * e) B u x P O h wd hw
      (fun _ => ((c/2:ℝ):ℂ) * e) hc' (fun t => by rw [norm_mul,he,mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc'])
      (fun t k => by unfold p; split <;> simp))).convert ?_ ?_
    · simp [sub_mul]
    · rw [pow_succ]
      exact le_of_eq (by ring)

public lemma quarter (zc : Limits c z) : color z w u x ≤ 4*c*d := by
  have lim : Tendsto (fun m : ℕ => (1 + Fintype.card X / (2:ℝ)^m) * (2*(c*d)))
      atTop (𝓝 (2*(c*d))) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (Fintype.card X:ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt
        (by norm_num : (1:ℝ)<2)))).mul_const (2*(c*d))
  rw [show 4*c*d = 2*(c*d) + 2*(c*d) by ring]
  refine ge_of_tendsto' (lim.add lim) fun m =>
    (show tint u x w z _ from
      ((peel B u x P O h wd hw 1 (by simp) (fun t k => (z t k).re) zc.1
        (fun t k => (Complex.abs_re_le_norm _).trans (zc.2 t k)) m).plus
       (peel B u x P O h wd hw Complex.I (by simp) (fun t k => (z t k).im) zc.1
        (fun t k => (Complex.abs_im_le_norm _).trans (zc.2 t k)) m)).convert (by simp) le_rfl).le

lemma base (zc : Limits c z) : color z w u x ≤ 8*c*d :=
  (quarter B u x P O h wd hw zc).trans (by have hc := zc.1; have := wd.1; gcongr; norm_num)

end

open Viewfinder

variable [TemperatureCalibration.FiniteCalibration.{1}] (P : Prices F) (A : ModelSequence F n X)

include P B in
public lemma move (zc : Limits c z) (wd : Limits d w) (x) (u : ℝ) (s : ℝ≥0)
    {p : Slide F n X} {l r} (h : Shot p l r)
    {Y : Type} {f : X → Y} (hf : Records p f) (hz : ∀ t, Refines f (z t)) :
    (optic F X Q n).Usable (gate z w) ∧
    color z w (u+s) (r.flow s x) ≤ color z w u x := by
  exact pan s x P h u hf
    (fun j i a => OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.wave fun q => F.k * (z (j,i) a * w (j,i) q))
    (fun j i _ _ e => by simp only [hz (j,i) e])
    (bound B zc wd)

include B A P in
lemma lens (O : JointTest) (zc : Limits c z) (wd : Limits d w)
    (sym : ∀ t, EvenList (w t)) : Lens z w c d where
  ceiling := bound B zc wd
  usable := (move B P zc wd (F.beam X 0) 0 0 (A.standard id).1 (A.standard id).2
    fun _ _ _ h => congrArg _ h).1
  lower u x h := base B u x P O h wd sym zc
  move x u s _ _ _ h _ _ hf hz := (move B P zc wd x u s h hf hz).2
  shift a l h s _ f hz := by
    have m := (move B P zc wd (F.R.embed a) l s (A.standard f).1 (A.standard f).2 hz).2
    rw [Ray.flow_map] at m
    have r := m.trans (base B _ _ P O ⟨a,rfl,h⟩ wd sym zc)
    refine ⟨r, ?_⟩
    unfold color Cart.fee at r ⊢
    refine (dist_triangle4_left ..).trans (add_le_add r ?_)
    rw [Cart.dist_act, dist_pack_right, F.R.isometry_embed.dist_eq, dist_comm, Ray.dist_flow,
      Arena.readRay_speed,mul_assoc,two_mul]

end Iris
open GateCosts

public theorem Lenses.of_prerequisites (b : Stripes) [TemperatureCalibration.FiniteCalibration.{1}] (p : GateCosts.Paths)
    (a : Camera) (o : JointTest) : Lenses := by
  intro _ _ F _ _ _ n X Q _ _ _ _ _ _ z w c d hc hd zc wd sym
  exact Iris.lens (b F n Q) (p.prices F) (a.films F n X) o ⟨hc,zc⟩ ⟨hd,wd⟩ sym

end CuspComparison
end OAI.NumberTheory.Transcendence.PeriodBounds
