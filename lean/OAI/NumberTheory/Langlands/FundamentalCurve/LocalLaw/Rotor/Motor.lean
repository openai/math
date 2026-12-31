module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Zoom.Dust
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor.Tree
public import OAI.NumberTheory.Langlands.Matrix.Frobenius

/-!
# Infinitesimal rotations: zooming at the root

Start from laws for all small `h` and use the rescaled Gram construction.
We record the properties needed: root nontrivial and dust; child formulas;
and exact averaged orthogonality at every scale.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor


open scoped _root_.Matrix.Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius in
abbrev matInner (n : ℕ) : InnerProductSpace ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstance

open Set Filter Topology
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius

namespace MatInner

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

scoped instance : InnerProductSpace ℝ M := matInner n

lemma inner_trace (a b : M) : ⟪a,b⟫ = (star a * b).trace.re := by
  rw [Matrix.trace_mul_comm]
  change ∑ i, ∑ j, (b i j * star (a i j)).re = _
  simp [Matrix.trace,Matrix.mul_apply,Matrix.star_apply]

lemma inner_mul (a b z : M) : ⟪a*z,b⟫ = ⟪z,star a * b⟫ := by
  rw [inner_trace, inner_trace, star_mul, mul_assoc]

end MatInner

open scoped MatInner
variable {G : Type} [Group G] [TopologicalSpace G]
variable {S : UDual G → Prop} {d : UDual G → ℝ}

def δ (i : Node S) (x : Sample S) := dev (x i)

def shift (i : Node S) (X : UDual G) (t : ℝ) (x : Sample S) := A X t (x i)

def gauge (i : Node S) (x : Sample S) := (x i).2

@[fun_prop] lemma δ_cont (i : Node S) : Continuous (δ i) :=
  dev_cont.comp (continuous_apply i)

@[fun_prop] lemma shift_cont (i : Node S) (X : UDual G) (t) : Continuous (shift i X t) :=
  (A_cont X t).comp (continuous_apply i)

@[fun_prop] lemma gauge_cont (i : Node S) : Continuous (gauge i) :=
  (continuous_apply i).snd

lemma shift_zero (i : Node S) (X : UDual G) (x) :
    shift i X 0 x = X.ρ (gauge i x) - 1 := by
  simp [shift,A,gauge]

variable [CompactSpace G]

variable (S d) in
structure Motor where
  Z : Zoom (Sample S)
  η : Key S → ℝ
  pos : ∀ k, 0 < η k
  root : Z.Dust (δ [])
  nonzero : Z.vec (δ []) ≠ 0
  step (i k n) : ∀ x ∈ (Z.m n).support, δ (k::i) x = child d η k (x i)
  ortho {X} (hv : S X) (i j) (z : X.Mat) (n) :
    Z.mass n (fun x => ⟪shift i X (1+d X) x * z,shift j X (-d X) x⟫) = 0

private lemma zoom_root (Z : Zoom (Sample S)) (h : ℕ → ℝ)
    (pos : ∀ n, h n ∈ Ioo 0 (1/2)) (t : Tendsto h atTop (𝓝 0))
    (e : ∀ n, ∀ x ∈ (Z.m n).support, |δ [] x| = h n)
    (w : ∀ n, Z.w n = ((h n)^2)⁻¹) :
    Z.Dust (δ []) ∧ Z.vec (δ []) ≠ 0 := by
  let f : Sample S → ℝ := δ []
  let g x := ‖f x‖^2
  have cf := δ_cont (S := S) []
  have cg : Continuous g := cf.norm.pow 2
  have a n : Z.energy f n = 1 := by
    have q := (Z.m n).congr_support cg (continuous_const (y := h n ^ 2)) (fun x hx =>
      congrArg (· ^ 2) (e n x hx))
    change Z.w n * (Z.m n).expect g = 1
    rw [w,q,Mean.expect_const,inv_mul_cancel₀ (pow_ne_zero _ (pos n).1.ne')]
  have b n : Z.energy g n = h n ^ 2 := by
    have q := (Z.m n).congr_support
      (show Continuous (fun x => ‖g x‖^2) from cg.norm.pow 2)
      (continuous_const (y := (h n ^ 2)^2)) (fun x hx => by
        change |(|δ [] x|)^2| ^ 2 = _
        rw [e n x hx, abs_of_nonneg (sq_nonneg _)])
    change Z.w n * (Z.m n).expect (fun x => ‖g x‖^2) = _
    rw [w,q,Mean.expect_const, pow_two (h n ^ 2), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (pos n).1.ne'),one_mul]
  have lf : Z.Light f := ⟨cf,1,fun n => (a n).le⟩
  have lg : Z.Light g := ⟨cg,_,fun n => (b n).trans_le (pow_le_pow_left₀
    (pos n).1.le (pos n).2.le 2)⟩
  have v : ‖Z.vec f‖^2 = 1 :=
    tendsto_nhds_unique lf.tendsto (by rw [funext a]; exact tendsto_const_nhds)
  have z : ‖Z.vec g‖^2 = (0:ℝ)^2 :=
    tendsto_nhds_unique lg.tendsto (by rw [funext b]; exact (t.pow 2).mono_left (Ultrafilter.of_le _))
  exact ⟨⟨lf,lg,show Z.vec g = 0 by simpa using z⟩,
    show Z.vec f ≠ 0 from fun h => by simp [h] at v⟩

theorem Tree.motor (h : Tree S d) : Nonempty (Motor S d) := by
  obtain ⟨η,pos,l⟩ := h
  obtain ⟨h,_,hp,t⟩ := exists_seq_strictAnti_tendsto' (by norm_num : (0 : ℝ) < 1/2)
  choose m hm using (fun n => l (h n) (hp n))
  let Z : Zoom (Sample S) := ⟨m, fun n => (h n ^ 2)⁻¹, fun n => by positivity⟩
  obtain ⟨r,nz⟩ := zoom_root Z h hp t (fun n => (hm n).root) (fun _ => rfl)
  refine ⟨⟨Z,η,pos,r,nz,fun i k n => (hm n).step i k,?_⟩⟩
  intro X hv i j z n
  simp only [MatInner.inner_mul]
  let F (x : Sample S) := cross d X (x i) (x j)
  let L := innerₗ X.Mat z
  change Z.w n * (m n).expect (fun x => L (F x)) = 0
  rw [← Mean.dual_cen, show (m n).cen F = 0 from (hm n).ortho X hv i j,map_zero,mul_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Rotor
