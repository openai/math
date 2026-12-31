module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Ember
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Stage

/-!
# Variations of a Fourier piece
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Set Filter Topology Module LieAlg
open scoped RealInnerProductSpace

variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {J : Wheel G V} {B : Belt (Stage G)} {x : Stage G}
open scoped Analysis.Langlands.Frobenius

def logR (i : Vertex) (x : Stage G) := Real.log (refR i) + (x i).1

private lemma slope_logR (i : Vertex) (x : Stage G) :
    HasFDerivAt (logR i) (height G i) x :=
  (height G i).hasFDerivAt.const_add _

lemma cd_logR (i : Vertex) : ContDiff ℝ (↑(⊤:ℕ∞)) (logR (G:=G) i) :=
  contDiff_const.add (height G i).contDiff

lemma logR_continuous (i : Vertex) : Continuous (logR (G:=G) i) :=
  (cd_logR i).continuous

lemma exp_logR (i : Vertex) (x : Stage G) : Real.exp (logR i x) = radius i x := by
  rw [logR,Real.exp_add,Real.exp_log (refR_pos i),radius]

variable (i j : Vertex) (s : ℝ) (X : UDual G) (d : ℝ)

def attenuation (x : Stage G) := Real.exp (-logR j x - d * (logR j x - logR i x - s))

lemma attenuation_silk : Silk (attenuation i j s d) x :=
  silk_of (((cd_logR j).neg.sub (contDiff_const.mul
    (((cd_logR j).sub (cd_logR i)).sub contDiff_const))).exp)

lemma attenuation_crank (F : Framed B) (x u) :
    crank B (attenuation i j s d) x u =
      attenuation i j s d x * (d * (u i).1 - (d+1) * (u j).1) := by
  have h := ((slope_logR j x).neg.sub
    ((((slope_logR j x).sub (slope_logR i x)).sub_const s).const_mul d)).exp
  refine (DFunLike.congr_fun h.fderiv (B x u)).trans ?_
  change attenuation i j s d x * (-(B x u j).1 - d * ((B x u j).1 - (B x u i).1)) = _
  rw [F.height,F.height]
  ring

private def light (T : X.Mat) : X.Mat →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := litTrace X T
    map_add' _ _ := by simp [litTrace,add_mul,mul_add]
    map_smul' _ _ := by simp [litTrace,mul_left_comm] }

/-- Fourier piece with an inserted matrix M. -/
def spark (T M : X.Mat) (x : Stage G) :=
  litTrace X T (attenuation i j s d x • (flap X j x * M * cap X i x))

variable (T : X.Mat)

lemma spark_eq (M) (x : Stage G) :
    spark i j s X d T M x = attenuation i j s d x * litTrace X T
      (X.ρ (facing j x)⁻¹ * M * X.ρ (facing i x)) :=
  map_smul (light X T) _ _

lemma spark_null (M) :
    spark i j s X d 0 M = fun _ => 0 := by
  funext; simp [spark,litTrace]

private def socket (x : Stage G) : X.Mat →ₗ[ℝ] ℝ where
  toFun M := spark i j s X d T M x
  map_add' M N := by
    unfold spark
    rw [mul_add,add_mul,smul_add]
    exact map_add (light X T) _ _
  map_smul' c M := by
    unfold spark
    rw [mul_smul_comm,smul_mul_assoc,smul_comm]
    exact map_smul (light X T) _ _

lemma spark_silk (b : ∀ k, Fan B x X k) (M) : Silk (spark i j s X d T M) x :=
  ((attenuation_silk ..).smul (((b j).back.mul silk_const).mul (b i).silk)).lin (light X T)

lemma spark_crank (F : Framed B) (b : ∀ k, Fan B x X k) (u M) :
    crank B (spark i j s X d T M) x u =
      spark i j s X d T (jump X d i j u M) x := by
  have a := (b j).back
  have k := (b i).silk
  have p := a.mul (silk_const (c:=M))
  have q := attenuation_silk (x:=x) i j s d
  refine (crank_lin B (q.smul (p.mul k)) (light X T) u).trans (congrArg (light X T) ?_)
  erw [crank_smul B q (p.mul k),crank_mul B p k,crank_mul B a silk_const,
    crank_const,(b i).forward,(b j).reverse,attenuation_crank _ _ _ _ F]
  simp only [jump,baton,mul_add,add_mul,mul_sub,sub_mul,zero_apply,mul_zero,add_zero,
    mul_smul_comm,smul_mul_assoc,neg_mul,one_mul,mul_one,mul_assoc]
  module

lemma spark_gen [IsCompactLie G] (jumped : Jumps)
    (F : Framed B) (S : Silk B x) (b : ∀ᶠ y in 𝓝 x, ∀ k, Fan B y X k)
    (ang : Angular J) (sq : T ≠ 0 → SquareLaw J X d)
    (g : G) (v : Vertex → V) :
    gen B x (axis G) (cord (yaw J g) v) (drift G v) (spark i j s X d T 1) = 0 := by
  by_cases t : T = 0
  · rw [t,spark_null,gen_const]
  let f := spark i j s X d T
  let L := socket i j s X d T x
  let P := jump X d i j
  have h := b.self_of_nhds
  have e (u M) : crank B (f M) x u = L (P u M) := spark_crank i j s X d T F h u M
  have k (u v) : crank B (crank B (f 1)) x u v = L (P u (P v 1)) := by
    have a : Silk (f 1) x := spark_silk _ _ _ _ _ _ h _
    rw [← crank_eval _ (a.crank S),← e]
    refine DFunLike.congr_fun (crank_congr B ?_) u
    exact b.mono fun _ l => spark_crank i j s X d T F l v _
  change gen _ _ _ _ _ (f 1) = _
  simp only [gen,k,e,← map_smul L,← map_sum,← map_add]
  exact (congrArg L (jumped ang (sq t) g v i j)).trans (map_zero _)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
