module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Imprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aligned
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! # Aligning imprints -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open ArithmeticGeometry.Langlands Langlands
open Langlands.AG Space CategoryTheory Filter Langlands.Witt

noncomputable section

variable {I : Type} {G : Ground} {F : FieldOver G} {U : UFrame I}
  {δ : I → ℝ}

lemma coeff_bound {x : F.W} {s : ℝ} (h : x ∈ F.osc.bracket s) (i : ℕ) :
    ‖x.coeff i‖ ≤ Real.exp (-s) := by
  have hx := Witt.mem_bracket.mp h i
  rw [← WittVector.digit_pow,NormPowClass.norm_pow_eq]
  have hx' : ‖x.digit i‖ ≤ Real.exp (-s) := by
    unfold Deep pRad at hx
    have hp : (1:ℝ) < G.p := by exact_mod_cast (Fact.out : G.p.Prime).one_lt
    rwa [Real.rpow_def_of_pos (by positivity),mul_neg,mul_div_cancel₀ _ (Real.log_pos hp).ne'] at hx
  refine le_trans ?_ hx'
  exact (pow_le_pow_of_le_one (norm_nonneg _) (x.digit i).property
    (show 1 ≤ G.p ^ i from pow_pos (Fact.out : G.p.Prime).pos i)).trans_eq (pow_one _)

public lemma Imprint.dark (M : Imprint F U) (hδ : Tendsto δ U.f atTop)
    (x : I → unitBall F.K) (h : ∀ᶠ i in U.f, ‖x i‖ ≤ Real.exp (-δ i)) :
    M.send (U.cls x) = 0 := by
  apply (M.kills x).mpr
  intro ε hε
  filter_upwards [h,hδ.eventually (eventually_gt_atTop (-Real.log ε))] with i hi gi
  exact hi.trans_lt ((Real.exp_lt_exp.mpr (neg_lt.mp gi)).trans_eq (Real.exp_log hε))


variable {l : ℕ∞}

lemma coeff_ink (M : Imprint F U) (hδ : Tendsto δ U.f atTop)
    (x : G.Jet l (UFrame.PowAlg I F.ring)) (y : I → G.Jet ⊤ F.ring)
    (h : ∀ᶠ i in U.f, G.jetMap l (UFrame.proj _ i) x = JetRing.lower le_top (y i))
    (hy : ∀ᶠ i in U.f, G.unjet _ (y i) ∈ F.osc.bracket (δ i)) :
    G.jetMap l (U.ult _ ≫ M.send) x = 0 := by
  apply JetRing.ext
  intro j hj
  rw [Ground.jetMap,JetRing.coeff_zero,JetRing.coeff_map]
  apply (ConcreteCategory.bijective_of_isIso (core.proj G.p M.S)).1
  rw [map_zero]
  refine (ConcreteCategory.congr_hom (core.map_proj G.p _) _).trans ?_
  apply M.dark hδ
  filter_upwards [h,hy] with i hi yi
  have eq := ConcreteCategory.congr_hom (core.map_proj G.p (UFrame.proj F.ring i))
    (x.coeff j hj)
  suffices t : (UFrame.proj F.ring i) (core.proj _ _ (x.coeff j hj)) =
      (G.unjet _ (y i)).coeff j from
    (le_of_eq (congrArg (fun a : unitBall F.K => ‖a‖) t)).trans (coeff_bound yi j)
  refine eq.symm.trans ?_
  have hi' := congrArg (fun a => JetRing.coeff a j hj) hi
  rw [Ground.jetMap,JetRing.coeff_map,JetRing.coeff_lower] at hi'
  refine (congrArg (core.proj _ _) hi').trans ?_
  obtain ⟨a,ha⟩ := JetRing.of_surjective (y i)
  rw [← ha,JetRing.coeff_of,G.unjet_of,WittVector.map_coeff]
  rfl

lemma gauge_ink (M : Imprint F U) (hδ : Tendsto δ U.f atTop)
    {n : ℕ} {E : Type}
    (x y : Gauge n E (G.Jet l (UFrame.PowAlg I F.ring)))
    (a b : I → Gauge n E (G.Jet ⊤ F.ring))
    (h : ∀ᶠ i in U.f,
      Gauge.map (G.jetMap l (UFrame.proj _ i)) x = Gauge.map (JetRing.lower le_top) (a i) ∧
      Gauge.map (G.jetMap l (UFrame.proj _ i)) y = Gauge.map (JetRing.lower le_top) (b i) ∧
      Gauge.Congr (F.osc.bracket (δ i))
        (Gauge.map (G.unjet _) (a i)) (Gauge.map (G.unjet _) (b i))) :
    Gauge.map (G.jetMap l (U.ult _ ≫ M.send)) x =
      Gauge.map (G.jetMap l (U.ult _ ≫ M.send)) y := by
  apply Gauge.matrix_injective
  funext e j k
  change (G.jetMap l _) _ = (G.jetMap l _) _
  rw [← sub_eq_zero,← map_sub]
  apply coeff_ink M hδ _ (fun i => (a i).matrix e j k - (b i).matrix e j k)
  · filter_upwards [h] with i hi
    rw [map_sub,map_sub]
    exact congrArg₂ _ (congrArg (fun g => Gauge.matrix g e j k) hi.1)
      (congrArg (fun g => Gauge.matrix g e j k) hi.2.1)
  · filter_upwards [h] with i hi
    rw [map_sub]
    exact Gauge.congr_iff.mp hi.2.2 e j k

public lemma Imprint.ink {R : Roster} {F : FieldOver R.toGround} {S : Shape R}
    (M : Imprint F U) (hδ : Tendsto δ U.f atTop)
    {a b : I → Pilot S F} {x y : S.atlas l (U.up F.ring)}
    (hx : U.Rep x (fun i => (S.forget le_top).app (a i).data))
    (hy : U.Rep y (fun i => (S.forget le_top).app (b i).data))
    (h : ∀ᶠ i in U.f, Pilot.Aligned (δ i) (a i) (b i)) :
    (S.atlas l).map M.send x = (S.atlas l).map M.send y := by
  obtain ⟨x,rfl,hx⟩ := hx
  obtain ⟨y,rfl,hy⟩ := hy
  rw [← Space.map_comp, ← Space.map_comp]
  funext j
  apply Profile.VertexData.ext
  · intro k
    apply gauge_ink M hδ _ _ (fun i => ((a i).data j).before k)
      (fun i => ((b i).data j).before k)
    filter_upwards [h,hx,hy] with i hi u v
    exact ⟨congrArg (fun z => (z j).before k) u, congrArg (fun z => (z j).before k) v,
      (hi.matrices j).before k⟩
  · apply gauge_ink M hδ _ _ (fun i => ((a i).data j).last)
      (fun i => ((b i).data j).last)
    filter_upwards [h,hx,hy] with i hi u v
    exact ⟨congrArg (fun z => (z j).last) u, congrArg (fun z => (z j).last) v,
      (hi.matrices j).last⟩

end
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
