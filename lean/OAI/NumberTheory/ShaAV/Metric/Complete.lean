module
public import OAI.NumberTheory.ShaAV.Metric.Aff
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Contraction principle in a chordal ball

A closed ball of radius <1 at a nonarchimedean world embeds isometrically
as a closed subset of an affine space over a complete field.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.PV

variable (X : PV)

private lemma closed_aff {F : Type*} [NontriviallyNormedField F]
    (e : ℂ ≃+* F) (i : X.ι) :
    _root_.IsClosed ((fun x => e ∘ X.aff x i) '' {x | X.coord x i ≠ 0}) := by
  apply isClosed_of_closure_subset
  intro z hz
  let u := e.symm ∘ z
  have he : e ∘ u = z := funext fun j => e.apply_symm_apply _
  have hi : u i = 1 := by
    apply e.injective
    rw [map_one, show e (u i) = z i from congrFun he _]
    exact closure_minimal (t := {z : X.ι → F | z i = 1})
      (by rintro _ ⟨x,hx,rfl⟩; simpa [aff] using congrArg e (div_self hx))
      (isClosed_eq (show Continuous (fun z : X.ι → F => z i) from continuous_apply i) continuous_const) hz
  have hn : u ≠ 0 := by intro h; simp [h] at hi
  have hv (d : ℕ) (P : MvPolynomial X.ι ℂ) (hd : P.IsHomogeneous d)
      (hp : ∀ x, P.eval (X.coord x) = 0) : P.eval u = 0 := by
    apply e.injective
    change e.toRingHom _ = e.toRingHom _
    rw [MvPolynomial.map_eval, map_zero, show e.toRingHom ∘ u = z from he]
    refine closure_minimal (t := {z | (P.map e.toRingHom).eval z = 0}) ?_
      (isClosed_eq (MvPolynomial.continuous_eval _) continuous_const) hz
    rintro _ ⟨x,-,rfl⟩
    change (P.map e.toRingHom).eval (e.toRingHom ∘ X.aff x i) = 0
    rw [← MvPolynomial.map_eval, X.aff_eq_inv_smul, hd.eval_smul, hp, mul_zero, map_zero]
  obtain ⟨x,c,hx⟩ := X.cut_smul hn hv
  rw [hx, Pi.smul_apply, smul_eq_mul] at hi
  have hxi : X.coord x i ≠ 0 := by intro h; simp [h] at hi
  refine ⟨x, hxi, ?_⟩
  have hu : X.aff x i = u := by
    rw [hx, X.aff_eq_inv_smul, ← inv_eq_of_mul_eq_one_left hi]
  change e ∘ X.aff x i = z
  rw [hu, he]

private lemma cp_dist {p : Nat.Primes} (e : ℂ ≃+* Cp p) (i : X.ι) (x y : X) :
    dist (e ∘ X.aff x i) (e ∘ X.aff y i) = (World.fin e).sup (X.aff x i - X.aff y i) := by
  rw [dist_eq_norm, show e ∘ X.aff x i - e ∘ X.aff y i =
    e ∘ (X.aff x i - X.aff y i) from funext fun j => (map_sub e _ _).symm]
  generalize X.aff x i - X.aff y i = z
  exact le_antisymm
    ((pi_norm_le_iff_of_nonneg ((World.fin e).sup_nonneg z)).mpr fun j => (World.fin e).le_sup z j)
    ((World.fin e).sup_le (norm_nonneg _) fun j => norm_le_pi_norm (e ∘ z) j)

/-- The closed ball admits a complete metric with the prescribed distance. -/
private lemma complete_ball (w : World) [Mist.Ultra w.v] (a : X) {r : ℝ} (hr : r < 1) :
    ∃ _ : MetricSpace {x : X // X.chord w x a ≤ r},
      CompleteSpace {x : X // X.chord w x a ≤ r} ∧
      ∀ x y : {x : X // X.chord w x a ≤ r}, dist x y = X.chord w x y := by
  cases w with
  | inf g => exact (World.not_ultra g inferInstance).elim
  | @fin p e =>
    let w := World.fin e
    let B := {x : X // X.chord w x a ≤ r}
    obtain ⟨i, hi⟩ := X.exists_peak w a
    have hp (x : B) : X.Peak w x.val i :=
      hi.of_chord_lt_one (by rw [X.chord_comm]; exact x.property.trans_lt hr)
    let f (x : B) := e ∘ X.aff x.val i
    have hd (x y : B) : dist (f x) (f y) = X.chord w x.val y.val :=
      (X.cp_dist ..).trans ((hp x).aff_sub_eq (hp y))
    have hinj : Function.Injective f := fun x y h =>
      Subtype.ext ((X.chord_eq_zero w).mp (by rw [← hd, h, dist_self]))
    letI : MetricSpace B := MetricSpace.induced f hinj inferInstance
    have hiso : Isometry f := Isometry.of_dist_eq fun _ _ => rfl
    refine ⟨inferInstanceAs (MetricSpace B), hiso.isUniformInducing.completeSpace ?_, hd⟩
    have hrge : Set.range f =
        (fun x => e ∘ X.aff x i) '' {x | X.coord x i ≠ 0} ∩
        Metric.closedBall (e ∘ X.aff a i) r := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨⟨x.val, (hp x).ne, rfl⟩, ?_⟩
        exact Metric.mem_closedBall.mpr
          (((X.cp_dist ..).trans ((hp x).aff_sub_eq hi)).le.trans x.property)
      · rintro ⟨⟨x, hx, rfl⟩, he⟩
        have h : w.sup (X.aff x i - X.aff a i) ≤ r :=
          (X.cp_dist ..).ge.trans (Metric.mem_closedBall.mp he)
        exact ⟨⟨x, by mist only [X.chord_le_aff w hx a, h]⟩, rfl⟩
    rw [hrge]
    exact ((X.closed_aff e i).inter Metric.isClosed_closedBall).isComplete

lemma chord_fixedPoint (w : World) [Mist.Ultra w.v] (a : X)
    {r K : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hK0 : 0 ≤ K) (hK : K < 1)
    (f : X → X)
    (hf : ∀ x, X.chord w x a ≤ r → X.chord w (f x) a ≤ r)
    (hc : ∀ x y, X.chord w x a ≤ r → X.chord w y a ≤ r →
      X.chord w (f x) (f y) ≤ K * X.chord w x y) :
    ∃ x, X.chord w x a ≤ r ∧ f x = x := by
  obtain ⟨_,_,hd⟩ := X.complete_ball w a hr
  let B := {x : X // X.chord w x a ≤ r}
  have : Nonempty B := ⟨a, by simpa⟩
  let g (x : B) : B := ⟨f x.val, hf _ x.property⟩
  have hg : ContractingWith ⟨K,hK0⟩ g :=
    ⟨hK, LipschitzWith.of_dist_le_mul fun x y => by
      rw [hd, hd]; exact hc _ _ x.property y.property⟩
  exact ⟨_, (ContractingWith.fixedPoint g hg).property,
    congrArg Subtype.val hg.fixedPoint_isFixedPt⟩

end SAV.PV
