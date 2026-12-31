module

public import OAI.NumberTheory.Langlands.Param.Embedding
import OAI.NumberTheory.Langlands.Param.Seed
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.RingTheory.AdjoinRoot

/-!
# Extension of embeddings to the algebraic closure
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open Polynomial

variable {F S : Type} [NormedField F] [IsUltrametricDist F]

private theorem scaled (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {L : Type} [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (i : L →+* F) {c : ℝ} (hc : 0 < c)
    (hi : ∀ a : K, ‖i (algebraMap K L a)‖ = ‖a‖ ^ c) (b : L) :
    ‖i b‖ = spectralNorm K L b ^ c := by
  have hp (x) := (Real.rpow_nonneg (norm_nonneg (i x)) c⁻¹)
  let v : AbsoluteValue L ℝ :=
    { toFun := fun x => ‖i x‖ ^ c⁻¹
      map_mul' := fun x y => by
        rw [map_mul, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      nonneg' := hp
      eq_zero' := fun x => by
        by_cases z : x = 0
        · simp [z, Real.zero_rpow (inv_ne_zero hc.ne')]
        · exact iff_of_false (Real.rpow_pos_of_pos
            (norm_pos_iff.mpr ((_root_.map_ne_zero i).mpr z)) _).ne' z
      add_le' := fun x y => by
        rw [map_add]
        rcases le_max_iff.mp (IsUltrametricDist.norm_add_le_max (i x) (i y)) with l | r
        · exact (Real.rpow_le_rpow (norm_nonneg _) l (inv_pos.mpr hc).le).trans
            (le_add_of_nonneg_right (hp y))
        · exact (Real.rpow_le_rpow (norm_nonneg _) r (inv_pos.mpr hc).le).trans
            (le_add_of_nonneg_left (hp x)) }
  have ext (a : K) : v (algebraMap K L a) = ‖a‖ := by
    change ‖_‖ ^ c⁻¹ = _
    rw [hi, Real.rpow_rpow_inv (norm_nonneg _) hc.ne']
  rw [← spectralNorm_unique_field_norm_ext ext]
  exact (Real.rpow_inv_rpow (norm_nonneg _) hc.ne').symm

variable {R : Subalgebra F (S → F)} {c : S → ℝ}

/-- Extend across one algebraic element. -/
private theorem extend (roots : HasRoots R) (hc : Positive c)
    (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (i : K →+* F) (e : S → K →+* F)
    (hi : ∀ a, ‖i a‖ = ‖a‖) (he : ∀ x a, ‖e x a‖ = ‖i a‖ ^ c x)
    (ha : ∀ a, (fun x => e x a) ∈ R)
    (p : K[X]) (pm : p.Monic) (pi : Irreducible p) (z : F) (hz : p.eval₂ i z = 0) :
    ∃ G, Graph R c G ∧ (∀ a, (i a, fun x => e x a) ∈ G) ∧ ∃ f, (z, f) ∈ G := by
  obtain ⟨f, hf, hr⟩ := roots K e ha p pm pi
  have : Fact (Irreducible p) := ⟨pi⟩
  let L := AdjoinRoot p
  have : Module.Finite K L := pm.finite_adjoinRoot
  let j : L →+* F := AdjoinRoot.lift i z hz
  let v (x) : L →+* F := AdjoinRoot.lift (e x) (f x) (by rw [eval₂_eq_eval_map]; exact hr x)
  have jm a : j (algebraMap K L a) = i a := AdjoinRoot.lift_of _
  have vm x a : v x (algebraMap K L a) = e x a := AdjoinRoot.lift_of _
  have hn (b : L) x : ‖v x b‖ = ‖j b‖ ^ c x := by
    rw [scaled K j one_pos (fun a => by rw [jm, hi, Real.rpow_one]), Real.rpow_one]
    exact scaled K (v x) (hc.at_x x) (fun a => by rw [vm, he, hi]) b
  have mem (b : L) : (fun x => v x b) ∈ R := by
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
    induction q using Polynomial.induction_on with
    | C a =>
      have eq x : v x (AdjoinRoot.mk p (C a)) = e x a := vm x a
      simpa only [eq] using ha a
    | add q r hq hr =>
      simp only [map_add]
      exact R.add_mem hq hr
    | monomial n a ih =>
      have eq x : v x (AdjoinRoot.mk p X) = f x := AdjoinRoot.lift_root _
      rw [pow_succ, ← mul_assoc]
      simp only [map_mul, eq] at ih ⊢
      exact R.mul_mem ih hf
  obtain ⟨G, g, h⟩ := Graph.of_field hc j v mem hn
  refine ⟨G, g, fun a => ?_, ?_⟩
  · simpa only [jm, vm] using h (algebraMap K L a)
  · rw [← show j (AdjoinRoot.root p) = z from AdjoinRoot.lift_root _]
    exact ⟨_, h _⟩

public theorem embeddingTheorem : EmbeddingTheorem := by
  intro F S _ _ _ R u roots k hk t ht ht' gen z hz hi c hc hs
  obtain ⟨G₀, h₀, hzt, hconst⟩ := seed u k hk ht ht' hz hi hc hs
  obtain ⟨G, le, hm⟩ := h₀.exists_max
  have h := hm.prop
  let K := h.source
  have kt : t ∈ K := ⟨_, le hzt, rfl⟩
  have cl : IsClosed (K : Set F) := Graph.closed_source hm u
  suffices full : ∀ a : F, a ∈ K by
    obtain ⟨e, he⟩ := h.extends_ring (RingHom.id F) full
    refine ⟨e, fun a => h.analytic (he a), fun x a => h.scale (he a) x, ?_, ?_⟩
    · exact fun x a ha => congrFun (h.unique (he a) (le (hconst a ha))) x
    · exact fun x => congrFun (h.unique (he t) (le hzt)) x
  apply gen K kt cl
  let : NontriviallyNormedField K := ⟨by
    refine ⟨(⟨t, kt⟩ : K)⁻¹, ?_⟩
    rw [norm_inv]
    exact (one_lt_inv₀ ht).mpr ht'⟩
  have : CompleteSpace K := cl.completeSpace_coe
  intro b hb
  let i := algebraMap K F
  obtain ⟨e, he⟩ := h.extends_ring i (fun a => a.property)
  obtain ⟨G', g', inc, f, bf⟩ := extend roots hc K i e (fun _ => rfl)
    (fun x a => h.scale (he a) x) (fun a => h.analytic (he a))
    (minpoly K b) (minpoly.monic hb) (minpoly.irreducible hb) b (minpoly.aeval _ _)
  have back : G' ≤ G := hm.2 g' (by
    rintro ⟨a, v⟩ av
    let ak : K := ⟨a, _, av, rfl⟩
    rw [show v = _ from h.unique av (he ak)]
    exact inc ak)
  exact ⟨_, back bf, rfl⟩

end OAI.NumberTheory.Langlands.Param
