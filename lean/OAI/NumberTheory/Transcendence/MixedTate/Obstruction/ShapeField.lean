module

public import OAI.NumberTheory.Transcendence.Arith.Often
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Statement
import OAI.NumberTheory.Transcendence.Arith.Adelic.Often
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Balance

/-!
# Height and density transfer conventions

From finitely many embeddings, to Haar fraction of absolute Galois.
From denominator heights to affine height.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Shape

open Arith Real


variable (K : IntermediateField ℚ ℂ) [NumberField K]

def emb (g : GQ) : K →+* ℂ :=
  (qbar.val.comp (g.toAlgHom.comp (inclQbar K))).toRingHom

theorem often_emb (s : Finset (K →+* ℂ)) :
    Often (s.card / (Module.finrank ℚ K : ℝ)) (fun g => emb K g ∈ s) := by
  have sur : Function.Surjective (emb K) := fun σ => by
    obtain ⟨τ,rfl⟩ := Emb.exists_comp_eq (inclQbar K).toRingHom σ
    obtain ⟨g,rfl⟩ := Emb.exists_comp_galois qbar.val.toRingHom τ
    exact ⟨g,rfl⟩
  have fibers (g h) : g⁻¹ * h ∈ GK K ↔ emb K h = emb K g := by
    rw [mem_GK_iff_incl, RingHom.ext_iff]
    refine forall_congr' fun x => ?_
    change g.symm (h (inclQbar K x)) = inclQbar K x ↔
      (h (inclQbar K x) : ℂ) = (g (inclQbar K x) : ℂ)
    rw [← Subtype.ext_iff, ← g.injective.eq_iff (a := g.symm _), g.apply_symm_apply]
  have hop (t) : IsOpen (emb K ⁻¹' t) := by
    refine isOpen_iff_mem_nhds.mpr fun g hg => ?_
    filter_upwards [((isOpen_GK K).preimage (continuous_const.mul continuous_id')
      ).mem_nhds (show g⁻¹ * g ∈ GK K by simp)] with h hh
    change emb K h ∈ t
    rw [(fibers g h).mp hh]
    exact hg
  refine ⟨emb K ⁻¹' ↑s, ⟨isOpen_compl_iff.mp (hop (s : Set (K →+* ℂ))ᶜ), hop _⟩, ?_, fun _ => id⟩
  rw [Emb.mass_finite_preimage (emb K) sur _ (isOpen_GK K) fibers,
    index_GK, Finset.sum_indicator_subset _ (Finset.subset_univ s)]
  simp [div_eq_mul_inv]

theorem height_emb {I : Type} [Finite I] {A : I → K} {H : ℝ} (hH : 1 ≤ H)
    (h : PadicLogarithms.Obs.Height A H) :
    affineHeight (fun i => inclQbar K (A i)) ≤ 3*H := by
  obtain ⟨d⟩ := h.scale (inclQbar K).toRingHom
  have push (y) (hy : y ≤ 3*H) : (2:ℝ)^y ≤ exp (3*H) := by
    rw [rpow_def_of_pos (by norm_num), exp_le_exp]
    have : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [log_pos (by norm_num : (1:ℝ)<2)]
  refine affineHeight_le_of_denom (Set.finite_range _) (by linarith) d.nz d.integral
    (fun τ => (d.arch τ).trans (push _ (by linarith))) d.clears ?_
  intro τ i
  rw [map_mul, norm_mul]
  refine (mul_le_mul (d.arch τ) (h.house (τ.comp (inclQbar K).toRingHom) i)
    (norm_nonneg _) (by positivity)).trans ?_
  rw [← rpow_add (by norm_num)]
  exact push _ (by linarith)

end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Shape
