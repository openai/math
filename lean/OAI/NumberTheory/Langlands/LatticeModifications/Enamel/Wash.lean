module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.WashDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.Powder
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Pace

/-!
# Mixed unary width and schedule check
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enamel

open Supply Easel Filter Topology

variable {I : Type} {U : UFrame I} {S : Scheme} {D : Deck U} {s : Tempo U}

private lemma resolution : Tendsto (fun n => (mesh n : ℝ)) atTop (𝓝 0) := by
  have p n : 0 ≤ (mesh n : ℝ) := Rat.cast_nonneg.mpr (mesh_pos _).le
  refine squeeze_zero' (Eventually.of_forall p) ?_ mesh_small
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact le_mul_of_one_le_left (p n) (one_le_pow₀ (Nat.one_le_cast.mpr hn))

private lemma powder_clock (v : s.Valid) :
    ∀ᶠ i in U.f, ((dials (s.design.seq i)).v.val : ℚ)⁻¹ ≤ (dials (s.design.seq i)).drift := by
  have period := Vacuum.diagonal v.design 1 (fun _ _ x y => y ≤ x)
    (fun _ _ => ⟨1, zero_lt_one, fun x p _ => ⟨x, p, fun _ => id⟩⟩)
  filter_upwards [period] with i e
  let h := dials (s.design.seq i)
  have b : (h.v.val : ℚ)⁻¹ ≤ h.beta := by
    apply Rat.cast_le (K := ℝ) |>.mp
    rw [Rat.cast_inv, Rat.cast_natCast, Dials.beta]
    push_cast
    rwa [Vacuum.β_eq, Vacuum.crumb_eq] at e
  exact (b.trans (le_add_of_nonneg_right h.z_pos.le)).trans
    (le_add_of_nonneg_right (thin_pos _).le)

public theorem wash (h : S.Choir D s) : Wash S D s := by
  have v := h.valid_tempo
  have snow := v.design.frozen.mono v.separated
  refine ⟨v.design.tendsto, snow, ?_, v.regime.fresh, ?_⟩
  · intro A a
    exact (snow.comp (fun d => lots D d.n)).subset_finset
      (a.mono fun i k => h.inventory i ▸ k)
  · intro ε p
    have pe : (0:ℝ) < ε := Rat.cast_pos.mpr p
    have r := h.lot_drift
    have g := (resolution.comp v.design.tendsto).add r
    have l := r.const_mul (constant S : ℝ)
    rw [add_zero] at g
    rw [mul_zero] at l
    filter_upwards [h.legible, powder_clock v, r.eventually_lt_const zero_lt_one,
      g.eventually_lt_const pe, l.eventually_lt_const pe] with i L a r' g' l'
    refine film L ?_ a ?_ ?_ ?_
    · intro t ht
      obtain ⟨_, k, rfl⟩ := Finset.mem_image.mp ht
      rw [← h.tempo _ k]
      rfl
    · exact_mod_cast r'
    · rw [Function.comp_apply] at g'
      exact_mod_cast g'
    · exact_mod_cast l'

end OAI.NumberTheory.Langlands.LatticeModifications.Enamel
