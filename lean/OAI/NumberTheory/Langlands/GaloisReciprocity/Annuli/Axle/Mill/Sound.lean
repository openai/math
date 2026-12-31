module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle.Mill
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.Laws
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LExt.Larger

/-!
# Soundness of rotation
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands OAI.ArithmeticGeometry.Langlands.FF Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle

open Costume Matrix Play Index ArithmeticGeometry.Langlands.PlusSt ArithmeticGeometry.Langlands.PlusSt
open scoped Matrix.Norms.Elementwise
open Spindle Paint Disc

variable {p : ℕ} [Fact p.Prime] [Theory]
variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

namespace Mill

variable [Theta][Divisors][WittData] (M : Mill p I k)

lemma scent :
    ∃ U ∈ germ p, ∀ d, Calm p d → ∀ i l,
    Scent U (fun j => (M.reel.spin d j).val i l) := by
  obtain ⟨U, u, t⟩ := fragrant (p := p) (d := grand p)
  refine ⟨_, inter_mem u (fleck p), fun d h i l => ?_⟩
  have s : Scent (U ∩ {j | Fleck j}) (drift d) :=
    ((t.mono Set.inter_subset_left).restrict (to_grand h.1)).congr
      fun _ e => pour_drift e.2 _
  simp only [M.spin_eq h, Units.val_mul, mul_apply]
  refine Scent.sum _ (fun _ _ => (Scent.const _).mul ?_)
  exact ((scent_brush (axleKey h)).pow _).mul (scent_glance s _)

private lemma small [TLaws] {i j : Stroke p → Stroke p} (hi : Tendsto i (germ p) (germ p))
    (hj : Tendsto j (germ p) (germ p)) :
    ∀ᶠ x in germ p, ∀ d (h : Calm p d),
    ‖(M.wheel h (i x) * (M.wheel h (j x))⁻¹).val‖ ≤ 1 := by
  obtain ⟨C, c, b⟩ := key_bound p
  let D := grand p
  have st : Tendsto (M.spokes D) (germ p) (𝓝 (M.spokes D 1)) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun _ => glance_tendsto _
  have rt : Tendsto (M.rims D) (germ p) (𝓝 (M.rims D 1)) :=
    tendsto_pi_nhds.mpr fun _ => tendsto_pi_nhds.mpr fun _ => glance_tendsto _
  let f d x := (M.spokes d (i x) - M.spokes d (j x)) * M.rims d (j x)
  have t : Tendsto (f D) (germ p) (𝓝 0) := by
    simpa using ((st.comp hi).sub (st.comp hj)).mul (rt.comp hj)
  have n : Tendsto (fun x => C ^ k * ‖f D x‖) (germ p) (𝓝 0) := by simpa using t.norm.const_mul (C ^ k)
  filter_upwards [hi.eventually (fleck p), hj.eventually (fleck p),
    n.eventually (ge_mem_nhds zero_lt_one)] with x u v bound d h
  let l : d ≤ D := to_grand h.1
  have restrict : (f D x).map (pour l) = f d x := by
    dsimp [f]
    rw [Matrix.map_mul, Matrix.map_sub _ (_root_.map_sub _), M.restrict u, M.restrict v]
    congr 1
    exact Matrix.ext fun _ _ => pour_glance v l _
  let := matrix_ultra (I := I) (J := I) (R := Bath p d)
  suffices e : ‖(M.wheel h (i x) * (M.wheel h (j x))⁻¹).val - 1‖ ≤ 1 by
    simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le e norm_id)
  rw [Units.val_mul, ← (M.wheel h (j x)).mul_inv, ← sub_mul]
  change ‖(M.spokes d (i x) - M.spokes d (j x)) *
    (brush (j x) (axleKey h) ^ k • M.rims d (j x))‖ ≤ 1
  rw [mul_smul_comm]
  change ‖_ • f d x‖ ≤ _
  rw [← restrict]
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro a b₀
  simp only [Matrix.smul_apply, map_apply, smul_eq_mul]
  refine (norm_mul_le _ _).trans (le_trans ?_ (show C ^ k*‖f D x‖ ≤ 1 from bound))
  apply mul_le_mul _ ((norm_pour _ _).trans (norm_entry _ _ _)) (norm_nonneg _) (pow_nonneg c.le _)
  exact (norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) ((norm_brush ..).trans_le (b d h)) _)

lemma solid [TLaws] : ∀ᶠ j in germ p, M.reel.Solid j := by
  have one : Tendsto (fun _ => 1) (germ p) (germ p) := fun _ h => mem_map.mpr <| mem_of_superset univ_mem
    (fun _ _ => one_mem_germ h)
  filter_upwards [fleck p, M.small one tendsto_id, M.small tendsto_id one] with j t b c
  refine ⟨?_, M.spin_restrict t, M.spin_across t⟩
  intro d h
  rw [M.spin_eq h]
  exact ⟨b d h, by rw [_root_.mul_inv_rev, _root_.inv_inv]; exact c d h⟩

variable [LExt.Theory p]

omit [Theory][Theta][Divisors][WittData] in
lemma cutoff {P : Gp p → Prop} (t : ∀ᶠ g in 𝓝 1, P g) :
    ∃ c, ∀ g ∈ cut p c, P g := by
  obtain ⟨E, u, v, h⟩ := (krullTopology_mem_nhds_one_iff_of_normal _ _ _).mp t
  have : IsGalois ℚ_[p] E := ⟨⟩
  let K : LExt p := ⟨E⟩
  obtain ⟨c, e⟩ := K.eventually_tail_bot.exists
  refine ⟨c, fun g hg => h ((E.mem_fixingSubgroup_iff g).mpr fun x hx => ?_)⟩
  exact (IntermediateField.mem_fixedField_iff _ _).mp ((K.tail_bot_iff c).mp e hx) g hg

theorem sound [TLaws]{beds} (r : M.Root beds) : M.reel.Sound beds := by
  refine ⟨M.solid, ?_, M.scent⟩
  obtain ⟨c, t⟩ := cutoff r
  refine ⟨c, Eventually.of_forall ?_⟩
  rintro j g hg rfl d h n ε pos
  obtain ⟨A, r, e⟩ := t g hg
  obtain ⟨D, b, a⟩ := e n ε pos
  refine ⟨D, ?_, a⟩
  have id : (M.reel.spin d (gstroke g)).val = A.map (algebraMap _ _) :=
    (M.unit_spokes h _).mul_left_inj.mp ((M.spin_spokes h _).trans (M.rooted g A r).symm)
  rw [id, dist_eq_norm]
  apply (Matrix.norm_le_iff pos.le).mpr
  intro i j
  change ‖(D i j : Bath p d) - algebraMap _ _ (A i j)‖ ≤ ε
  rw [← map_intCast (algebraMap ℚ_[p] (Bath p d)), ← _root_.map_sub, norm_algebraMap, norm_one, mul_one]
  exact (Matrix.norm_le_iff pos.le).mp b i j

end Mill

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Axle
