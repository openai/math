module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.API

/-!
# Countably many prongs

The local slope bound for an indefinitely continuing grid. Here a full
window at the turn is already supplied; for the construction of the turn
itself one may use a *different* window.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slope.Pit.Window
open Set
set_option autoImplicit false
variable {α X Y K : Type} {P : Pit α X Y} [NontriviallyNormedField K]
  [IsUltrametricDist K] {W : P.Window K} {d : α → ℝ}

def Valued (W : P.Window K) (d : α → ℝ) : Prop :=
  ∀ i, ∃ z : K, ‖z‖ = Real.exp (W.lo i - d i)

theorem same {a : α → K} {x : X}
    (hx : W.Roots x a) (hd : d ∈ W.band)
    (ha : ∀ i, ‖a i‖ ≤ Real.exp (W.lo i - d i)) :
    P.box x d = P.box W.x d := by
  have h : d ∈ Icc W.lo W.hi := ⟨fun i => (hd i).1.le, fun i => (hd i).2.le⟩
  rw [hx h, W.central h]
  ext y
  simp only [mem_ofPred, ← dist_eq_norm_sub]
  simp only [← dist_zero_right]
  constructor
  · rintro ⟨hy,g⟩
    exact ⟨hy, fun i => (IsUltrametricDist.dist_triangle_max _ (a i) _).trans
      (max_le (g i) (by rw [dist_zero_right]; exact ha i))⟩
  · rintro ⟨hy,g⟩
    exact ⟨hy, fun i => (IsUltrametricDist.dist_triangle_max _ 0 _).trans
      (max_le (g i) (by rw [dist_zero_left]; exact ha i))⟩


structure Comb (W : P.Window K) (d : α → ℝ) (child : (α → ℕ) → X) : Prop where
  root (l) : P.box (child l) d = P.box W.x d
  restrict (q : α → Finset ℕ) (h : ∀ i, 0 < (q i).card) :
    ∃ G : W.Grid d (fun i => (q i).card), ∀ l, ∃ n, (∀ i, n i ∈ q i) ∧ G.child l = child n

lemma exists_comb (hd : d ∈ W.band) (hv : W.Valued d) (full : W.Full)
    (sep : ∃ u : ℕ → K, (∀ i, ‖u i‖ ≤ 1) ∧ Pairwise fun i j => ‖u i - u j‖ = 1) :
    ∃ c, W.Comb d c := by
  choose z hz using hv
  obtain ⟨u, hu, hp⟩ := sep
  let a := fun (n : α → ℕ) i => z i * u (n i)
  have r i (n : ℕ) : ‖z i * u n‖ ≤ Real.exp (W.lo i - d i) := by
    rw [norm_mul, ← hz]
    exact mul_le_of_le_one_right (norm_nonneg _) (hu _)
  choose c hc using fun n => full (a n) fun i =>
    (r i (n i)).trans (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hd i).1.le))
  refine ⟨c, fun n => same (hc n) hd (fun i => r i (n i)), ?_⟩
  intro q h
  let E i : Fin (q i).card ≃ q i := ((q i).equivFin).symm
  refine ⟨⟨h, fun i j => z i * u (E i j), fun l => c (fun i => E i (l i)),

    fun i => ⟨_, hz _⟩, fun i j => r _ _, ?_, fun _ => hc _⟩, fun l =>
      ⟨_, fun i => (E i (l i)).property, rfl⟩⟩
  intro i j k hjk
  rw [←mul_sub, norm_mul, hp (Subtype.coe_injective.ne <| (E i).injective.ne hjk), mul_one, hz]

end OAI.NumberTheory.Langlands.LatticeModifications.Slope.Pit.Window
