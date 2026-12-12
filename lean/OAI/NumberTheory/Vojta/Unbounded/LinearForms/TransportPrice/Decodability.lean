module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Endpoint
import OAI.NumberTheory.ABC.Cost.ProbeRank
import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Consequences of decodability

We only need one residue characteristic here. Use a test on
packet sections, i.e. no bad channels, at the target. The test
gives the identity on probe columns (tensored with identities on
packet coordinates). Extract a matrix left inverse of the reduced
first probe. Lifting and using disjointness of rows yields left
inverses over the number field for both this probe and its
differences against other probes.
-/

public section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost
open NumberField OAI.NumberTheory.Transcendence.MatrixApprox
open Fintype (card)
open scoped Kronecker

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

namespace Residue

variable {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p)

/-- Packet dimension also has polynomial growth when the ambient one does. -/
lemma card_B_le : card r.B ≤ card r.V := by
  obtain ⟨a⟩ := (inferInstance : Nonempty d.Minus)
  calc
    _ = (r.π * r.Fminus a).rank := by rw [r.proj_minus, Matrix.rank_one]
    _ ≤ r.π.rank := Matrix.rank_mul_le_left _ _
    _ ≤ card r.V := Matrix.rank_le_card_width _

lemma left_inv_first_red (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row (ZMod p), B * (d.probe i d.first).map r.red = 1 := by
  obtain ⟨m⟩ := (inferInstance : Nonempty (Fin σ.n → d.Plus))
  obtain ⟨D, hD⟩ := r.decode i m
  have hsmall : ((∅ : Finset (Fin σ.n)).card : ℝ) ≤ σ.beta * σ.n := by
    simp only [Finset.card_empty, Nat.cast_zero]
    have : 0 ≤ σ.S := le_trans (by norm_num : (0 : ℝ) ≤ 10 ^ 10) σ.hS
    unfold Scale.beta
    positivity
  have h := (hD i (fun j => r.Fplus i j (m j)) ∅ hsmall (by intros; rfl)).2 rfl
  simp only [r.proj_plus, piKronecker_one, Matrix.one_kronecker_one] at h
  exact leftInverse_of_kronecker h

end Residue

variable (d : Data K σ)

/-- Full column rank of the first probe. -/
lemma left_inv_first (h : d.Decodable) (i : Fin σ.N) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨_, hf⟩ := h
  obtain ⟨p, hp, r, -⟩ := hf.exists
  obtain ⟨_, hB⟩ := r.left_inv_first_red i
  exact leftInverse_detect (i := algebraMap (𝓞 K) K)
    (ZMod.ringHom_surjective r.red) Subtype.val_injective hB

/-- Full column rank of the probe differences. -/
lemma left_inv_diff (h : d.Decodable) (i : Fin σ.N) (l : d.Alt) (hl : l ≠ d.first) :
    ∃ B : Matrix d.Col d.Row K,
      B * (d.probe i d.first - d.probe i l).map (algebraMap (𝓞 K) K) = 1 := by
  obtain ⟨B, hB⟩ := d.left_inv_first h i
  rw [Matrix.map_sub]
  case hf => exact map_sub _
  refine leftInverse_sub ?_ hB
  intro r
  simp only [Matrix.map_apply]
  by_cases hz : ∀ c, d.probe i d.first r c = 0
  · exact Or.inl (by simp only [hz, map_zero, implies_true])
  · obtain ⟨c, hc⟩ := not_forall.mp hz
    exact Or.inr (by simp only [d.disjoint i l hl r c hc, map_zero, implies_true])

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Data
