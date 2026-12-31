module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope.Flag
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope.Spot

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Error
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope.Average

/-! Detect year inclusions with spot pickers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Filter PIT
open scoped Topology

variable [Serre.Available.{0}] {I : Type} {g : Fog I}

private lemma scan_error {J : Type} [Fintype J] {X : J → g.world}
    (S T : ∀ j, Sb (X j)) :
    error (Sb.prodPi S) (Sb.prodPi T) ≤ ∑ j, error (S j) (T j) := by
  classical
  let r j := (bipro.proj X j).pull (T j)
  have k (p : Finset J) : error (Sb.prodPi S) (p.inf r) ≤ ∑ j ∈ p, error (S j) (T j) := by
    induction p using Finset.induction_on with
    | empty =>
        rw [Finset.inf_empty, Finset.sum_empty, error_zero.mpr le_top]
    | @insert i p hi ih =>
        rw [Finset.sum_insert hi, Finset.inf_insert]
        refine (error_inf ..).trans (add_le_add ?_ ih)
        exact error_test (bipro.proj X i) (by simp) inf_le_right
  refine (error_mono le_rfl ?_).trans (k Finset.univ)
  intro x hx i
  exact show x ∈ r i from (Finset.inf_le (f := r) (Finset.mem_univ i)) hx

namespace Scope

variable {A : Type} [GeneralizedBooleanAlgebra A] {μ : A → ℝ} {Ω : A}
variable (s : Scope μ Ω) {X Y : g.world}

abbrev Board (X : g.world) := ∀ t : s.R.T, s.R.M t → Sb X

abbrev bead (k : s.R.Pick) (B : s.Board X) :=
  (s.lens k g).cut (fun t => B t (k t))

lemma foil_mono {L M : s.Board X} (h : ∀ k, s.bead k L ≤ s.bead k M) :
    s.foil L ≤ s.foil M := by
  refine ((s.cloth g).cut_le ..).mpr ?_
  let (t : s.R.T) : Fintype (s.R.M t) := Fintype.ofFinite _
  have pulse := s.sum_price_zero (fun t r => error (L t r) (M t r))
    (fun k => (s.covers_iff ..).mpr (h k))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds pulse (fun _ => bot_le)
    (fun t => ?_)
  change error _ _ / ENNReal.ofReal 1 ≤ _
  rw [ENNReal.ofReal_one, div_one]
  exact scan_error ..

lemma foil_eq {L M : s.Board X} (h : ∀ k, s.bead k L = s.bead k M) :
    s.foil L = s.foil M :=
  (s.foil_mono fun k => (h k).le).antisymm (s.foil_mono fun k => (h k).ge)

abbrev ray (k : s.R.Pick) (f : Mor X Y) := (s.lens k g).map fun _ => f

lemma push_foil (f : Mor X Y) (L : s.Board X) :
    (s.send f).push (s.foil L) = s.foil (fun t r => f.push (L t r)) := by
  rw [send, foil, ← Fuse.cut_push]
  simp only [bipro.push_prodPi]

lemma pull_foil (f : Mor X Y) (L : s.Board Y) :
    (s.send f).pull (s.foil L) = s.foil (fun t r => f.pull (L t r)) := by
  rw [send, foil, ← Fuse.cut_pull]
  simp only [bipro.pull_prodPi]

lemma sup_foil (L M : s.Board X) :
    s.foil L ⊔ s.foil M = s.foil (fun t r => L t r ⊔ M t r) := by
  rw [foil, foil, ← Fuse.cut_sup]
  simp only [← Sb.prodPi_sup]

lemma inf_foil (L M : s.Board X) :
    s.foil L ⊓ s.foil M = s.foil (fun t r => L t r ⊓ M t r) := by
  rw [foil, foil, ← Fuse.cut_inf]
  simp only [← Sb.prodPi_inf]

lemma pay {f : Mor X Y} {L : s.Board X} {M : s.Board Y}
    (pays : ∀ k, Covers s k (fun t => f.push (L t (k t))) (fun t => M t (k t))) :
    (s.send f).push (s.foil L) ≤ s.foil M := by
  rw [s.push_foil]
  exact s.foil_mono fun k => (s.covers_iff ..).mp (pays k)

lemma signal (f : Mor X Y) (S T : s.Board X) (L M : s.Board Y)
    (q : ∀ k,
      (s.ray k f).push (s.bead k S) ⊔ s.bead k M = s.bead k L ∧
      (s.ray k f).pull (s.bead k M) ⊓ s.bead k S = s.bead k T) :
    (s.send f).push (s.foil S) ⊔ s.foil M = s.foil L ∧
    (s.send f).pull (s.foil M) ⊓ s.foil S = s.foil T := by
  rw [s.push_foil, s.pull_foil, s.sup_foil, s.inf_foil]
  refine ⟨s.foil_eq fun k => ?_, s.foil_eq fun k => ?_⟩
  · rw [bead, Fuse.cut_sup, Fuse.cut_push]
    exact (q k).1
  · rw [bead, Fuse.cut_inf, Fuse.cut_pull]
    exact (q k).2

end Scope
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
