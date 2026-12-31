module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Cameras.Cinema

/-!
# Reflections in a camera
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Almanac Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {L : I → Type}
  [∀ i, Lattice (L i)] [∀ i, OrderBot (L i)] [∀ i, Ranked (L i)]

namespace Cameras

/-- Two-sided camera alignment at a coupon. -/
def Reflects (c : Cameras L) (U : UFrame I) (k : c.Target) (p : ∀ i, L i) : Prop :=
  Tendsto (fun i => rdist ((c i).feed.pull (k i)) ((c i).plate (p i))) U.f (𝓝 0)

namespace Well

variable {c : Cameras L} {T : Tariff U L} {m : ℝ}
variable (h : c.Well T m)
include h

variable {k l : c.Target} {p q : ∀ i, L i}

lemma tends_shoot (a : c.Reflects U k p) :
    Tendsto (fun i => rdist (k i) ((c i).shoot (p i))) U.f (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => rdist_nonneg _ _) (h.good.mono ?_) a
  intro i hi
  rw [pull_metric hi.epic]
  exact shot_le hi.epic _ _

lemma reflects_top : c.Reflects U ⊤ ⊥ := by
  refine tendsto_const_nhds.congr' (h.good.mono ?_)
  intro i hi
  change 0 = rdist ((c i).feed.pull ⊤) ((c i).plate ⊥)
  rw [hi.white, Mor.pull_top, rdist_self]

lemma reflects_inf (a : c.Reflects U k p) (b : c.Reflects U l q) :
    c.Reflects U (k ⊓ l) (p ⊔ q) := by
  have t := Tendsto.add a b
  rw [add_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun _ => rdist_nonneg _ _)
    (h.good.mono ?_) t
  intro i hi
  change rdist ((c i).feed.pull (k i ⊓ l i)) ((c i).plate (p i ⊔ q i)) ≤ _
  rw [hi.dark, Mor.pull_inf]
  exact (le_add_of_nonneg_left (rdist_nonneg _ _)).trans (rdist_sup_add_rdist_inf ..)

lemma reflects_infs {D : Type*} (s : Finset D) (k : D → c.Target) (p : D → ∀ i, L i)
    (a : ∀ d ∈ s, c.Reflects U (k d) (p d)) :
    c.Reflects U (s.inf k) (fun i => s.sup fun d => p d i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty, Finset.sup_empty]
    exact h.reflects_top
  | insert d s _ ih =>
    simp only [Finset.inf_insert, Finset.sup_insert]
    exact h.reflects_inf (a d (Finset.mem_insert_self ..))
      (ih fun d hd => a d (Finset.mem_insert_of_mem hd))

lemma reflects_near (a : c.Reflects U k p)
    (e : Tendsto (fun i => rdist (q i) (p i) / T.fee i) U.f (𝓝 0)) :
    c.Reflects U k q := by
  have t := Tendsto.add a (h.scale e)
  rw [zero_mul, add_zero] at t
  refine squeeze_zero' (Eventually.of_forall fun _ => rdist_nonneg _ _)
    (h.good.mono ?_) t
  intro i hi
  refine (rdist_triangle _ ((c i).plate (p i)) _).trans (add_le_add le_rfl ?_)
  simp only [rdist, hi.gap_plate, add_mul, le_refl]

end Well

end Cameras

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
