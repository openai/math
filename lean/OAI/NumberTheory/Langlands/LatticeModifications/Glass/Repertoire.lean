module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Band
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Program

/-!
# Launch repertoire and key collection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Repertoire

set_option autoImplicit false

open scoped Classical
open Chorale Filter
open scoped _root_.Topology

variable {Z : Finset ℕ} {ι : Type} [Fintype ι]

variable (Q : Chorale.Program Z)

def starts : Finset ℝ :=
  insert 0 (insert (-Q.G) (Q.checks.biUnion fun q =>
    Finset.univ.biUnion fun k => q.gaps.image fun g => q.s k - g))

lemma zero : 0 ∈ starts Q := by simp [starts]

lemma start : -Q.G ∈ starts Q := by simp [starts]

lemma check {q} (hq : q ∈ Q.checks) {g} (hg : g ∈ q.gaps) (k) :
    q.s k-g ∈ starts Q := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_biUnion.mpr
    ⟨k, Finset.mem_univ _, Finset.mem_image_of_mem _ hg⟩⟩

def floor : ℝ := (starts Q).min' ⟨0, zero Q⟩

lemma floor_le {t} (h : t ∈ starts Q) : floor Q ≤ t := Finset.min'_le _ _ h

lemma floor_nonpos : floor Q ≤ 0 := floor_le _ (zero _)

def probes : Finset ℝ :=
  insert 0 (insert Q.G (
   (Q.checks.biUnion fun q => q.gaps ∪ q.gaps.image (· + q.δ)) ∪
   Q.hunts.biUnion fun h =>
     (insert h.s h.paid).biUnion fun v => Finset.univ.image v))

def keys : Keys where
  notes := (probes Q).filter (0 ≤ ·)
  zero := by simp [probes]
  nonneg h := (Finset.mem_filter.mp h).2

lemma lead : Q.G ∈ (keys Q).notes :=
  Finset.mem_filter.mpr ⟨by simp [probes], Q.g_pos.le⟩

lemma fee {q} (hq : q ∈ Q.checks) {g} (hg : g ∈ q.gaps) :
    g ∈ (keys Q).notes ∧ g+q.δ ∈ (keys Q).notes := by
  have hp := (q.good g hg).le
  refine ⟨Finset.mem_filter.mpr ⟨?_, hp⟩,
    Finset.mem_filter.mpr ⟨?_, add_nonneg hp q.pos.le⟩⟩
  all_goals
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q, hq, by simp [hg]⟩)

private lemma hunter {h} (hh : h ∈ Q.hunts) {v}
    (hv : v ∈ insert h.s h.paid) (k) : v k ∈ probes Q := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_insert_of_mem
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨h, hh,
    Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩⟩)

lemma select {h} (hh : h ∈ Q.hunts) (k) : h.s k ∈ (keys Q).notes :=
  Finset.mem_filter.mpr ⟨hunter _ hh (Finset.mem_insert_self ..) k, (h.pos k).le⟩

lemma paid {h} (hh : h ∈ Q.hunts) {v} (hv : v ∈ h.paid) (k) :
    v k ∈ (keys Q).notes :=
  Finset.mem_filter.mpr ⟨hunter _ hh (Finset.mem_insert_of_mem hv) k, h.good _ hv k⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Repertoire
