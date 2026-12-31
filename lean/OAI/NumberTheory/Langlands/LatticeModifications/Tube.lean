module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedPerfect
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.LatticeModifications.IncSpace

/-! Closed distance tube on mutually commensurable pairs. -/

@[expose] public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {X : Space k} {σ : Equiv.Perm E} {w : List (Step n E)}
  {a : ℕ}

namespace latSpace

variable {f g : X ⟶ latSpace p k n E}

def tube (f g : X ⟶ latSpace p k n E) (a : ℕ) : Subsp X where
  mem x := Within a (f.app x) (g.app x)
  map φ _ h := by rw [f.naturality, g.naturality]; exact h.map (shrinkHom_map φ)

lemma tube_saturated : (tube f g a).Saturated := by
  intro _ x h
  exact within_local (h.mono fun _ h => by rw [← f.naturality, ← g.naturality]; exact h)

instance [Finite E] [PerfectLocal p X] : PerfectLocal p (tube f g a).space := by
  refine Subsp.perfectLocal p _ ?_
  intro A x h
  change Within a (f.app _) (g.app _) at h
  rw [f.naturality, g.naturality] at h
  refine (back_within h).mono fun _ h => ?_
  change Within a (f.app _) (g.app _)
  rwa [f.naturality, g.naturality]

private lemma half (a : ℕ)
    (h : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A),
      Commens (f.app x) (g.app x)) :
    ∃ S : Set X.Pt, IsClosed S ∧ ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A),
      shrinkBy ↑a (f.app x) ≤ g.app x ↔ ∀ t, point x t ∈ S := by
  have c (i : E) : lat.Close (f ≫ pi.π _ i ≫ lat.shrink _ _ _ a) (g ≫ pi.π _ i) :=
    fun _ _ x => (Commens.shrink_self _ _).trans ((h x).apply i)
  choose S hS e using fun i => (c i).closed_le
  refine ⟨⋂ i, S i, isClosed_iInter hS, fun x => ?_⟩
  simp only [Set.mem_iInter]
  rw [forall_comm]
  exact forall_congr' fun i => e i x

lemma tube_closed [Finite E] [PerfectLocal p X] (a : ℕ)
    (h : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A),
      Commens (f.app x) (g.app x)) : ClosedImm (tube f g a).ι := by
  obtain ⟨S, hS, e⟩ := half a h
  obtain ⟨T, hT, e'⟩ := half a (f := g) (g := f) (fun x => (h x).symm)
  refine Subsp.perfect_closedImm _ p tube_saturated (hS.inter hT) (fun x => ?_)
  simp only [Set.mem_inter_iff, forall_and, ← e, ← e']
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

end latSpace

open latSpace

lemma marked.piece_closed [Finite E] : ClosedImm (piece p k σ w a).ι :=
  tube_closed (f := forget .. ≫ chain.tgt ..) (g := toPt _ ≫ stdHom ..) a
    (fun x => (isMarked x).finite)

end OAI.NumberTheory.Langlands.LatticeModifications
