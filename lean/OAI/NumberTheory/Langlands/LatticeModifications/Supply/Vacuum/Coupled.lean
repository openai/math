module

public import OAI.NumberTheory.Langlands.BiproWhisker
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.DustCost
public import OAI.NumberTheory.Langlands.MeterBasic

/-!
# Coupled overlap problems
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Dust
open scoped Ac


variable {N : Ac.{0}} {W X Y Z : N}

def Via (t : Mor W X) (f : Mor W Y) := ∃ g, f = t ≫ₐ g

variable {V E : Type} [Fintype V] [Fintype E] {t : Mor W X}

lemma Via.seq {f : Mor W Y} (h : Via t f) (g : Mor Y Z) : Via t (f ≫ₐ g) := by
  obtain ⟨_,rfl⟩ := h; exact ⟨_,Mor.seq_assoc ..⟩

lemma Via.bipro {A : V → N} {f : Mor W (bipro A)}
    (h : ∀ i, Via t (f ≫ₐ bipro.proj _ i)) : Via t f := by
  choose g e using h
  exact ⟨bipro.lift g,bipro.ext_in fun i => by rw [e i,Mor.seq_assoc,bipro.lift_proj]⟩

lemma via_problem (p : Problem N V E) (r : ∀ i, Mor W (p.X i))
    (h : ∀ e, Via t (r _ ≫ₐ p.leg e false - r _ ≫ₐ p.leg e true)) :
    Via t (bipro.lift r ≫ₐ p.d) := by
  apply Via.bipro
  intro e
  rw [Mor.seq_assoc,p.d_proj,Mor.seq_sub,←Mor.seq_assoc,←Mor.seq_assoc,bipro.lift_proj,bipro.lift_proj]
  exact h e

lemma problem_via (p : Problem N V E) (e : E) :
    Via p.d (bipro.proj _ _ ≫ₐ p.leg e false - bipro.proj _ _ ≫ₐ p.leg e true) :=
  ⟨_,(p.d_proj e).symm⟩

/-- An overlap problem indexed in the same way. -/
structure Layer (p : Problem N V E) where
  v : V → N
  y : E → N
  leg : ∀ e k, Mor (v (p.src e k)) (y e)

variable {p : Problem N V E}

abbrev Layer.problem (g : Layer p) : Problem N V E := ⟨g.v,g.y,p.src,g.leg⟩

section
variable [Tensor N] {c : Cost N} (m : c.Meter)

include m

lemma loss_seq_iso {f : Mor X Y} {g : Mor Y Z} (h : g.IsIso) :
    c.loss (f ≫ₐ g) = c.loss f := by rw [Cost.loss,m.cost_post _ h]; rfl

lemma loss_iso_seq {f : Mor X Y} {g : Mor Y Z} (h : f.IsIso) :
    c.loss (f ≫ₐ g) = c.loss g := by
  rw [Cost.loss,m.cost_pre h,m.rank_iso h.iso]; rfl

lemma loss_mapWr {A B : V → N} (f : ∀ i, Mor (A i ⊗ₒ X) (B i ⊗ₒ Y)) :
    c.loss (bipro.mapWr f) = ∑ i, c.loss (f i) := by
  rw [bipro.mapWr,loss_iso_seq m (IsoA.hom_isIso _),loss_seq_iso m (IsoA.inv_isIso _),m.loss_map]

end

lemma wr_sub' [Tensor N] (f g : Mor X Y) : (f-g) ▷ₐ W = f ▷ₐ W - g ▷ₐ W :=
  (tRight W).map_sub ..

namespace Layer
variable [Tensor N]
variable (g : Layer p) {D : N}

variable {g} (s : ∀ i, Mor (p.X i ⊗ₒ D) (g.v i ⊗ₒ D))
  (q : ∀ e, Mor (p.Y e ⊗ₒ D) (g.y e ⊗ₒ D))

lemma square
    (h : ∀ e k, s _ ≫ₐ g.leg e k ▷ₐ D = p.leg e k ▷ₐ D ≫ₐ q e) :
    bipro.mapWr s ≫ₐ g.problem.d ▷ₐ D = p.d ▷ₐ D ≫ₐ bipro.mapWr q := by
  apply bipro.ext_in_wr
  intro e
  rw [Mor.seq_assoc,Mor.seq_assoc,←wr_seq,g.problem.d_proj]
  rw [bipro.mapWr_proj,←Mor.seq_assoc _ _ (q _),←wr_seq,p.d_proj]
  simp only [wr_sub',wr_seq,Mor.seq_sub,Mor.sub_seq]
  simp only [←Mor.seq_assoc,bipro.mapWr_proj]
  simp only [Mor.seq_assoc,h]

lemma coupled {c : Cost N} (m : c.Meter) (rank : c.rank D = 1)
    {U : V → N} (f : ∀ i, Mor (g.v i) (U i))
    (zero : ∀ i, s i ≫ₐ f i ▷ₐ D = 0)
    (sq : ∀ e k, s _ ≫ₐ g.leg e k ▷ₐ D = p.leg e k ▷ₐ D ≫ₐ q e)
    (r : ∀ i, Mor W (g.v i))
    (hf : ∀ i, Via t (r i ≫ₐ f i))
    (hg : ∀ e, Via t (r _ ≫ₐ g.leg e false - r _ ≫ₐ g.leg e true)) :
    c.loss t ≤ p.null c + (∑ i, (c.loss (f i) - c.rank (p.X i))) +
      (∑ e, c.loss (q e)) + c.loss (bipro.lift r) := by
  rw [sum_sub_distrib,←m.loss_map,←m.rank_bipro,←loss_mapWr m]
  refine m.coupled ?_ (via_problem g.problem r hg) rank rank ?_ (square s q sq)
  · apply Via.bipro
    intro i
    rw [Mor.seq_assoc,bipro.map_proj,←Mor.seq_assoc,bipro.lift_proj]
    exact hf i
  · apply bipro.ext_in_wr
    intro i
    rw [Mor.zero_seq,Mor.seq_assoc,←wr_seq,bipro.map_proj,wr_seq,
      ←Mor.seq_assoc,bipro.mapWr_proj,Mor.seq_assoc,zero,Mor.seq_zero]

end Layer

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
