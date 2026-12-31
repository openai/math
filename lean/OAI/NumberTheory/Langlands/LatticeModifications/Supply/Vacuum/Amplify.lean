module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Coupled

/-!
# Amplifying overlap matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


open scoped Ac
variable {N : Ac.{0}} [Tensor N] {V E : Type} [Fintype V] [Fintype E] {c : Cost N}

lemma loss_conj (m : c.Meter) {X Y X' Y' : N}
    {f : Mor X Y} {g : Mor X' Y'} {a : Mor X X'} {b : Mor Y Y'}
    (ha : a.IsIso) (hb : b.IsIso) (e : a ≫ₐ g = f ≫ₐ b) :
    c.loss g = c.loss f := by
  rw [← loss_iso_seq m ha,e,loss_seq_iso m hb]

lemma loss_amplified (m : c.Meter) {X Y X' Y' R : N}
    {f : Mor X Y} {g : Mor X' Y'} {a : Mor (X ⊗ₒ R) X'} {b : Mor (Y ⊗ₒ R) Y'}
    (r : c.rank R = 1) (ha : a.IsIso) (hb : b.IsIso)
    (e : a ≫ₐ g = f ▷ₐ R ≫ₐ b) :
    c.loss g = c.loss f := by
  rw [loss_conj m ha hb e,m.loss_wr,r,mul_one]


def castWide {R : N} {A B : V → N} (f : ∀ i, Mor (A i ⊗ₒ R) (B i)) :=
  (bipro.wrIso ..).hom ≫ₐ bipro.map f

lemma castWide_proj {R : N} {A B : V → N} (f : ∀ i, Mor (A i ⊗ₒ R) (B i)) (i) :
    castWide f ≫ₐ bipro.proj _ i = bipro.proj _ i ▷ₐ _ ≫ₐ f i := by
  rw [castWide,Mor.seq_assoc,bipro.map_proj,←Mor.seq_assoc,bipro.wrIso_hom_proj]

lemma castWide_iso {R : N} {A B : V → N} {f : ∀ i, Mor (A i ⊗ₒ R) (B i)}
    (h : ∀ i, (f i).IsIso) : (castWide f).IsIso :=
  (bipro.wrIso ..).hom_isIso.seq (bipro.iso (fun i => (h i).iso)).hom_isIso

namespace Layer

variable {p : Problem N V E} (g : Layer p) {R : N}

/-- Amplifying by a rank-one spectator does not change nullity. -/
lemma amplified (m : c.Meter)
    (a : ∀ i, Mor (p.X i ⊗ₒ R) (g.v i)) (b : ∀ e, Mor (p.Y e ⊗ₒ R) (g.y e))
    (r : c.rank R = 1) (ha : ∀ i, (a i).IsIso) (hb : ∀ e, (b e).IsIso)

    (h : ∀ e k, a _ ≫ₐ g.leg e k = p.leg e k ▷ₐ R ≫ₐ b e) :
    g.problem.null c = p.null c := by
  refine loss_amplified m r (castWide_iso ha) (castWide_iso hb) ?_
  refine bipro.ext_in fun e => ?_
  rw [Mor.seq_assoc,g.problem.d_proj,Mor.seq_assoc,castWide_proj,←Mor.seq_assoc _ _ (b _),
    ←wr_seq,p.d_proj]
  simp only [wr_sub',wr_seq,Mor.seq_sub,Mor.sub_seq]
  simp only [←Mor.seq_assoc,castWide_proj]
  simp only [Mor.seq_assoc,h]

end Layer

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
