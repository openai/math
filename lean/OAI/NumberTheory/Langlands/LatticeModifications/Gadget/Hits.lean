module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cost
public import OAI.NumberTheory.Langlands.LatticeModifications.Corner

/-!
# Calculus with bounded defects
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gadget

open CategoryTheory.Langlands
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {X Y Z : N}
variable {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

lemma finds_iff (A : G.c.Cut X) (f : Mor X Y) (B : G.c.Cut Y) (D : G.c.Cut X)
    (e : ℝ) :
    G.Finds A f B D e ↔ gap (A ⊓ G.c.comap f B) D ≤ e := by
  rw [Finds, G.c.gap_join, sub_le_iff_le_add', add_comm]

variable {G} {A : G.c.Cut X} {B : G.c.Cut Y} {D : G.c.Cut Z}
  {f f' : Mor X Y} {g : Mor Y Z} {a b e : ℝ}

lemma hits_zero_of_leads (h : G.c.Leads A f B) : G.Hits A f B 0 :=
  ((G.c.cost_eq_zero ..).mpr h).le

lemma Hits.up {e' : ℝ} (h : G.Hits A f B e) (he : e ≤ e') :
    G.Hits A f B e' :=
  le_trans h he

lemma Hits.mono {B' : G.c.Cut Y} (h : G.Hits A f B e) (hb : B ≤ B') :
    G.Hits A f B' e :=
  (G.c.cost_mono f le_rfl hb).trans h

lemma Hits.neg (h : G.Hits A f B e) : G.Hits A (-f) B e := by
  rwa [Hits, G.c.cost_neg]

lemma Hits.add (h : G.Hits A f B a) (k : G.Hits A f' B b) : G.Hits A (f + f') B (a+b) :=
  (G.c.cost_add_le ..).trans (add_le_add h k)

lemma Hits.sub (h : G.Hits A f B a) (k : G.Hits A f' B b) : G.Hits A (f - f') B (a+b) :=
  sub_eq_add_neg f f' ▸ (h.add k.neg)

lemma Hits.seq (h : G.Hits A f B a) (k : G.Hits B g D b) :
    G.Hits A (f ≫ₐ g) D (a+b) :=
  (G.c.cost_triangle _ f B g _).trans (add_le_add h k)

lemma Finds.hit {U : G.c.Cut Y} (h : G.Finds B g D U e)
    (k : G.Hits A f B a) (l : G.Hits A (f ≫ₐ g) D b) :
    G.Hits A f U (a+b+e) := by
  rw [G.finds_iff] at h
  rw [Hits, G.c.cost_seq, G.c.cost_gap_comap] at l
  rw [Hits, G.c.cost_gap] at k ⊢
  exact (gap_triangle ..).trans
    (add_le_add ((G.c.gap_right_inf ..).trans (add_le_add k l)) h)

end OAI.NumberTheory.Langlands.LatticeModifications.Gadget
