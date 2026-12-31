module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Physics

import OAI.NumberTheory.Langlands.MeterBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.EqualShift
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Carrying estimates up from ordinary sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Dust Supply Supply.Insert Supply.Vacuum
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {A X X' Y Y' Z Z' : N}

/-- From f (signed) to f' (ordinary) by projection retaining A. -/
def Fold (f : Mor (X ⊗ₒ Y) Z) (f' : Mor (X' ⊗ₒ Y') Z')
    (x : Mor X (A ⊗ₒ X')) (y : IsoA Y Y') (z : Mor Z (A ⊗ₒ Z')) :=
  f ≫ₐ z = x ⊗ₐ y.hom ≫ₐ (tAssoc ..).hom ≫ₐ A ◁ₐ f'

def Beacon (x : Mor X (A ⊗ₒ X')) (D : N) :=
  x ▷ₐ D ≫ₐ (tAssoc ..).hom

namespace Fold

variable {f : Mor (X ⊗ₒ Y) Z} {f' : Mor (X' ⊗ₒ Y') Z'}
  {x : Mor X (A ⊗ₒ X')} {y : IsoA Y Y'} {z : Mor Z (A ⊗ₒ Z')}
  {E P D : N} {c : Cost N}

private lemma turn (h : Fold f f' x y z) (p : Mor P (Y ⊗ₒ E)) (g : Mor D (P ⊗ₒ D)) :
    one f (through p g) ≫ₐ Beacon z _ =
    Beacon x D ≫ₐ A ◁ₐ one f' (through (p ≫ₐ y.hom ▷ₐ E) g) := by
  unfold Beacon one
  simp only [Mor.seq_assoc]
  rw [←Mor.seq_assoc (f ▷ₐ _),←wr_seq,h]
  unfold through
  strings

private lemma loss_post {f : Mor X Y} {g : Mor Y Z} (m : c.Meter) (i : g.IsIso) :
    c.loss (f ≫ₐ g) = c.loss f := by rw [Cost.loss,Cost.loss,m.cost_post f i]

private lemma loss (m : c.Meter) (r : c.rank D = 1) :
    c.loss (Beacon x D) = c.loss x := by
  rw [Beacon,loss_post m (IsoA.hom_isIso _),m.loss_wr,r,mul_one]

lemma single {tol : Option ℝ} {e : ℝ}
    (m : c.Meter) (r : c.rank A = 1) (h : Fold f f' x y z)
    (s : Single c f' tol e) : Single c f tol (e + c.loss x) := by
  intro E P p rE ok v hv
  apply le_trans (m.loss_square (h.turn p v.val).symm)
  rw [loss m hv.rank,m.loss_wl,r,one_mul]
  exact add_le_add (s _ rE (Wrap.ok m ok y) v hv) le_rfl

private lemma transfer {ι : Type} [Fintype ι] {X X' Y Y' : ι → N}
    {f : ∀ i, Mor (X i ⊗ₒ Y i) Z} {f' : ∀ i, Mor (X' i ⊗ₒ Y' i) Z'}
    {x : ∀ i, Mor (X i) (A ⊗ₒ X' i)} {y : ∀ i, IsoA (Y i) (Y' i)}
    {P : ι → N}
    (m : c.Meter) (r : c.rank A = 1) (h : ∀ i, Fold (f i) (f' i) (x i) (y i) z)
    (p : ∀ i, Mor (P i) (Y i ⊗ₒ E)) (g : ∀ i, Mor D (P i ⊗ₒ D))
    (rD : c.rank D = 1) :
    c.loss (row f (fun i => through (p i) (g i))) ≤
    c.loss (row f' (fun i => through (p i ≫ₐ (y i).hom ▷ₐ E) (g i))) +
      ∑ i, c.loss (x i) := by
  let old := row f (fun i => through (p i) (g i))
  let new := row f' (fun i => through (p i ≫ₐ (y i).hom ▷ₐ E) (g i))
  have t : (bipro.map (fun i => Beacon (x i) D) ≫ₐ ((tLeft A).biproIso _).inv) ≫ₐ
        A ◁ₐ new = old ≫ₐ Beacon z _ := by
    dsimp only [old,new,row]
    rw [Mor.seq_assoc]
    erw [(tLeft A).biproIso_desc]
    apply bipro.ext_out
    intro i
    rw [←Mor.seq_assoc,bipro.incl_map,Mor.seq_assoc,bipro.incl_desc,
        ←Mor.seq_assoc (bipro.incl _ _),bipro.incl_desc]
    exact ((h i).turn ..).symm
  have s := m.loss_square t
  simp only [loss_post m (IsoA.inv_isIso _),m.loss_map,loss m rD,m.loss_wl,r,one_mul] at s
  exact s

lemma rowwise {ι : Type} [Fintype ι] {X X' Y Y' : ι → N}
    {f : ∀ i, Mor (X i ⊗ₒ Y i) Z} {f' : ∀ i, Mor (X' i ⊗ₒ Y' i) Z'}
    {x : ∀ i, Mor (X i) (A ⊗ₒ X' i)} {y : ∀ i, IsoA (Y i) (Y' i)}
    {n : ι → ℕ} {tol : Option ℝ} {e : ℝ}
    (m : c.Meter) (r : c.rank A = 1) (h : ∀ i, Fold (f i) (f' i) (x i) (y i) z)
    (s : Row c f' n tol e) :
    Row c f n tol (e + ∑ i, (n i : ℝ) * c.loss (x i)) := by
  intro E P p rE ok v hv
  apply le_trans (transfer m r (fun i : (i : ι) × Fin (n i) => h i.1) (fun j => p j.1) _ hv.rank)
  refine add_le_add (s _ rE (fun i => Wrap.ok m (ok i) (y i)) v hv) ?_
  simp [Fintype.sum_sigma]

end Fold

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
