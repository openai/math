module

public import OAI.NumberTheory.Langlands.Stored.Center
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Pinning wires to a tensor functor

We use this twice: at an old eye, and in the center of the echo step.
The conjugations into root wires are compatible with the tensor operations;
that is what makes it possible to check lens coherence laws once reduced
to roots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vendor

open scoped Ac

variable {S N C : Ac} [Tensor S] [Tensor N]
  (G : TFun S N)

structure Pin (X : N) (A : S) where
  iso : IsoA X (G A)

namespace Pin

def unit : Pin G (tUnit N) (tUnit S) := ⟨G.unit⟩

def home (A) : Pin G (G A) A := ⟨.refl _⟩

variable {G}
  {A B D : S} {X Y Z : N}
  (x : Pin G X A) (y : Pin G Y B) (z : Pin G Z D)
  (F : AF N C)

def tensor : Pin G (X ⊗ₒ Y) (A ⊗ₒ B) :=
  ⟨(x.iso.tensor y.iso).trans (G.mul A B)⟩

def atRoot (f : Mor (F X) (F Y)) : Mor (F (G A)) (F (G B)) :=
  F.map x.iso.inv ≫ₐ f ≫ₐ F.map y.iso.hom

lemma via (f : Mor X Y) (g : Mor A B)
    (h : x.iso.hom ≫ₐ G.map g = f ≫ₐ y.iso.hom) :
    x.atRoot y F (F.map f) = F.map (G.map g) := by
  rw [atRoot, ← F.map_seq, ← F.map_seq, ← h, ← Mor.seq_assoc, x.iso.inv_hom, Mor.aid_seq]

private lemma left {X' X'' Y' : N} (f : Mor X X') (g : Mor X' X'') (h : Mor Y Y') :
    (f ≫ₐ g) ⊗ₐ h = f ⊗ₐ h ≫ₐ g ▷ₐ _ := by rw [tMap_seq_tMap, Mor.seq_aid]

private lemma right {X' Y' Y'' : N} (f : Mor X X') (g : Mor Y Y') (h : Mor Y' Y'') :
    f ⊗ₐ (g ≫ₐ h) = f ⊗ₐ g ≫ₐ _ ◁ₐ h := by rw [tMap_seq_tMap, Mor.seq_aid]

lemma assoc :
    ((x.tensor y).tensor z).atRoot (x.tensor (y.tensor z)) F (F.map (tAssoc X Y Z).hom) =
      F.map (G.map (tAssoc A B D).hom) := by
  apply via
  simp only [tensor, IsoA.trans, IsoA.tensor_hom]
  rw [left, right]
  simp only [Mor.seq_assoc]
  rw [G.assoc, raₐ% tAssoc_nat]

lemma braid :
    (x.tensor y).atRoot (y.tensor x) F (F.map (tBraid X Y).hom) =
      F.map (G.map (tBraid A B).hom) := by
  apply via
  simp only [tensor, IsoA.trans, IsoA.tensor_hom]
  rw [Mor.seq_assoc, G.braid, raₐ% tBraid_nat]

lemma lunit :
    ((unit G).tensor x).atRoot x F (F.map (tLUnit X).hom) =
      F.map (G.map (tLUnit A).hom) := by
  apply via
  simp only [tensor, unit, IsoA.trans, IsoA.tensor_hom]
  rw [← wl_seq_wr, Mor.seq_assoc, Mor.seq_assoc, G.lunit, tLUnit_nat]

lemma runit :
    (x.tensor (unit G)).atRoot x F (F.map (tRUnit X).hom) =
      F.map (G.map (tRUnit A).hom) := by
  apply via
  simp only [tensor, unit, IsoA.trans, IsoA.tensor_hom]
  rw [← wr_seq_wl, Mor.seq_assoc, Mor.seq_assoc, G.runit, tRUnit_nat]

lemma wr (p : Active F) (f : Mor (F X) (F Y)) :
    (x.tensor z).atRoot (y.tensor z) F (p.wr f Z) =
      F.map (G.mul A D).inv ≫ₐ p.wr (x.atRoot y F f) (G D) ≫ₐ F.map (G.mul B D).hom := by
  simp only [atRoot, tensor, IsoA.trans, IsoA.tensor_hom, IsoA.tensor_inv]
  rw [← wr_seq_wl x.iso.inv z.iso.inv, ← wl_seq_wr y.iso.hom z.iso.hom]
  simp only [AF.map_seq, Active.wr_seq, Active.wr_passive, Mor.seq_assoc]
  rw [raₐ% p.wr_natural, ← raₐ% F.map_seq (X ◁ₐ z.iso.inv), ← wl_seq, z.iso.inv_hom]
  simp

lemma injective : Function.Injective (x.atRoot y F) := by
  intro f g h
  exact (F.iso y.iso).hom_isIso.cancel_right.mp ((F.iso x.iso).inv_isIso.cancel_left.mp h)

lemma home_eq (f : Mor (F (G A)) (F (G B))) :
    (home G A).atRoot (home G B) F f = f := by simp [atRoot, home]

lemma home_mul :
    ((home G A).tensor (home G B)).atRoot (home G _) F (F.map (G.mul A B).hom) = aid _ := by
  rw [via _ _ _ _ (aid _)]
  · simp
  · simp [tensor, home, IsoA.trans]

lemma home_unit :
    (unit G).atRoot (home G _) F (F.map G.unit.hom) = aid _ := by
  rw [via _ _ _ _ (aid _)]
  · simp
  · simp [unit, home]

end Pin

@[instance_reducible] def replace
    (m : ∀ X Y, IsoA (G X ⊗ₒ G Y) (G (X ⊗ₒ Y)))
    (u : IsoA (tUnit N) (G (tUnit S)))
    (hm : m = G.mul) (hu : u = G.unit) : TFun S N where
  toAF := G.toAF
  mul := m
  unit := u
  mul_nat := by subst m; exact G.mul_nat
  assoc := by subst m; exact G.assoc
  braid := by subst m; exact G.braid
  lunit := by subst m; subst u; exact G.lunit
  runit := by subst m; subst u; exact G.runit

variable {F : AF N C} {A : Active F} {T : Store}

/-- Into the center, omitting identity factors. -/
@[instance_reducible] def centered (d : Stored T A) : TFun S d.center :=
  replace (G.seq d.into)
    (fun X Y => d.toCenter.iso (G.mul X Y))
    (d.toCenter.iso G.unit)
    (funext fun _ => funext fun _ => IsoA.ext (Mor.aid_seq _).symm)
    (IsoA.ext (Mor.aid_seq _).symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Vendor
