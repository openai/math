module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Bus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Mix
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Tensor a row mix: twisting left factors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open CategoryTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

section
variable {C : Ac} [Tensor C] {X X' Y Y' Z Z' : C}

lemma untwist (X Y Z : C) :
    (tAssoc X Y Z).hom ≫ₐ (twist X Y Z).hom =
      (tBraid X Y).hom ▷ₐ Z ≫ₐ (tAssoc Y X Z).hom := by
  simp [twist, IsoA.tensor]

lemma twist_nat (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z') :
    f ⊗ₐ g ⊗ₐ h ≫ₐ (twist X' Y' Z').hom =
      (twist X Y Z).hom ≫ₐ g ⊗ₐ f ⊗ₐ h := by
  apply (tAssoc X Y Z).hom_isIso.cancel_left.mp
  rw [← raₐ% tAssoc_nat, untwist, raₐ% untwist, ← tAssoc_nat,
    raₐ% tMap_seq_tMap, tBraid_nat]
  simp only [raₐ% tMap_seq_tMap, Mor.seq_aid, Mor.aid_seq]

lemma twist_pentagon (X Y Z W : C) :
    (twist X Y Z).hom ▷ₐ W ≫ₐ (tAssoc Y (X ⊗ₒ Z) W).hom ≫ₐ Y ◁ₐ (tAssoc X Z W).hom =
    (tAssoc X (Y ⊗ₒ Z) W).hom ≫ₐ X ◁ₐ (tAssoc Y Z W).hom ≫ₐ
      (twist X Y (Z ⊗ₒ W)).hom := by
  have i : ((tAssoc X Y Z).hom ▷ₐ W).IsIso :=
    (tRight W).map_isIso (tAssoc X Y Z).hom_isIso
  apply i.cancel_left.mp
  rw [← raₐ% wr_seq, untwist, raₐ% wr_seq, tPentagon,
    raₐ% tAssoc_nat₁, raₐ% tPentagon, untwist]

end

variable {ι : Type} [Fintype ι] {C : Ac.{0}} [Abel C] [Tensor C]
variable {D X Y Z : ι → C} {S T U : C}

namespace Mix

variable (s : Mix D X S) (t : Mix D Y T)

def left (A : C) : Mix D (fun i => A ⊗ₒ X i) (A ⊗ₒ S) where
  rows := (s.rows.map (tLeft A)).reindex (fun _ => twist _ _ _)
  exact := s.exact

def right (A : C) : Mix D (fun i => X i ⊗ₒ A) (S ⊗ₒ A) where
  rows := (s.rows.map (tRight A)).reindex (fun _ => (tAssoc _ _ _).symm)
  exact := s.exact

lemma left_incl (A : C) (i) :
    (s.left A).rows.incl i = (twist _ _ _).hom ≫ₐ A ◁ₐ s.rows.incl i := rfl

lemma right_incl (A : C) (i) :
    (s.right A).rows.incl i = (tAssoc _ _ _).inv ≫ₐ s.rows.incl i ▷ₐ A := rfl

lemma assoc (A B : C) :
    ((s.left A).right B).Has ((s.right B).left A)
      (fun i => (tAssoc A (X i) B).hom) (tAssoc A S B).hom := by
  intro i
  rw [right_incl, left_incl, left_incl, right_incl]
  apply (tAssoc (D i) (A ⊗ₒ X i) B).hom_isIso.cancel_left.mp
  rw [wr_seq, Mor.seq_assoc, IsoA.hom_inv_seq, Mor.seq_assoc, tAssoc_nat₂,
    ← raₐ% twist_pentagon, wl_seq]
  simp [← raₐ% wl_seq]

lemma has_aid : s.Has s (fun _ => aid _) (aid _) := by
  simp_rw [Has, tMap_aid]
  exact s.rows.has_aid

namespace Has

variable {s t} {f : ∀ i, Mor (X i) (Y i)} {g : Mor S T}
  (h : s.Has t f g)
include h

lemma range : g.range = t.join (fun i => (f i).range) := by
  simpa [s.top] using h.push (fun _ => ⊤)

lemma left {A B : C} (a : Mor A B) :
    (s.left A).Has (t.left B) (fun i => a ⊗ₐ f i) (a ⊗ₐ g) := by
  intro i
  rw [left_incl, left_incl, Mor.seq_assoc, tMap_seq_tMap, h i, Mor.aid_seq,
    raₐ% twist_nat, tMap_seq_tMap, Mor.seq_aid]

lemma right {A B : C} (a : Mor A B) :
    (s.right A).Has (t.right B) (fun i => f i ⊗ₐ a) (g ⊗ₐ a) := by
  intro i
  rw [right_incl, right_incl, Mor.seq_assoc, tMap_seq_tMap, h i, Mor.aid_seq,
    raₐ% tAssoc_inv_nat, tMap_seq_tMap, Mor.seq_aid]

end Has

lemma column (A : C) (U : Sb A) :
    (tRight S).sub U =
      (s.left A).join (fun i => (tRight (X i)).sub U) :=
  (s.has_aid.left U.incl).range

lemma row (A : C) (ha : (tLeft A).RightExact) (U : ∀ i, Sb (X i)) :
    (tLeft A).sub (s.join U) =
      (s.left A).join (fun i => (tLeft A).sub (U i)) := by
  unfold join
  rw [← s.rows.bundle_map (tLeft A) ha]
  simp only [left, Rows.bundle_reindex]
  congr 1
  funext i
  rw [← ha.seq_sub, ← (s.exact i).rightExact.seq_sub]
  unfold AF.sub
  rw [← Mor.range_seq]
  change (A ◁ₐ D i ◁ₐ (U i).incl).range =
    (D i ◁ₐ A ◁ₐ (U i).incl ≫ₐ (twist _ _ _).hom).range
  rw [twist_nat, Mor.range_seq, (twist _ _ _).hom_epic.range, Mor.push_top]

lemma ext_incl (s' : Mix D X S) (h : ∀ i, s.rows.incl i = s'.rows.incl i) : s = s' := by
  have p : s.rows.proj = s'.rows.proj := by
    funext i
    apply s.rows.ext_out
    intro j
    by_cases e : j = i
    · subst j
      rw [s.rows.diag, h i, s'.rows.diag]
    rw [s.rows.off e, h j, s'.rows.off e]
  have v : s.rows.incl = s'.rows.incl := funext h
  rcases s with ⟨⟨_, _⟩⟩
  rcases s' with ⟨⟨_, _⟩⟩
  cases v; cases p
  rfl

end Mix

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
