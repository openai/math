module

public import OAI.NumberTheory.Langlands.UFrame.Relay
public import OAI.NumberTheory.Langlands.Ac.CuffPair.Abelian
public import OAI.NumberTheory.Langlands.ULPlan.Total
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Arrows along a relay
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open Filter
open scoped Ac

variable {I : Type} (U : UFrame I)
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  {D : I → Ac.{0}} [∀ i, Abel (D i)] [∀ i, Measured (D i)]
  (F : ∀ i, AF (C i) (D i)) {r : ℝ}

local notation "P" => U.ranked C
local notation "Q" => U.ranked D

namespace Relayable
variable {U F} (h : U.Relayable F r)


variable [Serre.Available.{0}]
  (X : ∀ i, D i) (Y : ∀ i, C i) (q : ∀ i, Mor (X i) (F i (Y i)))

open Classical in
def down : Mor ((Q).totalObj X) (h.relay ((P).totalObj Y)) :=
  if b : (Q).ok X ∧ (P).ok Y then
    ((Q).totalIso X b.1).hom ≫ₐ
      (Q).map ((Q).obj X b.1) (h.relay ((P).obj Y b.2)) q ≫ₐ
      (h.relay.iso ((P).totalIso Y b.2)).inv
  else 0

lemma cuffDown (x : (Q).ok X) (y : (P).ok Y)
    (p d : ∀ i, Mor (X i) (X i))
    (a : ∀ᶠ i in U.f, Ac.CuffPair (p i) (q i) (d i)) :
    Ac.CuffPair ((Q).totalMap X X p) (h.down X Y q) ((Q).totalMap X X d) := by
  have c : Ac.CuffPair ((Q).map ((Q).obj X x) ((Q).obj X x) p)
      ((Q).map ((Q).obj X x) (h.relay ((P).obj Y y)) q)
      ((Q).map ((Q).obj X x) ((Q).obj X x) d) :=
    ⟨(Q).map_exact _ _ _ (a.mono fun _ h => h.pd), (Q).map_exact _ _ _ (a.mono fun _ h => h.dp),
      (Q).map_exact _ _ _ (a.mono fun _ h => h.pq), (Q).map_epic _ _ (a.mono fun _ h => h.epic)⟩
  apply c.of_iso ((Q).totalIso X x).symm (h.relay.iso ((P).totalIso Y y)).symm <;>
    simp [down, ULPlan.totalMap, x, y]

lemma down_nat (x : (Q).ok X) (y : (P).ok Y)
    (X' : ∀ i, D i) (Y' : ∀ i, C i) (q' : ∀ i, Mor (X' i) (F i (Y' i))) (x' : (Q).ok X') (y' : (P).ok Y')
    (f : ∀ i, Mor (X i) (X' i)) (g : ∀ i, Mor (Y i) (Y' i))
    (a : ∀ᶠ i in U.f, f i ≫ₐ q' i = q i ≫ₐ (F i).map (g i)) :
    (Q).totalMap X X' f ≫ₐ h.down X' Y' q' =
      h.down X Y q ≫ₐ h.relay.map ((P).totalMap Y Y' g) := by
  have m := (Q).map_congr_ae ((Q).obj X x) (h.relay ((P).obj Y' y')) a
  rw [(Q).map_seq _ ((Q).obj X' x'), (Q).map_seq _ (h.relay ((P).obj Y y))] at m
  simp only [down, ULPlan.totalMap, x, y, x', y', and_self, ↓reduceDIte, AF.map_seq, h.map]
  simp only [Mor.seq_assoc, IsoA.inv_hom_seq]
  congr 1
  rw [← Mor.seq_assoc, m, Mor.seq_assoc]
  congr 1
  exact ((h.relay.iso ((P).totalIso Y y)).inv_hom_seq _).symm

omit [Serre.Available] in
private lemma zero {A : Ac} [Abel A] {Z W : A} (z : IsZeroA Z) (w : IsZeroA W)
    {p d : Mor Z Z} {m : Mor Z W} : Ac.CuffPair p m d := by
  constructor
  · intro t; rw [z.all_eq_zero t]; exact iff_of_true (by simp) ⟨0, by simp⟩
  · intro t; rw [z.all_eq_zero t]; exact iff_of_true (by simp) ⟨0, by simp⟩
  · intro t; rw [z.all_eq_zero t]; exact iff_of_true (by simp) ⟨0, by simp⟩
  · intro t; rw [w.all_eq_zero t]; exact ⟨0, by simp⟩

lemma cuffDown' (x : (Q).ok X ↔ (P).ok Y) (p d : ∀ i, Mor (X i) (X i))
    (a : ∀ᶠ i in U.f, Ac.CuffPair (p i) (q i) (d i)) :
    Ac.CuffPair ((Q).totalMap X X p) (h.down X Y q) ((Q).totalMap X X d) := by
  by_cases b : (Q).ok X
  · exact h.cuffDown X Y q b (x.mp b) p d a
  refine zero ?_ (h.relay.map_isZero ?_)
  · rw [ULPlan.totalObj, dite_eq_right b]
    exact .zero _
  · rw [ULPlan.totalObj, dite_eq_right (x.not.mp b)]
    exact .zero _

lemma down_nat' (x : (Q).ok X ↔ (P).ok Y)
    (X' : ∀ i, D i) (Y' : ∀ i, C i) (q' : ∀ i, Mor (X' i) (F i (Y' i)))
    (x' : (Q).ok X' ↔ (P).ok Y')
    (f : ∀ i, Mor (X i) (X' i)) (g : ∀ i, Mor (Y i) (Y' i))
    (a : ∀ᶠ i in U.f, f i ≫ₐ q' i = q i ≫ₐ (F i).map (g i)) :
    (Q).totalMap X X' f ≫ₐ h.down X' Y' q' =
      h.down X Y q ≫ₐ h.relay.map ((P).totalMap Y Y' g) := by
  by_cases b : (Q).ok X
  · by_cases c : (Q).ok X'
    · exact h.down_nat X Y q b (x.mp b) X' Y' q' c (x'.mp c) f g a
    simp [ULPlan.totalMap, c, x'.not.mp c]
  simp [ULPlan.totalMap, b, x.not.mp b]

end Relayable

end OAI.NumberTheory.Langlands.UFrame
