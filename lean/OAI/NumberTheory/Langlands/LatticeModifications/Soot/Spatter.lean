module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rotor
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Book maps from singleton prescriptions

When multiplications in a Book are isomorphisms (i.e., objects are
the tensor products of the singleton terms), we can coherently extend
any family of singleton arrows.
-/


namespace OAI.NumberTheory.Langlands.LatticeModifications.Soot

noncomputable section

open scoped Ac
namespace Spatter

variable {N : Ac.{0}} [Tensor N] {α : Type} [DecidableEq α]
variable (P Q : Book N α)
variable (a : ∀ j, Mor (P.v {j}) (Q.v {j}))

open Classical in
public def map (H : Finset α) : Mor (P.v H) (Q.v H) :=
  if h : H = ∅ then h.symm ▸
    (if u : P.unit.IsIso then u.iso.inv ≫ₐ Q.unit else 0 : Mor (P.v ∅) (Q.v ∅))
  else
    let j := (Finset.nonempty_iff_ne_empty.mpr h).choose
    if u : (P.mul {j} (H \ {j}) H).IsIso then
      u.iso.inv ≫ₐ a j ⊗ₐ map (H \ {j}) ≫ₐ Q.mul {j} (H \ {j}) H
    else 0
termination_by H.card
decreasing_by
  apply Finset.card_lt_card
  exact ⟨Finset.sdiff_subset, fun e =>
    (Finset.mem_sdiff.mp (e (Finset.nonempty_iff_ne_empty.mpr h).choose_spec)).2
      (Finset.mem_singleton_self _)⟩

variable {P Q} {F A B H : Finset α} (s : P.Strong F) (v : Q.Valid F)
include s

public theorem unit : P.unit ≫ₐ map P Q a ∅ = Q.unit := by
  rw [map, dite_eq_left rfl, dite_eq_left s.unit_iso]
  exact s.unit_iso.iso.hom_inv_seq _

lemma pick (e : H ≠ ∅) (h : H ⊆ F) :
    ∃ j ∈ H, P.mul {j} (H \ {j}) H ≫ₐ map P Q a H =
      a j ⊗ₐ map P Q a (H \ {j}) ≫ₐ Q.mul {j} (H \ {j}) H := by
  let j := (Finset.nonempty_iff_ne_empty.mpr e).choose
  have m : j ∈ H := Exists.choose_spec _
  have u := s.mul_iso (cat_sdiff (Finset.singleton_subset_iff.mpr m)) h
  refine ⟨j,m,?_⟩
  rw [map, dite_eq_right e, dite_eq_left u]
  exact u.iso.hom_inv_seq _

include v

lemma right (h : H ⊆ F) (f : Mor (P.v H) (Q.v H)) :
    P.mul H ∅ H ≫ₐ f = f ⊗ₐ map P Q a ∅ ≫ₐ Q.mul H ∅ H := by
  apply ((tLeft (P.v H)).map_isIso s.unit_iso).cancel_left.mp
  change (_ ◁ₐ P.unit) ≫ₐ _ = (_ ◁ₐ P.unit) ≫ₐ _
  calc
    _ = f ▷ₐ _ ≫ₐ Q.v H ◁ₐ Q.unit ≫ₐ Q.mul H ∅ H := by
      rw [raₐ% s.runit h, v.runit h]
      strings
    _ = _ := by rw [← unit a s]; strings

public theorem single {j : α} (hj : j ∈ F) : map P Q a {j} = a j := by
  have h := Finset.singleton_subset_iff.mpr hj
  obtain ⟨i,m,r⟩ := pick a s (by simp) h
  obtain rfl := Finset.mem_singleton.mp m
  rw [Finset.sdiff_self, ← right a s v h] at r
  exact (s.mul_iso (deg_cat (by simp)) h).cancel_left.mp r

def Sq (A B H : Finset α) : Prop :=
  P.mul A B H ≫ₐ map P Q a H = map P Q a A ⊗ₐ map P Q a B ≫ₐ Q.mul A B H

lemma flip (c : CatWords A B H) (h : H ⊆ F) (g : Sq a B A H) : Sq a A B H := by
  unfold Sq at *
  rw [s.braid c h, v.braid c h, Mor.seq_assoc, g]
  strings

lemma triple {J K T : Finset α}
    (jk : CatWords J K A) (jt : CatWords J T H) (ab : CatWords A B H)
    (kb : CatWords K B T) (h : H ⊆ F)
    (l : Sq a J K A) (t : Sq a J T H) (b : Sq a K B T) :
    Sq a A B H := by
  unfold Sq at *
  have u := s.mul_iso jk (ab.left.trans h)
  apply ((tRight (P.v B)).map_isIso u).cancel_left.mp
  change P.mul J K A ▷ₐ _ ≫ₐ _ = P.mul J K A ▷ₐ _ ≫ₐ _
  rw [raₐ% s.assoc jk ab kb jt h, t]
  calc
    _ = (tAssoc ..).hom ≫ₐ map P Q a J ⊗ₐ (P.mul K B T ≫ₐ map P Q a T) ≫ₐ
      Q.mul J T H := by strings
    _ = ((map P Q a J ⊗ₐ map P Q a K) ⊗ₐ map P Q a B) ≫ₐ
      Q.mul J K A ▷ₐ _ ≫ₐ Q.mul A B H := by
      rw [v.assoc jk ab kb jt h, b]
      strings
    _ = (P.mul J K A ≫ₐ map P Q a A) ⊗ₐ map P Q a B ≫ₐ Q.mul A B H := by rw [l]; strings
    _ = _ := by strings

lemma good (ab : CatWords A B H) (h : H ⊆ F) : Sq a A B H := by
  induction H using Finset.strongInductionOn generalizing A B with | _ H ih =>
    by_cases z : H = ∅
    · subst H
      obtain rfl := Finset.subset_empty.mp ab.left
      obtain rfl := Finset.subset_empty.mp ab.right
      exact right a s v h _
    obtain ⟨j,m,r⟩ := pick a s z h
    rw [← single a s v (h m)] at r
    suffices ∀ {X Y}, CatWords X Y H → j ∈ X → Sq a X Y H by
      rw [← ab.eq] at m
      exact (Finset.mem_union.mp m).elim (this ab)
        (fun e => flip a s v ab h (this ab.symm e))
    intro X Y xy x
    by_cases u : X = H
    · subst X
      have : Y = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun _ e =>
        Finset.disjoint_left.mp xy.disj (xy.right e) e
      subst Y
      exact right a s v h _
    have jk := cat_sdiff (Finset.singleton_subset_iff.mpr x)
    have jt := cat_sdiff (Finset.singleton_subset_iff.mpr m)
    have kb := deg_cat <| add_left_cancel <| show
      deg {j} + (deg (X \ {j}) + deg Y) = deg {j} + deg (H \ {j}) by
        rw [← add_assoc, jk.add, xy.add, jt.add]
    refine triple a s v jk jt xy kb h
      (ih X (lt_of_le_of_ne xy.left u) jk (xy.left.trans h)) r
      (ih _ ⟨jt.right, ?_⟩ kb (jt.right.trans h))
    exact fun e => (Finset.mem_sdiff.mp (e m)).2 (Finset.mem_singleton_self _)

public theorem mul (ab : CatWords A B H) (h : H ⊆ F) :
    P.mul A B H ≫ₐ map P Q a H = map P Q a A ⊗ₐ map P Q a B ≫ₐ Q.mul A B H :=
  good a s v ab h

public theorem agree {a b : ∀ j, Mor (P.v {j}) (Q.v {j})}
    (h : H ⊆ F) (e : ∀ j ∈ H, a j = b j) :
    map P Q a H = map P Q b H := by
  induction H using Finset.induction_on with
  | empty =>
    apply s.unit_iso.cancel_left.mp
    rw [unit a s, unit b s]
  | @insert j H m ih =>
    have c : CatWords {j} H (insert j H) := ⟨by simpa using m, by simp⟩
    have l := Finset.mem_insert_self j H
    apply (s.mul_iso c h).cancel_left.mp
    rw [mul a s v c h, mul b s v c h, single a s v (h l), single b s v (h l),
      e j l, ih (c.right.trans h) (fun i n => e i (c.right n))]

end Spatter

end

end OAI.NumberTheory.Langlands.LatticeModifications.Soot
