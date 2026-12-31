module
public import OAI.NumberTheory.Langlands.Active.Vault

/-!
# Recognition by columns

Recognizing action-compatible squares from fresh columns, at a
single vertex even without knowing that vertex itself is ambient.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale
open Active
open scoped Ac

variable {A C : Ac.{0}} [Tensor A] {F : AF A C} {T : ActionA C A}
  (z : (ActionA.regular A).ModData T F) {S : Store}

structure Chord (z : (ActionA.regular A).ModData T F) where
  x : C
  w : A
  row : Mor x (F w)
  play : A → C
  iso (a) : IsoA (play a) (T x a)

namespace Chord

variable {z} (c d : Chord z)

def hit (a) : Mor (c.play a) (F (c.w ⊗ₒ a)) :=
  (c.iso a).hom ≫ₐ z.aug c.row a

def At (x : Mor c.x d.x) (y : ∀ a, Mor (c.play a) (d.play a)) (a) :=
  y a ≫ₐ (d.iso a).hom = (c.iso a).hom ≫ₐ T.map x (aid a)

def Hears {D : Active F} (B : D.Bank)
    (y : ∀ a, Mor (c.play a) (d.play a)) :=
  ∀ (a) (p : Out F a), B.ok p →
    ∃ i j, i ≫ₐ c.hit (tUnit A) = c.hit a ≫ₐ D.wl _ p ∧
      j ≫ₐ d.hit (tUnit A) = d.hit a ≫ₐ D.wl _ p ∧
      i ≫ₐ y (tUnit A) = y a ≫ₐ j

lemma recognize {D : Active F} (V : D.Vault S) (e : z.active = D)
    {r} (deep : V.Deep r) (full : ∀ ⦃a b⦄ (u : Mor (F a) (F b)), V.holds ⊤ u)
    {b} (bank : S.Bank b) (ic : Piece c.row) (id : Piece d.row)
    {x : Mor c.x d.x} {y : ∀ a, Mor (c.play a) (d.play a)}
    (unit : c.At d x y (tUnit A))
    (test : c.Hears d (V.bank b) y) :
    ∀ a, c.At d x y a := by
  subst D
  obtain ⟨t,ht⟩ := ic
  let u := t ≫ₐ x ≫ₐ d.row
  have square : x ≫ₐ d.row = c.row ≫ₐ u := by unfold u; rw [raₐ% ht]
  let good (a) := y a ≫ₐ d.hit a = c.hit a ≫ₐ z.active.wr u a
  have start : good (tUnit A) := by
    unfold At at unit
    unfold good hit
    rw [raₐ% unit,z.aug_map square,Mor.seq_assoc]
  unfold good at start
  intro a
  have pulse (p : Out F a) (hp : V.holds b p) (fresh : z.active.Commute u p) :
      (y a ≫ₐ d.hit a) ≫ₐ z.active.wl _ p =
        (c.hit a ≫ₐ z.active.wr u a) ≫ₐ z.active.wl _ p := by
    obtain ⟨i,j,l,h,k⟩ := test a p hp
    rw [Mor.seq_assoc, ← h, ← raₐ% k, start, raₐ% l, Mor.seq_assoc, fresh.eq]
  obtain ⟨r,-,s,h⟩ := V.tiny u (full u)
  have h' := deep.fresh bank a r s (fun p _ => z.active.Commute u p)
    (fun _ _ hp _ => V.commute h hp disjoint_sdiff_self_right)
  have step : good a := by
    have g := h' (fun f => (y a ≫ₐ d.hit a) ≫ₐ z.active.wl _ f =
        (c.hit a ≫ₐ z.active.wr u a) ≫ₐ z.active.wl _ f)
      (by simp) (fun _ _ p q => by rw [wl_add,Mor.seq_add,Mor.seq_add,p,q])
      (fun p _ hp _ fresh => by
        rw [Active.wl_seq,← Mor.seq_assoc,pulse p hp fresh,Mor.seq_assoc])
    rw [wl_aid,Mor.seq_aid,Mor.seq_aid] at g
    exact g
  apply (z.aug_piece id a).cancel
  rw [Mor.seq_assoc,Mor.seq_assoc,z.aug_map square,← Mor.seq_assoc (c.iso a).hom]
  exact step

end Chord
end OAI.NumberTheory.Langlands.LatticeModifications.Tale
