module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.Farm
import OAI.NumberTheory.Langlands.LatticeModifications.Reroute
import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Joint storage

A finite family of shoots fits in the bank storage after simultaneous
conjugation by invertible shoots. This deals with storage orthogonal to
all the probes and cuts.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Flight.Vault

open PIT Filter
open scoped Ac

section
variable {N C : Ac} [Tensor N] {F : AF N C}
variable (A : Active F)
variable (u : IsoA (F (tUnit N)) (F (tUnit N)))

def coat (X) : IsoA (F X) (F X) :=
  (F.iso (tLUnit X)).symm.trans ((A.wrIso u X).trans (F.iso (tLUnit X)))

lemma coat_left (X) :
    (coat A u X).hom =
      F.map (tLUnit X).inv ≫ₐ A.wr u.hom X ≫ₐ F.map (tLUnit X).hom := rfl

lemma coat_wr (X Y) :
    A.wr (coat A u X).hom Y = (coat A u (X ⊗ₒ Y)).hom := by
  rw [coat_left, coat_left, A.wr_seq, A.wr_seq, A.wr_passive, A.wr_passive]
  have k : (tLUnit X).hom ▷ₐ Y = (tAssoc ..).hom ≫ₐ (tLUnit _).hom := by strings
  have l : (tLUnit X).inv ▷ₐ Y ≫ₐ (tAssoc ..).hom = (tLUnit _).inv := by strings
  rw [k,F.map_seq, raₐ% A.wr_assoc, ← raₐ% F.map_seq,l]

lemma coat_right (X) :
    F.map (tRUnit X).hom ≫ₐ (coat A u X).hom =
      A.wl X u.hom ≫ₐ F.map (tRUnit X).hom := by
  have l : (tRUnit X).hom ≫ₐ (tLUnit X).inv = (tBraid ..).hom := by strings
  have r : (tRUnit X).hom = (tBraid ..).hom ≫ₐ (tLUnit X).hom := by strings
  rw [coat_left, ← raₐ% F.map_seq,l,r,F.map_seq,raₐ% A.wl_braid]

lemma coat_slide {X Y} {f g : Mor (F X) (F Y)}
    (h : A.wr f (tUnit N) ≫ₐ A.wl Y u.hom = A.wl X u.hom ≫ₐ A.wr g (tUnit N)) :
    (coat A u X).hom ≫ₐ g = f ≫ₐ (coat A u Y).hom := by
  rw [← (F.map_isIso (tRUnit X).hom_isIso).cancel_left, raₐ% coat_right]
  rw [← A.wr_unit g, ← raₐ% h, ← coat_right, raₐ% A.wr_unit]

end

variable {J : Type} [Fintype J]

section
variable {B : Bench} {Y : J → B.N} {X : J → B.N}
variable {r : B.S.Region}

omit [Fintype J] in
lemma common (f : ∀ j, B.Arr (X j) (Y j)) (s : Finset J) :
    ∃ t, B.S.Tiny t ∧ ∀ j ∈ s, B.s.Supports t (f j) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨⊥,B.S.tiny_bot, by simp⟩
  | insert j s _ ih =>
    obtain ⟨t,ht,h⟩ := ih
    obtain ⟨v,hv,k⟩ := B.s.exists_tiny (f j)
    refine ⟨t ⊔ v, ht.sup hv, fun j' h' => ?_⟩
    rcases Finset.mem_insert.mp h' with rfl | a
    · exact k.mono le_sup_right
    · exact (h j' a).mono le_sup_left

abbrev Key (B : Bench) := IsoA (B.F (tUnit _)) (B.F (tUnit _))

lemma packed (f : ∀ j, B.Arr (X j) (Y j)) (m : B.S.Move) :
    ∃ u : Key B, ∀ j,
      (coat B.A u (X j)).hom ≫ₐ B.s.move m (f j) =
        f j ≫ₐ (coat B.A u (Y j)).hom := by
  obtain ⟨t,ht,h⟩ := common f Finset.univ
  obtain ⟨k,_,_,_,a,b⟩ := B.S.extend m ht
  obtain ⟨u,_,g⟩ := B.s.inner (ht.sup (ht.act m)) b
  exact ⟨u,fun j => by rw [← h j (Finset.mem_univ _) a]; exact coat_slide _ _ (g _)⟩

end

variable {I : Type} {M : Machine I}

public structure Lock (M : Machine I) (x : Grain M.N) where
  hom : Shoot M x x
  inv : Shoot M x x
  hom_inv : hom.seq inv = Shoot.id M x
  inv_hom : inv.seq hom = Shoot.id M x


def handle (u : ∀ i, Key (M.bench i)) (x : Grain M.N) : Lock M x where
  hom i := Ent.ofEq _ _ rfl (coat (M.bench i).A (u i) ((x.atom i).aux)).hom
  inv i := Ent.ofEq _ _ rfl (coat (M.bench i).A (u i) ((x.atom i).aux)).inv
  hom_inv := by
    unfold Shoot.seq Shoot.val
    funext i
    rw [Ent.ofEq_seq,IsoA.hom_inv]
    rfl
  inv_hom := by
    unfold Shoot.seq Shoot.val
    funext i
    rw [Ent.ofEq_seq,IsoA.inv_hom]
    rfl

public lemma secure {a : J → Grain M.N} {x}
    {U : UFrame I} {r : Region M} (bank : BankZone U r)
    (f : ∀ j, Shoot M (a j) x) :
    ∃ (u : Lock M x) (v : ∀ j, Lock M (a j)) (g : ∀ j, Shoot M (a j) x),
      (∀ j, (v j).hom.seq (g j) = (f j).seq u.hom) ∧
      ∀ j, ∀ᶠ i in U.f, (M.bench i).s.Supports (r i) ((g j).val i).arr := by
  classical
  let m i := if h : (M.bench i).S.Bank (r i) then h.choose else 1
  choose u hu using fun i => packed (fun j => ((f j).val i).arr) (m i)
  let g j : Shoot M (a j) x := fun i => (M.bench i).s.move (m i) ((f j).val i).arr
  refine ⟨handle u x,fun j => handle u (a j),g,?_,?_⟩
  · intro j
    funext i
    apply Ent.square (Car.like_ofEq (e := rfl) ..) (Car.like_ofEq (e := rfl) ..) (Car.Like.refl _) (Car.Like.refl _)
    rw [coat_wr]
    exact hu i j
  · intro j
    filter_upwards [bank] with i h
    exact ((M.bench i).s.supports_move (m i) _).mono (by unfold m; rw [dite_eq_left h]; exact h.choose_spec)

end OAI.NumberTheory.Langlands.LatticeModifications.Flight.Vault
