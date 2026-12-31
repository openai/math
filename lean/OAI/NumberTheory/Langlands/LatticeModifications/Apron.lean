module

public import OAI.NumberTheory.Langlands.Active.ActiveMore
public import OAI.NumberTheory.Langlands.BiproWhisker
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Opening a tensor expression at a spectator

We will need to understand insertion of spectators at a seed as
seen by a test. Here we do the tensor gymnastics for the maps changing
the spectator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

/-- Tensor expression with an object slot; also presented as a simple
product. -/
structure Apron (N : Ac) [Tensor N] where
  plug : N → N
  body : N
  fit (x) : IsoA (body ⊗ₒ x) (plug x)

namespace Apron

open CategoryTheory.Langlands

variable {N C : Ac} [Tensor N] (P : Apron N) {F : AF N C}
  (A : Active F) {x y a b : N}

/-- An arrow seen at the slot. -/
def Sees (f : Mor (F x) (F y)) (g : Mor (F (P.plug x)) (F (P.plug y))) : Prop :=
  A.wl P.body f ≫ₐ F.map (P.fit y).hom = F.map (P.fit x).hom ≫ₐ g

def cut (x a : N) : IsoA (P.plug x ⊗ₒ a) (P.body ⊗ₒ x ⊗ₒ a) :=
  ((tRight a).iso (P.fit x).symm).trans (tAssoc ..)

/-- Insertion behind the slot. -/
def step (x a : N) : IsoA (P.plug x ⊗ₒ a) (P.plug (x ⊗ₒ a)) :=
  (cut P x a).trans (P.fit _)


private lemma cut_hom : (P.cut x a).hom =
    (P.fit x).inv ▷ₐ a ≫ₐ (tAssoc ..).hom := rfl

private lemma cut_nat (f : Mor (F a) (F b)) :
    A.wl (P.plug x) f ≫ₐ F.map (P.cut x b).hom =
      F.map (P.cut x a).hom ≫ₐ A.wl P.body (A.wl x f) := by
  rw [cut_hom,cut_hom,F.map_seq,F.map_seq,raₐ% A.wl_natural,A.wl_assoc,Mor.seq_assoc]

private lemma cut_unit :
    F.map (P.cut x (tUnit _)).hom ≫ₐ
      A.wl P.body (F.map (tRUnit x).hom) ≫ₐ F.map (P.fit x).hom =
    F.map (tRUnit (P.plug x)).hom := by
  rw [A.wl_passive,← F.map_seq,← F.map_seq,cut_hom,Mor.seq_assoc,
    raₐ% tAssoc_tRUnit,raₐ% tRUnit_nat,IsoA.inv_hom,Mor.seq_aid]

variable {A P}
lemma Sees.swap {f : Mor (F a) (F b)} {g}
    (h : P.Sees A (A.wl x f) g) :
    A.wl (P.plug x) f ≫ₐ F.map (P.step x b).hom =
      F.map (P.step x a).hom ≫ₐ g := by
  unfold Sees at h
  unfold step
  simp only [IsoA.trans_hom,F.map_seq,Mor.seq_assoc,raₐ% cut_nat,h]

lemma Sees.exit {f : Mor (F a) (F (tUnit N))} {g}
    (h : P.Sees A (A.wl x f ≫ₐ F.map (tRUnit x).hom) g) :
    A.wl (P.plug x) f ≫ₐ F.map (tRUnit _).hom =
      F.map (P.step x a).hom ≫ₐ g := by
  unfold Sees at h
  rw [← cut_unit P A, raₐ% cut_nat, ← raₐ% A.wl_seq, h, step, IsoA.trans_hom,
    F.map_seq, Mor.seq_assoc]

lemma Sees.enter {f : Mor (F (tUnit N)) (F b)} {g}
    (h : P.Sees A (F.map (tRUnit x).inv ≫ₐ A.wl x f) g) :
    A.wl (P.plug x) f ≫ₐ F.map (P.step x b).hom =
      F.map (tRUnit _).hom ≫ₐ g := by
  unfold Sees at h
  rw [step,IsoA.trans_hom,F.map_seq,raₐ% cut_nat,← raₐ% cut_unit P A,
    ← h, ← raₐ% A.wl_seq, ← raₐ% F.map_seq,IsoA.hom_inv,F.map_aid,Mor.aid_seq]

abbrev left (z : N) : Apron N :=
  ⟨fun x => z ⊗ₒ x, z, fun _ => IsoA.refl _⟩

lemma sees_left (z : N) (f : Mor (F x) (F y)) :
    (left z).Sees A f (A.wl z f) := by simp [left, Sees]

abbrev extend (P : Apron N) (z : N) : Apron N where
  body := z ⊗ₒ P.body
  plug x := P.plug x ⊗ₒ z
  fit x := (tAssoc ..).trans (((tLeft z).iso (P.fit x)).trans (tBraid ..))

lemma Sees.extend {f : Mor (F x) (F y)} {g} (h : P.Sees A f g) (z) :
    (P.extend z).Sees A f (A.wr g z) := by
  change A.wl (z ⊗ₒ P.body) f ≫ₐ F.map ((tAssoc ..).hom ≫ₐ
    z ◁ₐ (P.fit y).hom ≫ₐ (tBraid ..).hom) =
    F.map ((tAssoc ..).hom ≫ₐ z ◁ₐ (P.fit x).hom ≫ₐ (tBraid ..).hom) ≫ₐ A.wr g z
  unfold Sees at h
  simp only [F.map_seq,Mor.seq_assoc]
  rw [raₐ% A.wl_assoc,← A.wl_passive, ← raₐ% A.wl_seq,h,A.wl_seq,Mor.seq_assoc,
    A.wl_passive,A.wl_braid]

variable {ι : Type*} [Finite ι] (p : ι → Apron N)

abbrev sum : Apron N where
  body := bipro fun i => (p i).body
  plug x := bipro fun i => (p i).plug x
  fit x := (bipro.wrIso _ _).trans (bipro.iso fun i => (p i).fit x)

lemma incl_fit_sum (i) :
    bipro.incl (fun i => (p i).body) i ▷ₐ x ≫ₐ ((sum p).fit x).hom =
      ((p i).fit x).hom ≫ₐ bipro.incl (fun i => (p i).plug x) i := by
  simp only [sum,IsoA.trans_hom,raₐ% bipro.incl_wrIso_hom,bipro.iso_hom,bipro.incl_map]

lemma sees_sum {f : Mor (F x) (F y)} {g}
    (r : ∀ i, Mor (F ((p i).plug x)) (F ((p i).plug y)))
    (h : ∀ i, (p i).Sees A f (r i))
    (hr : ∀ i, F.map (bipro.incl (fun i => (p i).plug x) i) ≫ₐ g =
      r i ≫ₐ F.map (bipro.incl (fun i => (p i).plug y) i)) :
    (sum p).Sees A f g := by
  let B i := (p i).body
  have e (i) :
      F.map (bipro.incl B i ▷ₐ x) ≫ₐ A.wl (bipro B) f ≫ₐ F.map ((sum p).fit y).hom =
      F.map (bipro.incl B i ▷ₐ x) ≫ₐ F.map ((sum p).fit x).hom ≫ₐ g := by
    unfold Sees at h
    rw [← raₐ% A.wl_natural,← F.map_seq,incl_fit_sum,F.map_seq,raₐ% h,
      ← raₐ% F.map_seq (bipro.incl B i ▷ₐ x),incl_fit_sum,F.map_seq,Mor.seq_assoc,hr]
  exact (F.mapBipro ((tRight x).mapBipro (biproData B))).ext_out e

end Apron
end OAI.NumberTheory.Langlands.LatticeModifications
