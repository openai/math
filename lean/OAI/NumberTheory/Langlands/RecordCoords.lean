module

public import OAI.NumberTheory.Langlands.Recording.RoomParity
public import OAI.CategoryTheory.Langlands.AllBasic
public import OAI.NumberTheory.Langlands.Recording.Matched
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-! # Record coordinates from bases in each pair -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac
open bipro

namespace BiproData

variable {C : Ac} {J : Type*} {X : J → C}

@[instance_reducible]
def transport (P : BiproData X) {Y : C} (e : IsoA Y P.obj) : BiproData X where
  obj := Y
  incl i := P.incl i ≫ₐ e.inv
  proj i := e.hom ≫ₐ P.proj i
  diag _ := by simp [P.diag]
  off h := by simp [P.off h]
  ext_out h := e.inv_isIso.cancel_left.mp (P.ext_out fun i => by simpa using h i)

variable [Finite J] (P Q : BiproData X)

def between : IsoA P.obj Q.obj :=
  P.iso.trans Q.iso.symm

lemma incl_between_inv (i) : Q.incl i ≫ₐ (P.between Q).inv = P.incl i := by
  simp only [between, IsoA.trans_inv, IsoA.symm_inv]
  rw [← Mor.seq_assoc, incl_iso_hom, incl_iso_inv]

lemma between_hom_proj (i) : (P.between Q).hom ≫ₐ Q.proj i = P.proj i := by
  simp [between]

end BiproData

namespace Recording.Record

open CategoryTheory.Langlands

variable {C : Ac.{0}} [Tensor C] [Abel C] {I S L R : Type}
    [Finite I] [Finite L] [LinearOrder L] {A : Room I C}
    (X : S → C) (p : S → Equiv.Perm I) {P : A.PairLayers L}
    (r : Label S I L R) (e : Room.Splitting P)


variable (P) in
abbrev page (s : S) (l : I → L) :=
  tAll fun i => (P i (p s i)).obj (l i)

@[instance_reducible]
def slotData (s) : BiproData (page p P s) :=
  (tAllBipro fun i => (biproData _).transport (e i (p s i)).iso).transport (A.pairUp (p s))

def slotIncl (s l) : Mor (page p P s l) A.slot :=
  (slotData p e s).incl l

def slotProj (s l) : Mor A.slot (page p P s l) :=
  (slotData p e s).proj l

lemma slotProj_def (s l) :
    slotProj p e s l =
      (A.pairUp (p s)).hom ≫ₐ tAllMap (fun i => (e i (p s i)).row (l i)) := rfl

variable [Finite S]

attribute [local instance_reducible] target

@[instance_reducible]
def data : BiproData (target X p P) where
  obj := bipro X ⊗ₒ A.slot
  incl a := incl X a.1 ⊗ₐ slotIncl p e a.1 a.2
  proj a := proj X a.1 ⊗ₐ slotProj p e a.1 a.2
  diag a := by erw [tMap_seq_tMap, incl_proj, (slotData p e a.1).diag]; simp [target]
  off := by
    rintro ⟨s,l⟩ ⟨t,k⟩ h
    rw [tMap_seq_tMap]
    by_cases hst : s = t
    · subst t
      erw [(slotData p e s).off (show l ≠ k by rintro rfl; contradiction)]
      simp
    · rw [incl_proj_ne X hst, zero_tMap]
  ext_out h := by
    refine sector_ext_out X fun s =>
      ((tLeft (X s)).mapBipro (slotData p e s)).ext_out fun l => ?_
    have := h (s,l)
    rw [← wl_seq_wr, Mor.seq_assoc, Mor.seq_assoc] at this
    exact this

@[instance_reducible]
def dataOver : BiproData (fun a : Σ z, Fiber r z => out X p P r a.1 a.2) :=
  (data X p e).reindex (Equiv.sigmaFiberEquiv fun a => r a.1 a.2)

variable (P) in
abbrev stack (z) := bipro (out X p P r z)

variable [Finite R]

def coords : IsoA (bipro X ⊗ₒ A.slot) (bipro (stack X p P r)) :=
  (dataOver X p r e).between (nested _)

lemma coords_hom_proj {z} (a : Fiber r z) :
    (coords X p r e).hom ≫ₐ proj (stack X p P r) z ≫ₐ proj (out X p P r z) a =
      proj X a.1.1 ⊗ₐ slotProj p e a.1.1 a.1.2 :=
  (dataOver X p r e).between_hom_proj (nested _) ⟨z,a⟩

lemma incl_coords_inv {z} (a : Fiber r z) :
    incl (out X p P r z) a ≫ₐ incl (stack X p P r) z ≫ₐ (coords X p r e).inv =
      incl X a.1.1 ⊗ₐ slotIncl p e a.1.1 a.1.2 := by
  rw [← Mor.seq_assoc]
  exact (dataOver X p r e).incl_between_inv (nested _) ⟨z,a⟩

end Recording.Record
end OAI.NumberTheory.Langlands
