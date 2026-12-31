module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Strips
public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Bundle

/-!
# Residues of unit steps in a stave
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space QC CategoryTheory

variable {p n d : ℕ} [Fact p.Prime]
variable {k : Type} [CommRing k] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y}
  {s : GhostSystem p G n} {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr]

local notation "Te" => WittVector.teichmuller p
local notation "V" => Lat.Vec p n

namespace Ribbon

variable (w : Stave s d)

abbrev slot (x : X A) (i) := ((w.v i).atPt x).sub

def tone (i : Fin d) : Line X :=
  ⟨((w.v i.castSucc).quot _ (w.step i).le).val, (w.step i).hasRank⟩

def blow (x : X A) (i : Fin d) :
    w.slot x i.castSucc →ₛₗ[WittVector.constantCoeff (p := p) (R := A)]
      (w.tone i).sheaf.obj x :=
  (w.v i.castSucc).proj _ (w.step i).le x

/-- Input is in lattice i and has stated residue in unit quotient line. -/
def Note (x : X A) (i : Fin d) (v : V A) (a : (w.tone i).sheaf.obj x) : Prop :=
  ∃ h, a = w.blow x i ⟨v,h⟩

variable {w} {x : X A} {y : X B} {i : Fin d}
  {v z : Lat.Vec p n A} {a b : (w.tone i).sheaf.obj x}

lemma Note.mem : w.Note x i v a → v ∈ w.slot x i.castSucc
  | ⟨h,_⟩ => h

lemma Note.unique : w.Note x i v a → w.Note x i v b → a = b
  | ⟨_,h⟩, ⟨_,k⟩ => h.trans k.symm

lemma note_zero : w.Note x i v 0 ↔ v ∈ w.slot x i.succ := by
  constructor
  · rintro ⟨h,e⟩
    exact ((w.step i).proj_eq_zero x ⟨v,h⟩).mp e.symm
  · intro h
    exact ⟨(w.step i).le x h, ((w.step i).proj_eq_zero x _).mpr h |>.symm⟩

lemma note_surj (a : (w.tone i).sheaf.obj x) : ∃ v, w.Note x i v a := by
  obtain ⟨v,e⟩ := (w.v i.castSucc).surj_proj _ (w.step i).le x a
  exact ⟨v.val, v.property, e.symm⟩

lemma Note.sub : w.Note x i v a → w.Note x i z b → w.Note x i (v-z) (a-b) := by
  rintro ⟨hv,rfl⟩ ⟨hz,rfl⟩
  refine ⟨Submodule.sub_mem _ hv hz, ?_⟩
  rw [← map_sub]; rfl

lemma Note.scale (c : A) : w.Note x i v a → w.Note x i (Te c • v) (c • a) := by
  rintro ⟨hv,rfl⟩
  refine ⟨Submodule.smul_mem _ _ hv, ?_⟩
  simpa using
    ((w.blow x i).map_smulₛₗ (Te c) ⟨v,hv⟩).symm

lemma Note.map (φ : A ⟶ B) (e : X.map φ x = y) :
    w.Note x i v a →
    w.Note y i (Lat.mapVec φ.hom.toRingHom v) ((w.tone i).sheaf.map φ e a) := by
  rintro ⟨hv,rfl⟩
  exact ⟨((w.v i.castSucc).base φ e ⟨v,hv⟩).property,
    (w.v i.castSucc).map_proj _ (w.step i).le φ e ⟨v,hv⟩⟩

lemma note_all (hv : v ∈ w.slot x 0) :
    (∀ i, w.Note x i v 0) ↔ v ∈ w.slot x (Fin.last d) := by
  simp_rw [note_zero]
  refine ⟨fun h => ?_, fun h i => w.anti_stave (Fin.le_last _) x h⟩
  suffices ∀ j, v ∈ w.slot x j from this _
  exact Fin.cases hv h

end Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
