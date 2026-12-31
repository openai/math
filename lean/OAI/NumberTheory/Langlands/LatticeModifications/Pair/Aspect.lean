module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.ScopeOps
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Gauge.Ratio
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Arrows viewed in the mist

Given an object in mist presented by a family, an arrow in mist
matches a family through that presentation. Read kernels, ranges,
properties monic and epic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Gauge DG _root_.CategoryTheory
open scoped Ac

variable {I : Type} {g : Gauge I}
  {E : I → Ac.{0}} [∀ i, Abel (E i)] [∀ i, Measured (E i)] [Serre.Available.{0}]
  {X Y Z : g.space E} {x y z : ∀ i, E i}

def Aspect (a : IsoA X (g.obj x)) (b : IsoA Y (g.obj y))
    (m : Mor X Y) (f : ∀ i, Mor (x i) (y i)) : Prop :=
  m ≫ₐ b.hom = a.hom ≫ₐ g.arrow f

namespace Aspect

variable {a : IsoA X (g.obj x)} {b : IsoA Y (g.obj y)} {c : IsoA Z (g.obj z)}
    {m : Mor X Y} {f : ∀ i, Mor (x i) (y i)} (h : Aspect a b m f)
include h

lemma seq {n : Mor Y Z} {r : ∀ i, Mor (y i) (z i)} (k : Aspect b c n r) :
    Aspect a c (m ≫ₐ n) (fun i => f i ≫ₐ r i) := by
  unfold Aspect at *
  rw [Mor.seq_assoc,k,← Mor.seq_assoc,h,Mor.seq_assoc,arrow_seq]

lemma ker : a.hom.push m.ker = g.sub (fun i => (f i).ker) := by
  rw [sub_ker, ← b.hom_monic.ker_seq, h, Mor.ker_seq, a.hom_epic.push_pull]

lemma range : b.hom.push m.range = g.sub (fun i => (f i).range) := by
  rw [sub_range, ← Mor.range_seq,h,a.hom_epic.range_seq]

lemma monic :
    m.Monic ↔ g.bar (fun i => (len _).sb (f i).ker) = 0 := by
  rw [Mor.monic_iff_ker,← a.hom_monic.push_injective.eq_iff,Mor.push_bot,h.ker,sub_ker,
    ← Mor.monic_iff_ker,arrow_monic]

lemma epic :
    m.Epic ↔ g.bar (fun i => len _ (f i).range.quot) = 0 := by
  rw [Mor.epic_iff_range,← b.hom_monic.push_injective.eq_iff,Mor.push_top,b.hom_epic.range,
    h.range,sub_range,← Mor.epic_iff_range,arrow_epic]

lemma ker_eq {n : Mor X Z} {r : ∀ i, Mor (x i) (z i)} (k : Aspect a c n r) :
    m.ker = n.ker ↔ g.bar (fun i => (len _).sbDist (f i).ker (r i).ker) = 0 := by
  rw [← a.hom_monic.push_injective.eq_iff,h.ker,k.ker,sub_eq]

lemma eq {n : Mor X Y} {r : ∀ i, Mor (x i) (y i)} (k : Aspect a b n r)
    (e : ∀ i, f i = r i) : m = n :=
  b.hom_monic.cancel.mp (by rw [h,k,funext e])

omit h

lemma raw (g : Gauge I) (f : ∀ i, Mor (x i) (y i)) :
    Aspect (.refl _) (.refl _) (g.arrow f) f := by simp [Aspect]

lemma toIso (b : IsoA Y (g.obj y)) (e : ∀ i, IsoA (x i) (y i)) :
    Aspect (.refl _) b ((g.iso e).trans b.symm).hom (fun i => (e i).hom) := by
  simp [Aspect]
  rfl

lemma inv {M : IsoA X Y} {e : ∀ i, IsoA (x i) (y i)}
    (k : Aspect a b M.hom (fun i => (e i).hom)) :
    Aspect b a M.inv (fun i => (e i).inv) := by
  apply M.hom_epic.cancel.mp
  rw [IsoA.hom_inv_seq, ← Mor.seq_assoc,k,Mor.seq_assoc,← arrow_seq]
  simp

lemma raw_eq {m : Mor (g.obj x) (g.obj y)} (k : Aspect (.refl _) (.refl _) m f) :
    m = g.arrow f :=
  k.eq (raw ..) (fun _ => rfl)

lemma raw_ker {m : Mor (g.obj x) Y} (k : Aspect (.refl _) b m f) :
    m.ker = g.sub (fun i => (f i).ker) := by simpa using k.ker

end Aspect

variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] {P : BUP.Prices C}
  {F : ∀ i, AF (C i).triCat.ac (E i)} {V : AF (g.world P).ac (g.space E)}

lemma Collect.aspect (v : Collect g P F V) (X Y : g.Air P) (f : ∀ i, X.1 i ⟶ Y.1 i) :
    Aspect (v.app X) (v.app Y) (V.onTri (X.map Y f)) (fun i => (F i).onTri (f i)) :=
  v.map X Y f

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
