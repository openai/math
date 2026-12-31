module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Rest
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.CrystalMap
public import OAI.NumberTheory.Langlands.AG.GD.FiberChar
import Mathlib.RingTheory.Flat.LocallyFree

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X}
    {f : X ⟶ Y} {p : ℕ}

structure Melody (p : ℕ) (c : G.Char) (L : ELine G) where
  key {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) : L.sheaf.val.obj x
  nat {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B)
    {x : X A} {y} (h : X.map φ x = y) :
    L.sheaf.val.map φ h (key x) = key y
  act {A : CommAlgCat.{0} k} [PerfectRing A p] {x y : X A} {a}
    (h : G.Edge a x y) :
    L.sheaf.act h (key x) = c.fn a • key y
  span {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) (v : L.sheaf.val.obj x) :
    ∃ r : A, r • key x = v

private lemma top_iso {A B C : Type} [CommRing A] [AddCommGroup B] [Module A B]
    [AddCommGroup C] [Module A C] (b : HasRank A B 1) (c : HasRank A C 1)
    (g : B →ₗ[A] C) (h : Function.Surjective g) : Function.Bijective g := by
  obtain ⟨_,_⟩ := b.toFiniteProjective
  obtain ⟨_,_⟩ := c.toFiniteProjective
  apply Module.bijective_of_surjective_of_rankAtStalk_eq h
  intro m _
  rw [b.rank,c.rank]

variable [Fact p.Prime] [CharP k p] [PerfectRing k p] [ChartedAPI k]

lemma Melody.cls {c : G.Char} {L} (m : Melody p c L)
    (cx : Charted X) (ca : Charted G.arr) : c.line.cls = L.cls := by
  apply (ELine.cls_eq_iff ..).mpr
  refine Vocal.iso (p := p)
    ⟨⟨fun x => LinearMap.toSpanSingleton _ _ (m.key x),?_⟩,?_,
      fun x => top_iso (c.line.isLine x) (L.isLine x) _ (m.span x)⟩ cx ca
  · intro A B _ _ φ x y h a
    change L.sheaf.val.map φ h ((a:A) • m.key x) = φ a • m.key y
    rw [QC.map_smul',m.nat]
  · intro A _ x y a h r
    change (c.fn a * (r:A)) • m.key y = L.sheaf.act h ((r:A) • m.key x)
    rw [map_smul,m.act,← mul_smul,mul_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
