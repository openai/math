module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.PairTest
public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightOps
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigCup
public import OAI.NumberTheory.Transcendence.Geo.Betti.CrossS

/-!
# Weights respect cross products
-/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
open Deligne
attribute [local irreducible] Cx.Pairing.H Cx.Cross.cell Cell.coh

variable {i j k a b : ℤ}

lemma Deligne.FilTest.Pairs.onCoh
    {J : Type*} [Category* J] [CartesianMonoidalCategory J]
    {P : Jᵒᵖ ⥤ Cx} {Q : Jᵒᵖ ⥤ Cx} {R : Jᵒᵖ ⥤ Cx}
    {p : Cx.PairingF P Q R}
    {X : FilTest P} {Y : FilTest Q} {Z : FilTest R}
    (h : X.Pairs Y Z p) {A B : Cell J} (e : i+j=k)
    {x y} (hx : x ∈ X.onCoh A i a) (hy : y ∈ Y.onCoh B j b) :
    (p.cross.cell A B).H e x y ∈ Z.onCoh (A ⊗ B) k (a+b) := by
  obtain ⟨q,h,hq⟩ := h
  obtain ⟨r,hr⟩ := hq a b
  obtain ⟨x',hx'⟩ := hx
  obtain ⟨y',hy'⟩ := hy
  exact ⟨(r.cross.cell A B).H e x' y', by erw [hr.cross.cell.H, hx',hy',h.cross.cell.H]⟩

variable {K : Type} [Field K]


lemma Geo.weightTest_pairs (s : K →+* ℂ)
    {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (p : A →+ B →+ C) :
    (weightTest s A).Pairs (weightTest s B) (weightTest s C)
      (Betti.theoryViaCup (SFT.anFunctor (Sp.pt s)) p) :=
  (snTest_pairs (Coeffs.Pairing.const (anSites s) (Cx.single.pairing (zero_add 0) p))).extended

namespace Cell
open Geo

variable [ZigComparison] {s : K →+* ℂ} {X Y : Cell (SchFT K)}

lemma viaCup_mem_W {R S T : Type} [Ring R] [Ring S] [Ring T] (p : R →+ S →+ T)
    (h : i+j=k) {x y} (hx : x ∈ X.W s R i a) (hy : y ∈ Y.W s S j b) :
    ((Betti.viaCup (SFT.anFunctor (Sp.pt s)) p).cross.cell X Y).H h x y ∈
      (X ⊗ Y).W s T k (a+b) :=
  (mem_W_iff_of_zig (((ZigComparison.zigs X (Sp.pt s) _ _).zig_betSh x).cross
    ((ZigComparison.zigs Y _ _ _).zig_betSh y) p h)).mpr
      ((weightTest_pairs s p).onCoh h ((X.mem_W_iff ..).mp hx) ((Y.mem_W_iff ..).mp hy))

lemma crossB_mem_W {R : Type} [CommRing R]
    (h : i+j=k) {x y} (hx : x ∈ X.W s R i a) (hy : y ∈ Y.W s R j b) :
    crossB (Sp.pt s) R h x y ∈ (X ⊗ Y).W s R k (a+b) := by
  unfold crossB
  rw [crossS_apply]
  exact viaCup_mem_W (AddMonoidHom.mul : R →+ R →+ R) h hx hy

end Cell

end OAI.NumberTheory.Transcendence
