module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.SnPair
public import OAI.NumberTheory.Transcendence.Geo.Topos.Basic
public import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# The valuation site on good pairs

Points are maps from the ground field to a valuation ring. The fibre functor
is given by points, valued in that ring, of the **open** part of a pair.
We require certain flatness/density properties. In characteristic zero these
properties are automatic for every valuation ring (resolution of singularities);
putting them on points here keeps that proof independent of definitions.

Every separated finite type scheme gives a sheaf on this site.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deligne

variable {K : Type} [Field K]

structure Refines {V : Type} [CommRing V] (s : (Sp K).pt V) : Prop where
  exists_lift (Y : SchFT K) (x : Y.pt s) :
    ∃ (W : SNC K) (z : W.U.pt s) (f : W.U ⟶ Y), f.pt z = x
  pair {X Y : SNC K} (x : X.U.pt s) (y : Y.U.pt s) :
    ∃ (W : SNC K) (z : W.U.pt s) (f : W ⟶ X) (g : W ⟶ Y),
      f.U.pt z = x ∧ g.U.pt z = y
  equalize {X Y : SNC K} (f g : X ⟶ Y) (x : X.U.pt s) :
    f.U.pt x = g.U.pt x →
    ∃ (W : SNC K) (z : W.U.pt s) (i : W ⟶ X),
      i.U.pt z = x ∧ i ≫ f = i ≫ g
  equalizeU {X : SNC K} {Y : SchFT K} (f g : X.U ⟶ Y) (x : X.U.pt s) :
    f.pt x = g.pt x →
    ∃ (W : SNC K) (z : W.U.pt s) (i : W ⟶ X),
      i.U.pt z = x ∧ i.U ≫ f = i.U ≫ g

/-- Characteristic-zero refinement property (target lemma). -/
class ValDensity : Prop where
  all {K : Type} [Field K] [CharZero K]
    {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    (s : (Sp K).pt V) : Refines s

structure ValPt (K : Type) [Field K] where
  V : Type
  [ring : CommRing V]
  [domain : IsDomain V]
  [valRing : ValuationRing V]
  base : K →+* V
  refines' : ∀ {k : Type} [Field k] (σ : k →+* K), Refines (Sp.pt (base.comp σ))

namespace ValPt

attribute [instance] ring domain valRing

def s (p : ValPt K) : (Sp K).pt p.V := Sp.pt p.base

theorem refines (p : ValPt K) : Refines p.s := p.refines' (RingHom.id _)

def restrict {L : Type} [Field L] (σ : K →+* L) (p : ValPt L) : ValPt K where
  V := p.V
  base := p.base.comp σ
  refines' τ := p.refines' (σ.comp τ)

def of [ValDensity] [CharZero K] {V : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    (s : K →+* V) : ValPt K where
  V := V
  base := s
  refines' {k} _ σ := by
    have : CharZero k := σ.charZero
    exact ValDensity.all _

end ValPt

/-- The valuation site on good pairs. -/
abbrev valSite (K : Type) [Field K] : Site where
  Obj := SNC K
  pt := ValPt K
  ptOver X p := X.U.pt p.s
  map f _ := (SnPair.Hom.U f).pt
  map_id _ _ := SFT.pt_id _
  map_comp _ _ _ _ := SFT.pt_comp _ _ _
  inhabited p := by
    obtain ⟨X, x, _⟩ := p.refines.exists_lift ⟨Sp K, 𝟙 _⟩ ⟨p.s, Scheme.pt.pt_id _⟩
    exact ⟨X, ⟨x⟩⟩
  refine_pair {p} := p.refines.pair
  refine_eq {_ _} f g {p} := p.refines.equalize f g


section

variable {p : ValPt K} {X Y Z : SchFT K}

/-- Common refinement over an arbitrary target. -/
theorem refine_over {S T : SNC K} (f : S.U ⟶ X) (g : T.U ⟶ X)
    (x : S.U.pt p.s) (y : T.U.pt p.s) (h : f.pt x = g.pt y) :
    ∃ (W : SNC K) (z : W.U.pt p.s) (i : W ⟶ S) (j : W ⟶ T),
      i.U.pt z = x ∧ j.U.pt z = y ∧ i.U ≫ f = j.U ≫ g := by
  obtain ⟨W, z, i, j, rfl, rfl⟩ := p.refines.pair x y
  obtain ⟨W', z', k, rfl, hh⟩ := p.refines.equalizeU (i.U ≫ f) (j.U ≫ g) z (by simpa)
  exact ⟨W', z', k ≫ i, k ≫ j, SFT.pt_comp .., SFT.pt_comp .., by simpa using hh⟩

def valBasis (X : SchFT K) :
    Sheets.Basis (S := valSite K) (fun p => X.pt p.s) where
  Basic {W} s := ∃ f : W.U ⟶ X, s = fun _ => f.pt
  res i _ hs := by
    obtain ⟨f, rfl⟩ := hs
    exact ⟨i.U ≫ f, funext fun _ => funext fun _ => (SFT.pt_comp ..).symm⟩
  exists_basic {p} x := by
    obtain ⟨W, z, f, h⟩ := p.refines.exists_lift X x
    exact ⟨W, z, _, ⟨f, rfl⟩, h⟩
  local_eq hs ht p x h := by
    obtain ⟨f, rfl⟩ := hs
    obtain ⟨g, rfl⟩ := ht
    obtain ⟨W, z, i, e, hi⟩ := p.refines.equalizeU f g x h
    refine ⟨W, z, i, e, fun q y => ?_⟩
    exact (SFT.pt_comp ..).symm.trans ((congrArg (fun k => k.pt y) hi).trans (SFT.pt_comp ..))

def valSheets (X : SchFT K) : Sheets (S := valSite K) (fun p => X.pt p.s) :=
  (valBasis X).generate

def valRep (X : SchFT K) : Sh (valSite K) := ⟨_, valSheets X⟩

theorem valSheets_good {W : SNC K} (f : W.U ⟶ X) :
    (valSheets X).Good (U := W) (fun _ => f.pt) :=
  (valBasis X).good ⟨f, rfl⟩

theorem valSheets_open (W : SNC K) : valSheets W.U = (valSite K).chart W := by
  symm
  apply Sheets.eq_of_le
  exact Sheets.Good.map ((valSheets_good (𝟙 W.U)).congr fun _ _ => SFT.pt_id _)

theorem valSheets_map {A : (valSite K).pt → Type*} {a : Sheets A}
    {f : ∀ p : ValPt K, X.pt p.s → A p}
    (h : ∀ (W : SNC K) (g : W.U ⟶ X),
      a.Good (U := W) (fun p z => f p (g.pt z))) : (valSheets X).Map a f :=
  (valBasis X).map (by rintro _ _ ⟨g, rfl⟩; exact h _ g)

def valRepMap (f : X ⟶ Y) : (valRep X).Hom (valRep Y) :=
  ⟨fun _ => f.pt, valSheets_map fun _ g =>
    (valSheets_good (g ≫ f)).congr fun _ _ => SFT.pt_comp ..⟩

@[simp] theorem valRepMap_id : valRepMap (𝟙 X) = (valRep X).sheets.id := by
  exact Sheets.Hom.ext (funext fun _ => funext fun _ => SFT.pt_id _)

theorem valRepMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    valRepMap (f ≫ g) = (valRepMap g).comp (valRepMap f) := by
  exact Sheets.Hom.ext (funext fun _ => funext fun _ => SFT.pt_comp ..)

theorem interpolate {A : Sort*}
    (a : ∀ (W : SNC K), (W.U ⟶ X) → W.U.pt p.s → A)
    (h : ∀ (W W' : SNC K) (i : W' ⟶ W) f z,
      a W' (i.U ≫ f) z = a W f (i.U.pt z)) :
    ∃ v : X.pt p.s → A, ∀ W f z, v (SFT.Hom.pt f z) = a W f z := by
  choose W z f e using p.refines.exists_lift X
  refine ⟨fun x => a (W x) (f x) (z x), fun T g y => ?_⟩
  dsimp only
  obtain ⟨R, r, i, j, hi, hj, sq⟩ := refine_over (p := p) (f (g.pt y)) g (z _) y (e _)
  exact calc
    _ = a R (i.U ≫ f (g.pt y)) r := by rw [h, hi]
    _ = _ := by rw [sq, h, hj]

end
end OAI.NumberTheory.Transcendence.Deligne
