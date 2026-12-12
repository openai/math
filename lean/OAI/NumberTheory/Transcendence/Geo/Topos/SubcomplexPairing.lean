module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
public import OAI.NumberTheory.Transcendence.Geo.Topos.Pairing

/-!
# Restricting a pairing of complexes of sheaves
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh

variable {S : Site} {T : Site}
variable {X : CxSh S} {Y : CxSh S} {Z : CxSh S}
variable {U : CxSh T} {V : CxSh T} {W : CxSh T}
variable {K : Type*} [Ring K]
variable (p : Pairing X Y Z) {i j k : ℤ}

namespace Pairing

def MapsTo (A : X.Subcomplex) (B : Y.Subcomplex) (C : Z.Subcomplex) : Prop :=
  ∀ s, (p.app s).MapsTo (A s) (B s) (C s)

variable {A : X.Subcomplex} {B : Y.Subcomplex} {C : Z.Subcomplex}

def restrict (h : p.MapsTo A B C) : Pairing A.cx B.cx C.cx where
  app s := (p.app s).restrict (h s)
  map e := fun _ _ _ a b => p.map e a b

lemma maps_restrict (h : p.MapsTo A B C) :
    (p.restrict h).Maps p A.ι B.ι C.ι :=
  fun _ _ _ _ _ _ _ => rfl


variable {p}

lemma MapsArrow.restrict
    {D : U.Subcomplex} {E : V.Subcomplex} {F : W.Subcomplex} {q : Pairing U V W}
    {a b c} (m : p.MapsArrow q a b c)
    (hp : p.MapsTo A B C) (hq : q.MapsTo D E F) (ha hb hc) :
    (p.restrict hp).MapsArrow (q.restrict hq) (a.restrict ha) (b.restrict hb) (c.restrict hc) := by
  induction m using MapsArrow.inductionOn with
  | ofHom f a b c m =>
    exact ⟨rfl,rfl, fun t _ _ _ e x y => Subtype.ext (m t e x.val y.val)⟩

lemma Maps.restrict {U : CxSh S} {V : CxSh S} {W : CxSh S}
    {D : U.Subcomplex} {E : V.Subcomplex} {F : W.Subcomplex} {q : Pairing U V W}
    {a b c} (m : p.Maps q a b c)
    (hp : p.MapsTo A B C) (hq : q.MapsTo D E F) (ha hb hc) :
    (p.restrict hp).Maps (q.restrict hq) (a.restrict ha) (b.restrict hb) (c.restrict hc) :=
  fun s _ _ _ e x y => Subtype.ext (m s e x.val y.val)

lemma Bilinear.restrict [X.Scalar K] [Y.Scalar K] [Z.Scalar K]
    [A.Stable K] [B.Stable K] [C.Stable K]
    (m : p.Bilinear K) (hp : p.MapsTo A B C) :
    (p.restrict hp).Bilinear K :=
  fun s => (m s).restrict (hp s)

end Pairing

lemma truncLE.pairing (h : i+j ≤ k) :
    p.MapsTo (X.truncLE i) (Y.truncLE j) (Z.truncLE k) :=
  fun s => Cx.truncLE.pairing (p.app s) h

lemma cut.pairing (h : k ≤ i+j) :
    p.MapsTo (X.cut i) (Y.cut j) (Z.cut k) :=
  fun s => Cx.cut.pairing (p.app s) h

end OAI.NumberTheory.Transcendence.CxSh
