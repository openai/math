module

public import OAI.NumberTheory.Transcendence.Geo.Log.Weight
public import OAI.NumberTheory.Transcendence.Geo.Log.Subtheory
public import OAI.NumberTheory.Transcendence.Geo.Deligne.FilteredRG

/-! # Weight filtration on de Rham sheaves -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace DiffSh

variable {X : Site} {A : RingSh X} {P : PrelogSh A} (D : DiffSh P)

open Site

private lemma step
    {F H L : X.pt → Type*} {a : Sheets F} {b : Sheets H} {c : Sheets L}
    {pf : ∀ p, F p → Prop} {ph : ∀ p, H p → Prop} {pl : ∀ p, L p → Prop}
    (f : ∀ p, F p → H p → L p) (hf : a.Map₂ b c f)
    (m : ∀ p x y, pf p x → ph p y → pl p (f p x y))
    {p} {x} {y} (hx : G.Pred pf (a.coact p x)) (hy : G.Pred ph (b.coact p y)) :
    G.Pred pl (c.coact p (f p x y)) := by
  rw [hf.coact]
  exact hx.map₂ hy m

lemma open_weight (m : ℤ) :
    D.cdga.sheets.Open (fun p => (D.stalk p).Weight m) := by
  rw [Sheets.open_iff_coact]
  intro p x h
  have tmp := G.pred_true (A.sheets.coact p 0)
  induction h with
  | zero =>
    exact step (fun _ _ _ => 0)
      (fun _ _ _ _ _ => Sheets.good_zero _ _) (fun _ _ _ _ _ => Diff.Weight.zero) tmp tmp
  | add _ _ hx hy =>
    exact step (fun p x y => (x + y : (D.stalk p).Forms)) (fun _ _ _ => Sheets.Good.add)
      (fun _ _ _ => Diff.Weight.add) hx hy
  | one h =>
    exact step (fun _ _ _ => 1)
      (fun _ _ _ _ _ => Sheets.good_one _ _) (fun _ _ _ _ _ => Diff.Weight.one h) tmp tmp
  | of_mul a _ hx =>
    exact step (fun p a x => (D.stalk p).of a * x)
      (fun _ _ _ ha hb => (D.map_of ha).mul hb)
      (fun _ _ _ _ => Diff.Weight.of_mul _) (G.pred_true _) hx
  | Dx_mul a _ hx =>
    exact step (fun p a x => (D.stalk p).Dx a * x)
      (fun _ _ _ ha hb => (D.map_Dx ha).mul hb)
      (fun _ _ _ _ => Diff.Weight.Dx_mul _) (G.pred_true _) hx
  | Dlog_mul a _ hx =>
    exact step (fun p a x => (D.stalk p).Dlog a * x)
      (fun _ _ _ ha hb => (D.map_Dlog ha).mul hb)
      (fun _ _ _ _ => Diff.Weight.Dlog_mul _) (G.pred_true _) hx

def weight : D.cdga.cx.WFil where
  toFun m := {
    stalk p := {
      obj i := ((D.stalk p).weightPiece i m).toAddSubgroup
      d_mem := by rintro i _ rfl x hx; exact Diff.Weight.d hx
    }
    isOpen i := (D.open_weight m).preimage (D.cdga.map_piece_val i)
  }
  monotone' _ _ h p i := (D.stalk p).weightPiece i |>.monotone h

lemma mem_weight (m p i) (x : (D.stalk p).cdga.Piece i) :
    x ∈ D.weight m p i ↔ (D.stalk p).Weight m x.val := Iff.rfl

lemma weight_top (p m i) (h : i ≤ m) : D.weight m p i = ⊤ :=
  congrArg Submodule.toAddSubgroup ((D.stalk p).weightPiece_top h)

lemma weight_bot (p m i) (h : m < 0) : D.weight m p i = ⊥ :=
  congrArg Submodule.toAddSubgroup ((D.stalk p).weightPiece_bot h i)

variable {D} {Y : Site} {B : RingSh Y} {Q : PrelogSh B} {E : DiffSh Q}
variable {f : Geom Y X} {a : RingSh.Map f A B} {φ : P.Map Q a}

lemma Allows.mapsTo_weight (h : D.Allows E φ) (m : ℤ) :
    h.map.cx.MapsTo (D.weight m) (E.weight m) :=
  fun p _i _x hx => Diff.Weight.map hx (h p)

lemma Over.weight_stable {R : Type*} [CommRing R] {σ : R →+* A.Sections}
    (h : D.Over σ) (m : ℤ) :
    letI := h.constMap.scalar
    (D.weight m).Stable R :=
  letI := h.constMap.scalar
  ⟨fun p => ⟨fun r _ hx => Diff.Weight.of_mul (σ r p ()) hx⟩⟩

end DiffSh

namespace DiffSpace

open CategoryTheory

variable {J : Type*} [Category* J]

def weightCoeffs (X : J ⥤ DiffSpace) : (deRham.coeffs X).WFil where
  toFun m := {
    obj i := (X.obj i).diff.weight m
    mapsTo g := (X.map g).allows.mapsTo_weight m
  }
  monotone' _ _ h i := (X.obj i).diff.weight.monotone h

def weight : ℤ →o deRham.Subtheory where
  toFun m := {
    sub := weightCoeffs (𝟭 DiffSpace) m
    stable s := s.over.weight_stable m
  }
  monotone' _ _ h := (weightCoeffs (𝟭 DiffSpace)).monotone h

end DiffSpace

end OAI.NumberTheory.Transcendence
