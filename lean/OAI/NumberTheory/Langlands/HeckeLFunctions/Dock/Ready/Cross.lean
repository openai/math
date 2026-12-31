module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Mirror
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio.Venue.Shield
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.HaveApart
import OAI.NumberTheory.Langlands.HeckeLFunctions.Dock.Ready.MirrorProof
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint.PaintCost
import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Tracks
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# Separation at each color
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Dock.Ready

open ArithmeticIntersections Arith FundamentalCurve Pairing Forms Tower Scope
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {k : Type} [Field k]

open Overlap

variable {n : ℕ} {D : Dock T k} {M : Mosaic T n} {C : Fan.Chart T n}
  (h : D.Ready) {i : Fin n} (m : Fan.Mirror T i)

abbrev rider : Rider ((M.beam i).W D.k₀) m.e.R where
  gen := (M.paint m.e).eval.toAF
  form := (M.paint m.e).form

lemma tensorial : (rider (D := D) (M := M) m).Tensorial := by
  intro X Y
  refine ⟨(M.paint m.e).mul X Y, ?_, fun f g => (M.paint m.e).eval.mul_nat f g⟩
  erw [Form.reframe_eq_iff]
  exact ⟨(M.paint m.e).integral_mul X Y, (M.paint m.e).integral_mul_symm X Y⟩

abbrev frame {R : Arith} (U : R.Bundle) : Arith.Frame U.gen :=
  ⟨_, U.iso, U.isBundle⟩

variable [GoodModelAPI] [B.Valid]
include h

lemma foreign {X Y} (f : M.S.A X X) (g : M.S.A Y Y)
    (hf : (D.venue M C).Light f) (hg : (D.venue M C).Light g) :
    (rider (D := D) (M := M) m).Foreign f g := by
  obtain ⟨_,hx,s⟩ := hf
  obtain ⟨_,hy,t⟩ := hg
  exact ⟨frame ((M.paint m.e).bundle X), frame ((M.paint m.e).bundle Y),
    rfl, rfl, h.loss_pair m hx s hy t⟩

variable [T.Valid] [InsertionAPI] [ActiveAPI]

lemma admits (i) {X} {f : IsoA (M.S.i X) (M.S.i X)}
    (hf : (D.venue M C).Light f.hom) (hf' : (D.venue M C).Light f.inv) :
    Admits (W := (M.beam i).W D.k₀) ((D.venue M C).Light (X := X) (Y := X)) f where
  hom := hf
  inv := hf'
  sq := by
    rintro f ⟨_,a,b⟩
    exact ⟨_, h.square a, b.seq b⟩
  rat := by
    rintro f ⟨_,a,b⟩
    exact h.finite a b i

public theorem shield [HaveApart] (v : (D.venue M C).Valid) : (D.venue M C).Shield := by
  rintro i w u x y hd ⟨f,hf,hf',ef⟩ ⟨g,hg,hg',eg⟩
  obtain ⟨m⟩ := Fan.Mirror.exists_mirror (T := T) i
  let := (v.family.fit i).laws
  exact HaveApart.apart (v.family.fit i).good (rider m)
    (fun p => (M.engine D.k₀ m.e).pole p) (tensorial m)
    w u hd (h.admits i hf hf') (h.admits i hg hg') (h.foreign m) ef eg

end OAI.NumberTheory.Langlands.HeckeLFunctions.Dock.Ready
