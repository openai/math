module

public import OAI.NumberTheory.Langlands.RelA.RelWhisker
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithForm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionFormBounds

/-!
# Tagged bundles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Arith


open scoped Ac

variable {R S : Arith}

/-- A horizontal or ambient bundle with a label (a relation identifying the
generic of the bundle on a chosen object, typically up to small defect). -/
structure Cable (X : R.G) where
  B : R.Bundle
  tag : RelA X B.gen

namespace Cable

open RelA

variable {X Y Z W : R.G}

@[instance_reducible]
def on (A : R.Bundle) : Cable A.gen := ⟨A, .refl _⟩

@[instance_reducible]
def via (a : Cable X) (e : IsoA X Y) : Cable Y :=
  ⟨a.B, e.inv.asRel ≫ᵣ a.tag⟩

@[instance_reducible]
def plus (a : Cable X) (b : Cable Y) : Cable (bip X Y) :=
  ⟨a.B.bip b.B, a.tag.prod b.tag⟩

@[instance_reducible]
def tensor (a : Cable X) (b : Cable Y) : Cable (X ⊗ₒ Y) :=
  ⟨a.B.tensor b.B, a.tag.twist b.tag⟩

@[instance_reducible]
def map (a : Cable X) (m : AddMap R S) : Cable (m.g X) :=
  ⟨m.bundle a.B, m.g.relMap a.tag⟩

/-- Integral agreement at specified horizontal isos. -/
structure Fits (a : Cable X) (b : Cable Y) (e : IsoA X Y) (i : IsoA a.B.gen b.B.gen) : Prop where
  form : a.B.form.reframe i = b.B.form
  tag : a.tag.Square b.tag e i

namespace Fits

variable {a : Cable X} {b : Cable Y} {e : IsoA X Y} {i : IsoA a.B.gen b.B.gen}

theorem refl (a : Cable X) : a.Fits a (.refl _) (.refl _) :=
  ⟨Form.reframe_refl _, .refl _⟩

theorem symm (h : a.Fits b e i) : b.Fits a e.symm i.symm :=
  ⟨by rw [← h.form, ← Form.reframe_trans, IsoA.self_trans_symm, Form.reframe_refl], h.tag.symm⟩

theorem trans (h : a.Fits b e i) {c : Cable Z} {f j} (k : b.Fits c f j) :
    a.Fits c (e.trans f) (i.trans j) :=
  ⟨by rw [Form.reframe_trans, h.form, k.form], h.tag.trans k.tag⟩

/-- Meet a single target computationally; useful to simplify isos *after*
constructing a diagram. Equality of homs suffices. -/
theorem atIso (h : a.Fits b e i) {e' : IsoA X Y} {i' : IsoA a.B.gen b.B.gen}
    (he : e.hom = e'.hom) (hi : i.hom = i'.hom) : a.Fits b e' i' := by
  rwa [← IsoA.ext he, ← IsoA.ext hi]

theorem plus (h : a.Fits b e i) {c : Cable Z} {d : Cable W} {f j} (k : c.Fits d f j) :
    (a.plus c).Fits (b.plus d) (bip.iso e f) (bip.iso i j) := by
  refine ⟨?_, h.tag.prod k.tag⟩
  simp only [Cable.plus, ← Bundle.bip_form]
  rw [← Form.bip_reframe, h.form, k.form]

theorem tensor (h : a.Fits b e i) {c : Cable Z} {d : Cable W} {f j} (k : c.Fits d f j) :
    (a.tensor c).Fits (b.tensor d) (e.tensor f) (i.tensor j) := by
  refine ⟨?_, h.tag.twist k.tag⟩
  simp only [Cable.tensor, ← Bundle.tensor_form]
  rw [← Form.tensor_reframe, h.form, k.form]

theorem map (h : a.Fits b e i) (m : AddMap R S) :
    (a.map m).Fits (b.map m) (m.g.iso e) (m.g.iso i) := by
  refine ⟨?_, h.tag.map m.exactG⟩
  change (m.bundle a.B).form.reframe _ = (m.bundle b.B).form
  rw [← m.form_bundle, ← m.form_reframe, h.form, m.form_bundle]

end Fits

theorem fits_via (a : Cable X) (e : IsoA X Y) :
    a.Fits (a.via e) e (.refl _) := by
  refine ⟨Form.reframe_refl _, ?_⟩
  change _ ≫ᵣ _ = _ ≫ᵣ e.inv.asRel ≫ᵣ a.tag
  rw [← RelA.seq_assoc, ← seq_asRel, e.hom_inv]
  simp

theorem fits_map_plus (a : Cable X) (b : Cable Y) (m : AddMap R S) :
    ((a.plus b).map m).Fits ((a.map m).plus (b.map m)) (m.g.bipIso ..) (m.g.bipIso ..) := by
  refine ⟨?_, m.exactG.relMap_prod_natural _ _⟩
  simp only [plus, map, ← Bundle.bip_form]
  rw [← m.form_bundle, ← Bundle.bip_form, m.form_bip, m.form_bundle, m.form_bundle]

theorem fits_map_tensor (a : Cable X) (b : Cable Y) (m : TMap R S) :
    ((a.map m.toAddMap).tensor (b.map m.toAddMap)).Fits
      ((a.tensor b).map m.toAddMap) (m.tg.mul ..) (m.tg.mul ..) := by
  refine ⟨?_, .relMap_twist m.gT.toSTFun m.exactG _ _⟩
  simp only [tensor, map, ← AddMap.form_bundle, ← Bundle.tensor_form]
  exact (m.form_tensor ..).symm

/-- Comparison fixing the wire. -/
abbrev Link (a b : Cable X) (i : IsoA a.B.gen b.B.gen) :=
  a.Fits b (.refl _) i

variable {a b : Cable X} {i : IsoA a.B.gen b.B.gen}

theorem Link.refl (a : Cable X) : a.Link a (.refl _) := Fits.refl _

theorem Link.symm (h : a.Link b i) : b.Link a i.symm :=
  (Fits.symm h).atIso rfl rfl

theorem Link.trans {c : Cable X} {j} (h : a.Link b i) (k : b.Link c j) :
    a.Link c (i.trans j) :=
  (Fits.trans h k).atIso (Mor.aid_seq _) rfl

theorem Link.via (h : a.Link b i) (e : IsoA X Y) :
    (a.via e).Link (b.via e) i :=
  ((a.fits_via e).symm.trans (Fits.trans h (b.fits_via e))).atIso (by simp) (by simp; exact Mor.aid_seq _)

theorem Link.plus {c d : Cable Y} {j} (h : a.Link b i) (k : c.Link d j) :
    (a.plus c).Link (b.plus d) (bip.iso i j) :=
  (Fits.plus h k).atIso (by simp [bip.iso]) rfl

theorem Link.tensor {c d : Cable Y} {j} (h : a.Link b i) (k : c.Link d j) :
    (a.tensor c).Link (b.tensor d) (i.tensor j) :=
  (Fits.tensor h k).atIso (tMap_aid ..) rfl

theorem Link.map (h : a.Link b i) (m : AddMap R S) :
    (a.map m).Link (b.map m) (m.g.iso i) :=
  (Fits.map h m).atIso (m.g.map_aid _) rfl

def Agrees (a b : Cable X) : Prop := ∃ i, a.Link b i

theorem Link.agrees (h : a.Link b i) : a.Agrees b := ⟨_,h⟩

theorem Agrees.refl (a : Cable X) : a.Agrees a := (Link.refl a).agrees

theorem Agrees.symm (h : a.Agrees b) : b.Agrees a := h.elim fun _ t => t.symm.agrees

theorem Agrees.trans {c : Cable X} (h : a.Agrees b) (k : b.Agrees c) :
    a.Agrees c := h.elim fun _ t => k.elim fun _ s => (t.trans s).agrees

/-- Shift, charging degree units. -/
@[instance_reducible]
def charge (a : Cable X) (v : Place R) (c : ℝ) : Cable X :=
  ⟨a.B.shift v (c/v.weight), a.tag⟩

variable (v : Place R)

theorem Link.charge (h : a.Link b i) (c : ℝ) : (a.charge v c).Link (b.charge v c) i := by
  refine ⟨?_, h.tag⟩
  simp only [Cable.charge, ← Bundle.shift_form, Form.shift_reframe, h.form]

theorem charge_zero (a : Cable X) : (a.charge v 0).Link a (.refl _) := by
  refine ⟨?_, (Link.refl a).tag⟩
  rw [Form.reframe_refl]
  simp only [charge, ← Bundle.shift_form, zero_div, Form.shift_zero]

theorem charge_plus (a : Cable X) (b : Cable Y) (c : ℝ) :
    ((a.plus b).charge v c).Link ((a.charge v c).plus (b.charge v c)) (.refl _) := by
  refine ⟨?_, (Link.refl (a.plus b)).tag⟩
  rw [Form.reframe_refl]
  simp only [charge, plus, ← Bundle.shift_form, ← Bundle.bip_form, Form.shift_bip]

theorem charge_tensor (a : Cable X) (b : Cable Y) (c d : ℝ) :
    ((a.tensor b).charge v (c + d)).Link ((a.charge v c).tensor (b.charge v d)) (.refl _) := by
  refine ⟨?_, (Link.refl (a.tensor b)).tag⟩
  rw [Form.reframe_refl]
  simp only [charge, tensor, ← Bundle.shift_form, ← Bundle.tensor_form, Form.shift_tensor_shift, add_div]

end Cable

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
