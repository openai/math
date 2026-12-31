module

public import OAI.NumberTheory.Langlands.WireRealization
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
public import OAI.NumberTheory.Langlands.TFunAcross
public import OAI.NumberTheory.Langlands.FunctorStrict

/-!
# Bundled wire realizations

* `WireSquare`: arrow of wire realizations (for a common wire type).
* `WireSys.Model`: bundled realization of a wire system.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u

variable {N M A B : Ac.{u}} [Tensor N]
  [Abel M] [Tensor M] [Measured M] [TensorMeasured M]
  [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
  [Abel B] [Tensor B] [Measured B] [TensorMeasured B]

/-- Square on realizing categories over wires `N`. -/
structure WireSquare (m : TFun N M) (a : TFun N A) where
  emb : TFun M A
  iso : TI (m.seq emb) a
  scales : emb.Scales 1

namespace WireSquare

variable {m : TFun N M} {a : TFun N A} {b : TFun N B}

/-- Induced cut embedding. -/
def cut (s : WireSquare m a) : m.wireSys.Emb a.wireSys :=
  s.iso.wireEmb s.scales.exact s.scales.len_eq

theorem cut_apply (s : WireSquare m a) {X} (p : Sb (m X)) :
    s.cut p = (s.iso.app X).hom.push (s.emb.sub p) := rfl

theorem exists_cut [HasWireExtensions.{u}] (d : m.SubquotDense)
    (e : m.wireSys.Emb a.wireSys) :
    ∃ s : WireSquare m a, s.cut = e := by
  obtain ⟨j,i,h,h'⟩ := d.exists_wire_extension e
  exact ⟨⟨j,i,h⟩, WireSys.Emb.ext h'⟩

/-- Trivial square for a postcomposition. -/
@[instance_reducible]
def post (m : TFun N M) (i : TFun M A) (h : i.Scales 1) :
    WireSquare m (m.seq i) := ⟨i,.refl _,h⟩

theorem post_cut_apply (i : TFun M A) (h : i.Scales 1) {X} (p : Sb (m X)) :
    (post m i h).cut p = i.sub p :=
  Mor.aid_push _

@[instance_reducible]
def byIso {n : TFun N M} (i : TI m n) : WireSquare m n where
  emb := .id M
  iso := i.copyEnds (TFun.seq_id m).symm rfl
  scales := AF.scales_id _

@[instance_reducible]
def refl (m : TFun N M) : WireSquare m m := byIso (.refl _)

@[instance_reducible]
def seq (s : WireSquare m a) (t : WireSquare a b) : WireSquare m b where
  emb := s.emb.seq t.emb
  iso := ((s.iso.post t.emb).trans t.iso).copyEnds (TFun.seq_assoc ..) rfl
  scales := s.scales.seq_one t.scales

omit [TensorMeasured M] [TensorMeasured A] [TensorMeasured B] in
@[simp] theorem seq_emb (s : WireSquare m a) (t : WireSquare a b) :
    (s.seq t).emb = s.emb.seq t.emb := rfl

omit [TensorMeasured M] [TensorMeasured A] [TensorMeasured B] in
theorem seq_iso_app (s : WireSquare m a) (t : WireSquare a b) (X) :
    (s.seq t).iso.app X = (t.emb.iso (s.iso.app X)).trans (t.iso.app X) := rfl

theorem byIso_cut_apply {n : TFun N M} (i : TI m n) {X} (p : Sb (m X)) :
    (byIso i).cut p = (i.app X).hom.push p := by
  change (i.app X).hom.push ((AF.id M).sub p) = _
  rw [AF.id_sub]

@[simp] theorem refl_cut (m : TFun N M) : (refl m).cut = .id _ := by
  apply WireSys.Emb.ext
  intro X p
  rw [refl,byIso_cut_apply]
  exact Mor.aid_push _

@[simp] theorem seq_cut (s : WireSquare m a) (t : WireSquare a b) :
    (s.seq t).cut = t.cut.comp s.cut := by
  apply WireSys.Emb.ext
  intro X p
  change (t.emb.map (s.iso.app X).hom ≫ₐ _).push
    ((s.emb.toAF.seq t.emb.toAF).sub p) = _
  rw [s.scales.exact.seq_sub, Mor.seq_push, ← t.scales.exact.sub_push]
  rfl

end WireSquare

namespace WireSys

/-- A realization of the wire system `S`. -/
structure Model (S : WireSys N) where
  cat : Ac.{u}
  [abel : Abel cat]
  [tensor : Tensor cat]
  [measured : Measured cat]
  [tensorMeasured : TensorMeasured cat]
  wire : TFun N cat
  dense : wire.SubquotDense
  cut : S.Emb wire.wireSys
  surjective : cut.Surjective

namespace Model

attribute [instance] abel tensor measured tensorMeasured

variable {S T : WireSys N} (m : S.Model) {X : N}

instance [HasWireRealizations.{u}] [S.Independent] : Nonempty S.Model := by
  obtain ⟨cat, _, _, _, _, w,cut,d,e⟩ := S.exists_wire_realization
  exact ⟨⟨cat,w,d,cut,e⟩⟩

/-- Model obtained from a dense tensor functor. -/
@[instance_reducible]
def self (a : TFun N A) (d : a.SubquotDense) : a.wireSys.Model where
  cat := A
  wire := a
  dense := d
  cut := .id _
  surjective := fun _ p => ⟨p, rfl⟩

/-- Decode the cut in the abstract wire system. -/
def read : m.wire.wireSys.Emb S := m.cut.inv m.surjective

@[simp] theorem cut_read (p : m.wire.wireSys.pred X) : m.cut (m.read p) = p :=
  m.cut.app_inv _ _

@[simp] theorem read_cut (p : S.pred X) : m.read (m.cut p) = p :=
  m.cut.inv_app _ _

@[simp] theorem cut_comp_read : m.cut.comp m.read = .id _ := m.cut.comp_inv _
@[simp] theorem read_comp_cut : m.read.comp m.cut = .id _ := m.cut.inv_comp _

theorem len_eq (X) : len m.cat (m.wire X) = S.mass X := by
  rw [m.cut.mass_eq X]
  exact ((len _).sb_top _).symm

variable [HasWireExtensions.{u}]

theorem lift {a : TFun N A} (e : S.Emb a.wireSys) :
    ∃ s : WireSquare m.wire a, s.cut.comp m.cut = e := by
  obtain ⟨s,h⟩ := WireSquare.exists_cut m.dense (e.comp m.read)
  exact ⟨s, by rw [h, Emb.comp_assoc, m.read_comp_cut, Emb.comp_id]⟩

theorem liftModel (k : T.Model) (e : S.Emb T) :
    ∃ s : WireSquare m.wire k.wire, s.cut.comp m.cut = k.cut.comp e :=
  m.lift _

end Model

end WireSys

end OAI.NumberTheory.Langlands
