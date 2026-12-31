module

public import OAI.NumberTheory.Langlands.WireModel
public import OAI.NumberTheory.Langlands.WireSys.OpBasic
public import OAI.NumberTheory.Langlands.MeasuredOp
public import OAI.NumberTheory.Langlands.TransformationBasic

/-! Opposite model, square and cut comparison. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

universe u

variable {C D : Ac.{u}}

variable [Tensor C] [Tensor D]

def TI.retro {F G : TFun C D} (a : TI F G) : TI F.op G.op where
  toAI := a.symm.toAI.op
  mul X Y := by
    have h : (F.mul X.unop Y.unop).trans (a.app _) =
        ((a.app _).tensor (a.app _)).trans (G.mul _ _) := IsoA.ext (a.mul _ _)
    exact congrArg IsoA.inv h
  unit := by
    have h : F.unit.trans (a.app _) = G.unit := IsoA.ext a.unit
    exact congrArg IsoA.inv h

open WireSys

section
variable (C) [Abel C] [Abel C.op] [Measured C] [TensorMeasured C]

/-- Dual cuts as subobjects in the opposite category. -/
def WireSys.retroSb : (ofCategory C).op.Emb (ofCategory C.op) where
  app {X} p := (p : Sb X.unop).op
  app_top {X} := Sb.op_bot X.unop
  app_bot {X} := Sb.op_top X.unop
  app_sup _ _ := Sb.op_inf _ _
  app_inf _ _ := Sb.op_sup _ _
  app_map f _ := Sb.op_pull f.unop _
  app_pre f _ := Sb.op_push f.unop _
  app_cyl Y _ _ := (tRight_exact Y.unop).op_sub _
  rk_app {X} p := by
    change (len _).sb (p : Sb X.unop).op =
      (ofCategory C).mass X.unop - (len C).sb p
    erw [len_sb_op, mass_ofCategory]

theorem WireSys.retroSb_surj : (retroSb C).Surjective := by
  intro X p
  exact ⟨(p : Sb X).unop, Sb.op_unop _⟩

end

variable [Abel D] [Abel D.op] [Measured D] [TensorMeasured D]

def TFun.retroCut (F : TFun C D) : F.wireSys.op.Emb F.op.wireSys :=
  ((retroSb D).pull F.op).comp ((ofCategory D).pullOp F)

theorem TFun.retroCut_surj (F : TFun C D) : F.retroCut.Surjective :=
  fun {X} _ => retroSb_surj D (X := F.op X) _

omit [Tensor C] [Tensor D] [Measured D] [TensorMeasured D] in
theorem AF.SubquotDense.retrolaw {F : AF C D} (h : F.SubquotDense) : F.op.SubquotDense := by
  intro Y
  obtain ⟨X,W,i,p,hi,hp⟩ := h Y.unop
  have hm := (Mor.monic_op p).mpr hp
  let s := i.op.pull p.op.range
  have hr : (s.incl ≫ₐ i.op).range = p.op.range := by
    rw [Mor.range_seq, Sb.range_incl]
    exact ((Mor.epic_op i).mpr hi).push_pull _
  obtain ⟨q,hq⟩ := hm.exists_lift _ hr.le
  suffices hq' : q.Epic from ⟨X.op, _, s.incl, q, s.incl_monic, hq'⟩
  refine Mor.epic_iff_range.mpr (hm.push_injective ?_)
  rwa [← Mor.range_seq, hq, Mor.push_top]

@[instance_reducible] def WireSys.Model.retro {S : WireSys C}
    (m : S.op.Model) [Abel m.cat.op] : S.Model where
  cat := m.cat.op
  wire := m.wire.op
  dense := m.dense.retrolaw
  cut := m.wire.retroCut.comp (m.cut.op.comp S.opOp)
  surjective := by
    intro X p
    obtain ⟨q,rfl⟩ := m.wire.retroCut_surj p
    obtain ⟨r,rfl⟩ := Emb.surjective_op m.surjective q
    exact ⟨r,rfl⟩

variable {M : Ac.{u}} [Tensor M] [Abel M] [Abel M.op] [Measured M] [TensorMeasured M]
  {f : TFun C M} {g : TFun C D}

@[instance_reducible] def WireSquare.retro (s : WireSquare f g) :
    WireSquare f.op g.op where
  emb := s.emb.op
  scales := AF.scales_op_iff.mpr s.scales
  iso := s.iso.retro

theorem WireSquare.retro_cut (s : WireSquare f g) {X} (p : Sb (f X)) :
    s.retro.cut (X := X.op) p.op = (s.cut p : Sb (g X)).op := by
  erw [cut_apply, cut_apply]
  let e := s.iso.app X
  change (e.inv.op.push (s.emb.toAF.op.sub p.op)) = (e.hom.push (s.emb.sub p)).op
  rw [e.push_eq_pull, Sb.op_pull, s.scales.exact.op_sub]
  rfl

end OAI.NumberTheory.Langlands
