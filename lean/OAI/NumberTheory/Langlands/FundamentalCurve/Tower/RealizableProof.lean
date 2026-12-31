module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Realizable
public import OAI.NumberTheory.Langlands.FundamentalCurve.Insertion
public import OAI.NumberTheory.Langlands.Base.TransportAPI
public import OAI.NumberTheory.Langlands.Base.Returning
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI

/-!
# Realizable from insertion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

open Filter Cardinal

variable [B.Valid] (T : Tower B) [T.Valid]
  [InsertionAPI] [Base.HaveHome] [DiagonalAPI] [PlaceBridgeAPI]

omit [B.R.NeutralTensor] [B.Valid] [T.Valid] [InsertionAPI] [Base.HaveHome]
  [DiagonalAPI] [PlaceBridgeAPI] in
private theorem early (mark : Option J) :
    ∃ z, T.Early z UFrame.omega.f mark :=
  T.exists_early mark (tendsto_natCast_atTop_atTop.mono_left UFrame.omega_le_atTop)

theorem realizable : T.Realizable where
  active y := by
    obtain ⟨_,hz⟩ := early T (some y)
    obtain ⟨e,_,_,v,-⟩ := hz.active
    exact ⟨e,v⟩
  clear J _ := by
    obtain ⟨_,hz⟩ := early T (none : Option J)
    obtain ⟨r,hd⟩ := B.exists_dense_home UFrame.omega (mk_le_aleph0.trans aleph0_lt_continuum.le)
    obtain ⟨_,⟨d⟩⟩ := DiagonalAPI.diag r.p
    obtain ⟨_,_,_,h⟩ := InsertionAPI.insert hz d (r.preserves d)
    exact ⟨_,h rfl⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
