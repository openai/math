module

public import OAI.NumberTheory.Langlands.WD.Endpoints

/-!
# Endpoint exactness
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable {A B C : WD k W} {i : A.Hom B} {p : B.Hom C}

open Function

namespace ShortExact

open Langlands

variable (h : ShortExact i p)
include h

theorem injective_mapKer : Injective i.mapKer := i.injective_mapKer_iff.mpr h.injective

theorem surjective_mapCoinv : Surjective p.mapCoinv :=
  p.surjective_mapCoinv_iff.mpr h.surjective

theorem exact_mapKer : Exact i.mapKer p.mapKer := by
  intro y
  constructor
  · intro he
    obtain ⟨x, hx⟩ := (h.exact y.val).mp (congrArg Subtype.val he)
    refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
    change A.N x = 0
    apply h.injective
    rw [i.map_N, hx, map_zero]
    exact y.property
  · rintro ⟨x, rfl⟩
    exact Subtype.ext (h.zero x.val)

theorem exact_mapCoinv : Exact i.mapCoinv p.mapCoinv := by
  intro y
  constructor
  · obtain ⟨y, rfl⟩ := B.coinvProjection_surjective y
    intro he
    rw [Hom.mapCoinv_apply, coinvProjection_eq_zero] at he
    obtain ⟨z, hz⟩ := he
    obtain ⟨y', rfl⟩ := h.surjective z
    have : p (y - B.N y') = 0 := by rw [map_sub, p.map_N, hz, sub_self]
    obtain ⟨x, hx⟩ := (h.exact _).mp this
    refine ⟨A.coinvProjection x, ?_⟩
    rw [Hom.mapCoinv_apply, hx, map_sub, coinvProjection_N, sub_zero]
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := A.coinvProjection_surjective x
    rw [Hom.mapCoinv_apply, Hom.mapCoinv_apply, h.zero, map_zero]

theorem shortExact_mapKer_range :
    FRep.ShortExact i.mapKer p.mapKer.rangeRestrict :=
  ⟨h.injective_mapKer, p.mapKer.rangeRestrict_surjective, fun y =>
    Subtype.ext_iff.trans (h.exact_mapKer y)⟩

theorem shortExact_mapCoinv_ker :
    FRep.ShortExact (B.coinv.subtype i.mapCoinv.range) p.mapCoinv :=
  ⟨B.coinv.subtype_injective _, h.surjective_mapCoinv,
    FRep.exact_iff.mpr (by
      rw [FRep.range_subtype]
      exact FRep.exact_iff.mp h.exact_mapCoinv)⟩

theorem shortExact_mapKer_iff :
    FRep.ShortExact i.mapKer p.mapKer ↔ B.ker.dim = A.ker.dim + C.ker.dim := by
  refine ⟨fun h => h.ses.dim, fun he => ⟨h.injective_mapKer, ?_, h.exact_mapKer⟩⟩
  rw [← p.mapKer.range_eq_top, ← FRep.dim_sub_eq]
  have := h.shortExact_mapKer_range.ses.dim
  omega

theorem shortExact_mapCoinv_iff :
    FRep.ShortExact i.mapCoinv p.mapCoinv ↔ B.coinv.dim = A.coinv.dim + C.coinv.dim := by
  refine ⟨fun h => h.ses.dim, fun he => ⟨?_, h.surjective_mapCoinv, h.exact_mapCoinv⟩⟩
  rw [← i.mapCoinv.ker_eq_bot, ← FRep.dim_sub_eq_zero]
  have := h.shortExact_mapCoinv_ker.ses.dim
  have := i.mapCoinv.ses_ker_range.dim
  omega

end ShortExact

theorem SES.dim_ker_le (h : A.SES B C) : B.ker.dim ≤ A.ker.dim + C.ker.dim := by
  obtain ⟨i, p, h⟩ := h
  have := h.shortExact_mapKer_range.ses.dim
  have := (C.ker.ses_sub_quot p.mapKer.range).dim
  omega

theorem SES.dim_coinv_le (h : A.SES B C) : B.coinv.dim ≤ A.coinv.dim + C.coinv.dim := by
  simpa only [dim_ker] using h.dim_ker_le

theorem SES.ker_iff (h : A.SES B C) :
    A.ker.SES B.ker C.ker ↔ B.ker.dim = A.ker.dim + C.ker.dim := by
  obtain ⟨_, _, h⟩ := h
  exact ⟨FRep.SES.dim, fun he => (h.shortExact_mapKer_iff.mpr he).ses⟩

theorem SES.coinv_iff (h : A.SES B C) :
    A.coinv.SES B.coinv C.coinv ↔ B.coinv.dim = A.coinv.dim + C.coinv.dim := by
  obtain ⟨_, _, h⟩ := h
  exact ⟨FRep.SES.dim, fun he => (h.shortExact_mapCoinv_iff.mpr he).ses⟩

end OAI.NumberTheory.Langlands.WD
