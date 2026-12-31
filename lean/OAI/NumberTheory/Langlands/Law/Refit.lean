module

public import OAI.NumberTheory.Langlands.Carry

/-!
# Padding and changing coefficients in PP conditions
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
variable {C A : Ac.{0}} [Abel A]

/-- A sufficient condition to present the same PP as a given one. -/
theorem Binder.pad {x : C} (V W : Binder x)
    (i : Mor V.dst W.dst) (r : Mor W.aux V.aux)
    {s j} (hi : i ≫ₐ j = aid _) (hr : s ≫ₐ r = aid _)
    (hl : W.leg = V.leg ≫ₐ i) (hv : W.var = r ≫ₐ V.var ≫ₐ i)
    (F : AF C A) :
    W.cut F = V.cut F := by
  rw [cut,cut,hl,hv]
  ext u
  constructor
  · rintro ⟨z,e⟩
    refine ⟨F.map r z,?_⟩
    have m := congrArg (fun y => F.map j y) e
    rw [← Mor.seq_apply,← Mor.seq_apply,← F.map_seq,← F.map_seq,
      Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc,hi,Mor.seq_aid,Mor.seq_aid,
      F.map_seq,Mor.seq_apply] at m
    exact m
  · rintro ⟨z,e⟩
    refine ⟨F.map s z,?_⟩
    rw [← Mor.seq_apply,← F.map_seq,← Mor.seq_assoc,hr,Mor.aid_seq,
      F.map_seq,F.map_seq,Mor.seq_apply,Mor.seq_apply,e]

namespace Pivot
variable [Tensor A] {F G : AF C A} (v : Pivot F G)
variable {a b : A} (V : Binder (packet v.x a))

theorem backD (f : Mor b a) :
    v.portD (V.pullWire f) = (v.l ◁ₐ f).pull (v.portD V) := by
  rw [portD,portD,V.pullWire_on,← Mor.seq_pull,← Mor.seq_pull,
    wl_seq_wr,wr_seq_wl]

theorem backE (f : Mor b a) :
    (v.r ◁ₐ f).push (v.portE (V.pullWire f)) ≤ v.portE V := by
  rw [portE,portE,V.pullWire_on,← Mor.seq_push,wr_seq_wl,← wl_seq_wr,Mor.seq_push,
    Mor.push_pull]
  exact Mor.push_mono _ inf_le_left


variable [Measured A]

/-- We only need ≤ (really equality). -/
theorem back_cost (e : IsoA b a) :
    v.expense (V.pullWire e.hom) ≤ v.expense V := by
  have w (x : A) : (x ◁ₐ e.hom).IsIso := (tLeft x).map_isIso e.hom_isIso
  rw [expense_eq,expense_eq,backD]
  apply add_le_add
  · apply le_of_eq
    have h := (len A).sb_add_quot ((v.l ◁ₐ e.hom).pull (v.portD V))
    rw [← (len A).sb_push_monic (w v.l).monic,(w v.l).epic.push_pull,
      (len A).isIso (w v.l)] at h
    exact add_left_cancel (h.trans ((len A).sb_add_quot _).symm)
  · rw [← (len A).sb_push_monic (w v.r).monic]
    exact (len A).sb_mono (v.backE V e.hom)

theorem expense_congr (W : Binder (packet v.x a))
    (h : ∀ M : AF C A, V.on M = W.on M) :
    v.expense V = v.expense W := by
  rw [expense,expense,h,h]

end Pivot
end OAI.NumberTheory.Langlands.Law
