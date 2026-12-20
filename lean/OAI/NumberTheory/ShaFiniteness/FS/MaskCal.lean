module

public import OAI.NumberTheory.ShaFiniteness.FS.Laminate
public import OAI.NumberTheory.ShaFiniteness.FS.Exact
public import OAI.NumberTheory.ShaFiniteness.FS.ResFee

/-!
# Calibration of slot masks
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s t : Stamp}

theorem Plate.Good.iSup {P : Plate D W s} {ι : Type*} [Finite ι] {X : ι → P.obj.Cut}
    (h : ∀ i, P.Good (X i)) : P.Good (⨆ i, X i) := by
  let := Fintype.ofFinite ι
  rw [← Finset.sup_univ_eq_iSup]
  exact Finset.sup_induction P.good_bot (fun _ h _ => h.sup) (fun i _ => h i)

end OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC Filter
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace FS


variable {S : FS D} {s t : S.menu}

namespace Mask

theorem Tissue.good (A : Tissue S) (s) : (S.slot s).Good (A.realize s) :=
  Plate.Good.iSup (fun σ => ((A.fine σ).good_view s).branch (S.full s) σ)

theorem Tissue.cal (A : Tissue S) (s) : (S.slot s).Cal (A.realize s) := by
  apply (S.full s).cal_split (A.split s)
  intro σ
  rw [A.branch]
  exact S.tie.cal_branch s σ (A.fine σ).good

variable {l : List S.menu} {X : (S.slot s).obj.Cut}

theorem Layers.good (h : Layers s l X) (k : Sheet s l) : (S.slot s).Good X := by
  induction l generalizing s with
  | nil =>
    rw [Layers] at h
    obtain ⟨A,rfl⟩ := h
    exact A.good s
  | cons t l ih =>
    rw [Layers] at h
    obtain ⟨A,B,h,_,rfl⟩ := h
    exact ((S.res_rational k.thin 0 0).grade (A.good s) (ih h k.tail)).1


theorem Layers.cal (h : Layers s l X) (k : Sheet s l) : (S.slot s).Cal X := by
  induction l generalizing s with
  | nil =>
    rw [Layers] at h
    obtain ⟨A,rfl⟩ := h
    exact A.cal s
  | cons t l ih =>
    rw [Layers] at h
    obtain ⟨A,B,h,hb,rfl⟩ := h
    have cb := ih h k.tail
    have ca := A.cal s
    have j := S.inter_res k.thin
    refine ⟨ca.stable.inf (j.comap cb.stable), ?_⟩
    intro u
    have e := j.rate_grade (S.res_rational k.thin 0 0) (S.spec_res k.thin 0 0 u)
      ca.stable cb.stable (A.good s) (h.good k.tail)
    have d := (S.res s t).len_grade (A.realize s) B
    rw [A.res k.thin,sup_eq_left.mpr hb] at d e
    rw [ca.eq, cb.eq, (A.cal t).eq, k.thin.rate, ← mul_add, ← d, mul_add] at e
    exact add_right_cancel e.symm

theorem cal (h : S.Mask s X) : (S.slot s).Cal X :=
  let ⟨_,k,j⟩ := h.layers
  j.cal k

end Mask
end FS
end OAI.NumberTheory.ShaFiniteness
