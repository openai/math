module

public import OAI.NumberTheory.ShaFiniteness.FS.Full

/-!
# Reductions of split cuts

On windows respecting the branch decomposition, lattice indices
of reductions also split. Hence the local responses add across branches
regardless of finiteness of degree.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s t : Stamp}

namespace Board

variable (P : Board D W s) (u : FinPlace D.K)

/-- Branch projection on full local tower. -/
abbrev bp (σ : D.Br) := P.hot u (D.proj {σ})

theorem bp_sq (σ) : P.bp u σ * P.bp u σ = P.bp u σ := by
  rw [bp, ← P.hot_mul (D.rat_proj _) (D.rat_proj _), D.proj_sq]

theorem bp_ortho {σ τ} (h : σ ≠ τ) : P.bp u σ * P.bp u τ = 0 := by
  rw [bp,bp, ← P.hot_mul (D.rat_proj _) (D.rat_proj _), D.proj_mul_singleton]
  simp [Ne.symm h]

theorem sum_bp : ∑ σ, P.bp u σ = 1 := by
  unfold bp
  rw [← P.hot_sum u _ (fun _ _ => D.rat_proj _), D.sum_proj, P.hot_one]

theorem sum_bp_apply (x) : ∑ σ, P.bp u σ x = x := by
  rw [← Hom.sum_apply, sum_bp, Hom.one_apply]

theorem bp_carries (σ X) :
    (P.bp u σ).Carries (P.red u X) (P.red u (P.branch σ X)) :=
  P.carries u (D.rat_proj _) le_rfl

theorem bp_red_self (σ X) {x} (hx : x ∈ P.red u (P.branch σ X)) :
    P.bp u σ x = x := by
  nth_rw 2 [← P.sum_bp_apply u x]
  symm; refine Finset.sum_eq_single σ ?_ (by simp)

  intro τ _ h
  have k := P.bp_carries u τ _ hx
  rw [P.branch_branch_ne h,P.red_bot] at k
  exact k

theorem red_split {X} (h : P.Split X) (x) :
    x ∈ P.red u X ↔ ∀ σ, P.bp u σ x ∈ P.red u (P.branch σ X) := by
  refine ⟨fun hx σ => P.bp_carries u σ X hx, fun hx => ?_⟩
  rw [← P.sum_bp_apply u x]
  exact (P.red u X).sg.sum_mem (fun σ _ => P.red_mono u (h σ) (hx σ))

def SplitLat (L : (P.loc u).Lat) : Prop :=
  ∀ σ, (P.bp u σ).Sends L L

omit [W.Sound] in
theorem SplitLat.down {P : Board D W s} {u L}
    (h : P.SplitLat u L) (d) : P.SplitLat u (L.down d) :=
  fun σ => (h σ).down d

theorem SplitLat.shift {P : Board D W s} {u L}
    (h : P.SplitLat u L) (d) : P.SplitLat u (P.shift u d L) := by
  intro σ x hx
  rw [P.mem_shift, ← Hom.mul_apply, bp, ← (P.hot_commute_power u (D.rat_proj _) _).eq,
      Hom.mul_apply]
  exact h σ hx

variable {L K : (P.loc u).Lat}
  (hL : P.SplitLat u L) (hK : P.SplitLat u K)

def bpWin (σ : D.Br) : L.window K ⟶ₒ L.window K :=
  (P.bp u σ).win (hL σ) (hK σ)

theorem bpWin_ortho : Ortho (P.bpWin u hL hK) where
  sq σ := by
    ext y
    obtain ⟨x,rfl⟩ := L.cls_surj K y


    rw [Stage.Obj.Hom.mul_apply, bpWin, Hom.win_cls, Hom.win_cls]
    exact congrArg _ (Subtype.ext (DFunLike.congr_fun (P.bp_sq u σ) x.val))
  mul {σ τ} h := by
    ext y
    obtain ⟨x,rfl⟩ := L.cls_surj K y
    rw [Stage.Obj.Hom.mul_apply, bpWin,bpWin, Hom.win_cls, Hom.win_cls,
        Stage.Obj.Hom.zero_apply, ← map_zero (L.cls K)]
    exact congrArg _ (Subtype.ext (DFunLike.congr_fun (P.bp_ortho u h) x.val))

theorem sum_bpWin : ∑ σ, P.bpWin u hL hK σ = 1 := by
  ext y
  obtain ⟨x,rfl⟩ := L.cls_surj K y
  simp only [Stage.Obj.Hom.sum_apply, Stage.Obj.Hom.one_apply, bpWin, Hom.win_cls,
    ← map_sum]
  refine congrArg _ (Subtype.ext ?_)
  simpa using P.sum_bp_apply u x.val

theorem bpWin_map {X} (h : P.Split X) (σ) :
    (P.bpWin u hL hK σ).map ((P.red u X).cut L K) =
      (P.red u (P.branch σ X)).cut L K := by
  ext y
  simp only [Stage.Obj.Hom.mem_map, bpWin, Sub.mem_cut]
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rw [Hom.win_cls]; exact ⟨_,P.bp_carries u σ _ hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_,⟨x,P.red_mono u (h σ) hx,rfl⟩,?_⟩
    rw [Hom.win_cls]
    exact congrArg _ (Subtype.ext (P.bp_red_self u σ X hx))


include hL hK

theorem len_cut_split {X} (h : P.Split X) :
    len ((P.red u X).cut L K) = ∑ σ, len ((P.red u (P.branch σ X)).cut L K) := by
  rw [(P.bpWin_ortho u hL hK).len_eq_sum (P.sum_bpWin u hL hK)]
  · simp only [P.bpWin_map u hL hK h]
  · intro σ
    rw [Stage.Obj.Hom.Stable, P.bpWin_map u hL hK h]
    exact Sub.cut_mono (P.red_mono u (h σ)) ..

theorem idx_split {X} (h : P.Split X) :
    (P.red u X).idx L K = ∑ σ, (P.red u (P.branch σ X)).idx L K := by
  simp only [Sub.idx, ← Finset.sum_div, Finset.sum_sub_distrib]
  rw [P.len_cut_split u hL hK h, P.len_cut_split u hK hL h]

omit hK

theorem rate_split {X} (h : P.Split X) (hx : P.Stable X) :
    P.rate u X = ∑ σ, P.rate u (P.branch σ X) := by
  rw [← P.idx_shift_one u hx L, P.idx_split u hL (hL.shift 1) h]
  exact Finset.sum_congr rfl fun σ _ => P.idx_shift_one u (hx.branch σ) L

end Board

namespace Plate.Full

variable {P : Plate D W s} (H : P.Full)
include H

theorem splitLat_enf (u) : P.SplitLat u (P.enf u) :=
  fun _ => H.sends_enf_good (D.good_proj _) u


theorem rate_split (u) {X} (h : P.Split X) (hx : P.Stable X) :
    P.rate u X = ∑ σ, P.rate u (P.branch σ X) :=
  P.rate_split u (H.splitLat_enf u) h hx

theorem cal_split {X} (h : P.Split X) (hx : ∀ σ, P.Cal (P.branch σ X)) : P.Cal X := by
  have hs : P.Stable X := by
    rw [← h.iSup_branch]
    exact .iSup (fun σ => (hx σ).stable)
  refine ⟨hs, fun u => ?_⟩
  rw [H.rate_split u h hs, h.len, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => (hx σ).eq u

end Plate.Full
end OAI.NumberTheory.ShaFiniteness
