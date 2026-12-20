module

public import OAI.NumberTheory.ShaFiniteness.Via.Ordinary
import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Impose
import OAI.NumberTheory.ShaFiniteness.Fee.Good

/-!
# Shrinking lattices and extra fees
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits Stage StagePortal WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

namespace WCPortal

variable {I : Type} {D : Script} {s : ScoreScale I} {A : I → Cabinet D} {M : Menu}
variable {R : WC D.wt} [R.Sound]

namespace Receive

variable {P : WCPortal s (fun i => (A i).W) R} {f : s.FitsCabinet A M}
variable (L : P.Receive f)

variable (t : M) (p : Fee.Probe D)

theorem cut_suffix {r} (h : Fee.Available M t.val r) :
    (L.c t).cut (fun i => (A i).suffix (f.atI t i) r) = L.square.suffix t r := by
  cases r with
  | none => exact (L.c t).cut_top
  | some r =>
    obtain ⟨hr,ht⟩ := h r rfl
    let z : M := ⟨r,hr⟩
    refine (congrArg _ (funext fun i => (A i).suffix_some (f.atI t i)
      (v := f.atI z i) ht)).trans ?_
    exact ((L.c t).cut_ker (L.c z) _).trans (L.square.suffix_some t (v := z) ht).symm

theorem cut_web (h : Fee.Valid M ⟨t.val,some p⟩) :
    (L.c t).cut (fun i => (A i).web (f.atI t i) p.block p.thinner) =
      L.square.web t p.block p.thinner := by
  unfold Cabinet.web
  refine ((L.c t).cut_iSup _).trans (iSup_congr fun j => ?_)
  exact ((L.c t).cut_map (L.c t) _ _).trans (congrArg _ (L.cut_suffix t (h.thinner rfl j)))

theorem cut_probe (h : Fee.Valid M ⟨t.val,some p⟩) :
    (L.c t).cut (fun i => (A i).probe (f.atI t i) p) = L.square.probe t p :=
  ((L.c t).cut_map (L.c t) _ _).trans (congrArg _ (L.cut_web t p h))

theorem join_shrink (u) :
    ((L.slot t).h u).Join (fun i => (A i).shrink (f.atI t i) p u)
      (L.square.shrink t p u) :=
  ((L.slot t).join u).imposeSet ((L.slot t).join u)
    (fun T h => (L.slot t).maps u (p.okExtra T h).rat)

theorem relax_shrink :
    Relax
      (BundleFam.Cap (fun i => (A i).shrunk (f.atI t i) p t.val.width) (L.c t))
      (L.square.shrunk t p t.val.width).deg
      (L.toll t) :=
  let z : ((L.slot t).pass t.val.width).Alter :=
    ⟨_, _, L.join_shrink t p, (enf_fin (f.slot t)).mono fun _ hu i =>
      (A i).shrink_eq _ _ (hu i)⟩
  z.recover

theorem extra_le (hp : Fee.Valid M ⟨t.val,some p⟩) {b}
    (hb : s.Reads (fun i => (A i).extra (f.atI t i) p) b) :
    L.square.extra t p ≤ b := by
  obtain ⟨r,hr⟩ : ∃ r, s.Reads (fun i => (A i).ordinary (f.atI t i)) r :=
    ⟨_, (f.fee_bound t).reads⟩
  have h := (L.relax_shrink t p).lower (t := r - b)
    ⟨_, L.cut_probe t p hp,
     .of_forall (fun i => (A i).good_shrunk_probe _ _ _),
     (hr.sub hb).congr fun _ => sub_sub_cancel ..⟩
  erw [(L.square.good_shrunk_probe _ _ _).price, WithBot.coe_le_coe] at h
  have h' := L.ordinary_le t hr
  unfold Cabinet.extra
  linarith only [h,h']

theorem fee_le {g : Fee D} {b} (hg : g.Valid M)
    (hb : s.Reads (fun i => (A i).fee g) b) :
    L.square.fee g ≤ b := by
  rcases g with ⟨t,_|p⟩
  · let z : M := ⟨t,hg.mem⟩
    rw [show (Fee.mk t none : Fee D) = .ordinary z.val from rfl, L.square.fee_ordinary z]
    have hr := hb.congr fun i => (A i).fee_ordinary (f.atI z i)
    exact (le_add_of_nonneg_right (((L.slot z).pass _).bias_nonneg)).trans (L.ordinary_le z hr)
  · let z : M := ⟨t,hg.mem⟩
    exact (L.square.fee_extra (s := z) hg).trans_le
      (L.extra_le z p hg (hb.congr fun i =>
        (A i).fee_extra (s := f.atI z i) (hg.mono (f.sub i))))

end Receive
end WCPortal

end OAI.NumberTheory.ShaFiniteness
