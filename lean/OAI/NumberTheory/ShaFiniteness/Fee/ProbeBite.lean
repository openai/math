module
public import OAI.NumberTheory.ShaFiniteness.Fee.Proportion
public import OAI.NumberTheory.ShaFiniteness.FS.Mask
public import OAI.NumberTheory.ShaFiniteness.FS.MaskCal
public import OAI.NumberTheory.ShaFiniteness.FS.Bite
public import OAI.NumberTheory.ShaFiniteness.Tape.Supported

/-!
# Charge bound on probes
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FS
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} [TapeTheory]
variable (S : FS D) (s : S.menu) (p : Fee.Probe D)

theorem mask_guard {m : Move D.K S.tape.Cut} (h : S.Fine m.X) (u) :
    S.Mask s (S.guard S.view s m u) :=
  (Mask.view h).sup (.range (D.rat_proj _))

open NSA

theorem mask_web {ι : Type} [Finite ι] (b : D.S ⟶ᵢ fixed ι) (thinner) :
    S.Mask s (S.web s b thinner) := by
  let := Fintype.ofFinite ι
  rw [Cabinet.web, ← Finset.sup_univ_eq_iSup]
  apply Finset.sup_induction Mask.bot (fun _ h _ => h.sup)
  intro i _
  exact (S.mask_suffix s _).map (D.rat_lift (Op.rat_block ..))

theorem mask_probe : S.Mask s (S.probe s p) :=
  (S.mask_web ..).map p.okA.rat

variable {S} {X : S.tape.Cut}

theorem Good.resizes_view (h : S.Good X) : S.Resizes s (S.view s X) := by
  intro t ht
  rw [h.res_view ht,S.tie.len_view s h,S.tie.len_view t h]
  field_simp [s.val.width_pos.ne']

theorem Good.stable_view_of_sp (h : S.Good X) (k : S.tape.Sp X)
    {T : D.Bop} (hr : T.Rat) (hp : T.Pure) : ((S.slot s).act T).Stable (S.view s X) :=
  S.tie.stable_view_bop s h hr fun σ => k.stable (hr σ) (hp σ)

theorem Good.len_probe_inf_view (h : S.Good X) (k : S.tape.Sp X) :
    len (S.probe s p ⊓ S.view s X) = len (S.view s X) * p.keep S.menu s.val :=
  S.len_probe_inf s p _ (fun _ => h.stable_view_of_sp s k) (h.resizes_view s)

theorem Good.gap_probe_view (h : S.Good X) (k : S.tape.Sp X) :
    gap (S.probe s p) (S.view s X) =
      (s.val.width * (1 - len X)) * p.keep S.menu s.val := by
  have e := S.good_top.len_probe_inf_view s p S.tape.sp_top
  rw [S.view_top, inf_top_eq, show len (⊤ : (S.slot s).obj.Cut) = _ from S.slot_vol s] at e
  rw [gap,e,h.len_probe_inf_view s p k,S.tie.len_view s h]
  ring

variable {B : S.tape.Hist}

theorem Valid.bite_probe_le (h : S.Valid B) {m : Move D.K S.tape.Cut}
    (hf : S.Fine m.X) (k : S.tape.Sp m.X) :
    S.bite S.view B s m (S.probe s p) ≤
      S.bite S.view B s m ⊤ * p.keep S.menu s.val := by
  have hp := S.mask_probe s p
  refine (h.current.bite_le s hf.good hp.split hp.cal
    (fun u => (hp.inf (S.mask_guard s hf u)).cal)).trans_eq ?_
  rw [hf.good.gap_probe_view s p k, h.current.bite_top s hf.good, ← s.val.rate_mul]
  ring

theorem Valid.paid_probe_le (h : S.Valid B) (k : B.On S.tape.Sp) :
    S.paid S.view B s (S.probe s p) ≤
      S.paid S.view B s ⊤ * p.keep S.menu s.val := by
  induction B with
  | nil => simp
  | cons m B ih =>
    rw [S.paid_cons,S.paid_cons,add_mul]
    exact add_le_add (ih h.tail k.tail)
      (h.tail.bite_probe_le s p h.fine.head k.head)

end OAI.NumberTheory.ShaFiniteness.FS
