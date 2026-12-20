module
public import OAI.NumberTheory.ShaFiniteness.Fee.Potential
public import OAI.NumberTheory.ShaFiniteness.Fee.ProbeBite
public import OAI.NumberTheory.ShaFiniteness.Fee.Good

/-!
# Total fee potential bound
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.FS
open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

set_option synthInstance.maxSize 4096

variable {D : Script} [TapeTheory] (S : FS D) (B : S.tape.Hist) (s : S.menu)
  (p : Fee.Probe D)

theorem clips_unram {u} (h : Unram D.K u.1) :
    S.clips B s p u = S.bases B s u := ite_eq_left h

theorem clips_ram {u} (h : ¬ Unram D.K u.1) :
    S.clips B s p u = S.shrink s p u := ite_eq_right h

@[simp] theorem pot_bot : S.pot B s p ⊥ = 0 := by
  rw [pot,prong,S.view_bot,inf_bot_eq,Bundle.price_bot,Bundle.price_bot]
  simp

@[simp] theorem phi_bot (f) : S.phi B f ⊥ = 0 := by simp [phi]

namespace Valid
variable {S B}

theorem clips_le (h : S.Valid B) : S.clips B s p ≤ S.bases B s := by
  intro u
  by_cases hu : Unram D.K u.1
  · rw [S.clips_unram B s p hu]
  · rw [S.clips_ram B s p hu,bases,h.current.bases_ram s hu]
    exact S.shrink_le ..

theorem drop_clips (h : S.Valid B) (w X) :
    (S.shrunk s p w).drop (S.clips B s p) X = S.paid S.view B s X :=
  h.current.drop_eq_paid s w _ _ (S.shrink_fin s p)
    (fun _ hu => ⟨S.shrink_eq s p ((S.slot s).enf_eq hu), S.clips_unram B s p hu⟩)
    (fun _ hu => S.clips_ram B s p hu) X

theorem price_clipped (h : S.Valid B) (w) {X} (hx : (S.slot s).Good X) :
    (S.shrunk s p w).price X =
      (S.clipped B s p w).price X + S.paid S.view B s X := by
  rw [← h.drop_clips s p w]
  exact (S.shrunk s p w).price_drop (S.clips B s p)
    (((S.clips_fin B s p).and (S.shrink_fin s p)).mono (fun _ h => h.1.trans h.2.symm))
    ((S.good_shrunk s p).mpr hx)

theorem pot_top (h : S.Valid B) (k : B.On S.tape.Sp) :
    S.pot B s p ⊤ ≤ S.extra s p := by
  have hp := h.paid_probe_le s p k
  rw [h.current.paid_top] at hp
  rw [pot,prong,S.view_top,inf_top_eq,Cabinet.extra,h.price_clipped s p _ (S.good_probe s p)]
  change (S.chargedWith S.view B s _).mass - _ - _ ≤ ((S.slot s).can _).mass - _
  rw [h.current.mass_charged]
  linarith only [hp]

theorem phi_top (h : S.Valid B) (k : B.On S.tape.Sp) (f) :
    S.phi B f ⊤ ≤ S.fee f := by
  by_cases v : f.Valid S.menu
  · rw [S.phi_eq_pot B v, S.fee_eq_extra v]
    exact h.pot_top _ _ k
  · rw [phi,dite_eq_right v,S.fee_invalid v]

end Valid
end OAI.NumberTheory.ShaFiniteness.FS
