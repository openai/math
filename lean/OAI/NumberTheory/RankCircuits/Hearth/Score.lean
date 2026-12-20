module
public import OAI.NumberTheory.RankCircuits.Hearth.Permit
public import OAI.NumberTheory.RankCircuits.Harp.Range

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Hearth
open NSA Igneous Harp Growth ScaleSeq
set_option synthInstance.maxSize 4096

/-- Pulse charge time. -/
def pulseTime : ℝˢ := hexp 3

theorem pulseTime_std : pulseTime = std (Real.exp 3) := by
  unfold pulseTime; standardize; norm_num

@[trop_trigger pulseTime] theorem pulseTime_bounds : 1 ≤ pulseTime ∧ pulseTime ≼ 1 := by
  rw [pulseTime_std]
  constructor
  · standardize; exact Real.one_le_exp (by norm_num)
  trop

@[internal] def adjust (c : ℝˢ) : ℝˢ := max 0 (min c burnCap)

theorem adjust_mod (c) : gS.Mod (adjust c) := by unfold adjust; trop

namespace BurnOK

variable {c : ℝˢ}

theorem adjust_eq (h : BurnOK c) : adjust c = c := by
  rw [adjust,min_eq_left h.2,max_eq_right]
  exact le_trans (by trop) h.1

theorem mod_g (h : BurnOK c) : gS.Mod c := by rw [← h.adjust_eq]; exact adjust_mod _

theorem pos (h : BurnOK c) : 0 < topS.res c := by
  unfold BurnOK at h; rtrop

end BurnOK


variable (f : Fuel) (E : EC.Env)

def Fuel.fire : Score E := f.total (ign E)
def Fuel.mock : Score E := f.total (proxy E)

@[legal] theorem Fuel.legal_fire : Legal (fun f : Fuel => f.fire E) := by unfold fire total; legal
@[legal] theorem Fuel.legal_mock : Legal (fun f : Fuel => f.mock E) := by unfold mock total; legal

theorem Fuel.total_uses (P : Note E → Prop) (g : Row → ℝˢ → Score E)
    (h : ∀ r t, f.Has r t → (g r t).Uses P) : (f.total g).Uses P := by
  cases f using Fuel.cases
  · rw [total_one]; exact h _ _ (by simp)
  rw [total_pair]; exact (h _ _ (by simp)).add (h _ _ (by simp))

theorem Fuel.fire_uses :
    (f.fire E).Uses (fun i => ∃ r, f.Uses r ∧ SingleRow r i) :=
  f.total_uses E _ _ (fun r t h =>
    (uses_ign E r t).mono fun _ s => ⟨r,h.uses,s⟩)

theorem Fuel.mock_uses :
    (f.mock E).Uses (fun i => ∃ r, f.Uses r ∧ SingleRow r i) :=
  f.total_uses E _ _ (fun r t h =>
    (uses_proxy E r t).mono fun _ s => ⟨r,h.uses,s⟩)

namespace Tag
def score (d : Tag) (E : EC.Env) : Score E :=
  d.fold 0
    (fun p c => (p.fire E).scale (adjust c) (adjust_mod _))
    (fun r t j => (flash E r t j).scale pulseTime)

@[legal] theorem legal_score : Legal (fun d : Tag => d.score E) := by unfold score; legal

theorem score_idle : idle.score E = 0 := fold_idle ..
theorem score_burn (c) : (burn f c).score E = (f.fire E).scale (adjust c) (adjust_mod _) :=
  fold_burn ..

theorem score_burn_of_ok {c} (h : BurnOK c) :
    (burn f c).score E = (f.fire E).scale c h.mod_g := by
  simp only [score_burn,h.adjust_eq]

theorem score_pulse (r t i) :
    (pulse r t i).score E = (flash E r t i).scale pulseTime :=
  fold_pulse ..

theorem score_uses (d : Tag) :
    (d.score E).Uses (fun i => ∃ r, d.Uses r ∧ SingleRow r i) := by
  cases d using Tag.cases with
  | idle => rw [score_idle]; exact .zero
  | burn p c =>
    rw [score_burn]
    apply Score.Uses.scale
    simpa only [uses_burn] using p.fire_uses E
  | pulse r t j =>
    rw [score_pulse]
    apply Score.Uses.scale
    exact (uses_flash E r t j).mono fun i s => ⟨r,by simp,s⟩

end Tag

example : Legal (fun f : Fuel => (Tag.burn f 1).score E) := by legal

end OAI.NumberTheory.RankCircuits.Hearth
