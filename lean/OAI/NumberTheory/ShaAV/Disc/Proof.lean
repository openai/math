module

public import OAI.NumberTheory.ShaAV.Disc.Ready
public import OAI.NumberTheory.ShaAV.Disc.Recenter
public import OAI.NumberTheory.ShaAV.Disc.Translate
public import OAI.NumberTheory.ShaAV.AV.Group
public import OAI.NumberTheory.ShaAV.Metric.Rat

/-!
# Disc kit

The local and adelic disc theorems by applying the estimates at a budget.
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV

namespace AV.Params

variable {X : AV} {p : X.Params}

namespace Budget

variable {s : p.System 0} {w : World} {C : ℝ} [SmoothKit] (h : Budget s w C)
  {t : Fin X.g → ℂ}
include h

lemma arcAt (ht : w.sup t < discRadius C) :
    X.HasArcAt w (p.disc w) t (p.arc (p.disc w t)) :=
  (h.converges.recenter (disc_mem (h.relax ht))).2

variable [MetricKit]

lemma add_series [X.Standard] [X.Algebraic] {x i} (hi : X.Peak w x i)
    (ht : w.sup t < discRadius C) (j) :
    w.seriesAt (fun t' => X.aff (x + p.disc w t') i j) t =
      (p.arc (p.disc w t)).eval (fun y => X.aff (x + y) i j) :=
  ((h.arcAt ht).eval
    ((X.regAt_aff (h.ready.add_ne hi ht) j).comp (X.reg_add_left x))).seriesAt_eq

theorem isDisc : p.Disc w (discRadius C) where
  pos := h.disc_pos
  le := by mist only [h.one]
  mat a j := by mist only [h.one, h.mat a j]
  zero := h.ready.zero
  reg ht := (h.converges.recenter (disc_mem (h.relax ht))).1
  eval ht := h.ready.eval (h.relax ht)
  lip hu ht := by mist only [h.one, h.ready.chord_le hu ht]
  antilip hu ht := by mist only [h.one, h.ready.le_chord hu ht]
  surj hx := h.ready.surj (by mist only [h.one, hx])
  analytic j := (h.ready.analytic j).restrict (fun _ => h.disc_le_solve)
  aff_bound ht j :=
    ((w.le_sup _ j).trans (h.ready.bound (h.relax ht))).trans (by mist only [h.one])
  seriesAt ht j := ((h.arcAt ht).aff (h.ready.ne (h.relax ht)) j).seriesAt_eq
  gauss := h.gauss_coord
  act hg hp hw _ ht := h.converges.act hg hp hw (disc_mem (h.relax ht))
  add_lip x _ _ hu ht := by mist only [h.one, h.ready.add_chord_le x hu ht]
  add_antilip x _ _ hu ht := by mist only [h.one, h.ready.le_add_chord x hu ht]
  add_surj hy := h.ready.add_surj hy
  add_ne hi _ ht := h.ready.add_ne hi ht
  add_peak hi _ ht := h.ready.add_peak hi ht
  add_analytic hi := h.ready.add_analytic hi
  add_seriesAt_eval hi _ ht := h.add_series hi ht
  add_gauss_eval hi j := by
    have ht : w.sup (0 : Fin X.g → ℂ) < discRadius C := by simpa using h.disc_pos
    have he := h.add_series hi ht j
    rw [h.ready.zero, World.seriesAt_zero_arg] at he
    rw [← he]
    exact (h.ready.add_analytic hi j).hasSeries.gauss
      (fun _ hu => h.ready.add_bound hi (w.sup_lt h.disc_pos hu) j)
  add_form_analytic hi _ _ hf := X.analytic_div_coord (h.ready.add_analytic hi) hf
  add_form_seriesAt_eval hi _ _ hf _ ht :=
    ((h.arcAt ht).eval
      ((PV.Inf.regAt_form_div hf (h.ready.add_ne hi ht)).comp
        (X.reg_add_left _))).seriesAt_eq

end Budget

lemma adelic_budget [X.Algebraic] (hp : p.Defined OAI.NumberTheory.ShaFiniteness.alg) {x : X}
    (hx : X.Rat OAI.NumberTheory.ShaFiniteness.alg x) (hr : p.Reg x) :
    ∃ C : Slack, ∀ w, Budget (p.system hr) w (C w) := by
  have hs := p.system_defined hr X.defined_alg hp hx
  exact exists_adelic_budget hr hp hx hs.mat hs.coeff

end AV.Params

instance [SmoothKit] [MetricKit] : DiscKit where
  local_disc p w := by
    obtain ⟨_, h⟩ := AV.Params.exists_budget (p.system p.reg_zero) p.reg_zero w
    exact ⟨_, h.isDisc⟩
  global_disc {X} _ {p} hp := by
    obtain ⟨C, h⟩ := AV.Params.adelic_budget hp X.defined_alg.rat_zero p.reg_zero
    exact Classical.epsilon_spec (show ∃ D : Slack, ∀ w, p.Disc w (D w)⁻¹ from
      ⟨C ^ 20, fun w => by rw [Slack.pow_apply]; exact (h w).isDisc⟩)
  arc_gauss hp _ hx hr := by
    obtain ⟨C, h⟩ := AV.Params.adelic_budget hp hx hr
    refine ⟨C ^ 20, fun w j => ?_⟩
    simpa only [Slack.pow_apply, AV.Params.discRadius, inv_inv] using (h w).gauss_coord j

end SAV
