module

public import OAI.NumberTheory.ShaAV.Smooth.Arith
public import OAI.NumberTheory.ShaAV.Disc.Realize
public import OAI.NumberTheory.ShaAV.Disc.Taylor

/-!
# Properties of the disc within its radius of convergence

Here we prove equivariance for isometric conjugations and identify
the Taylor arc at every point in the parameter disc.
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV.AV.Params.Converges

variable {X : AV} {p : X.Params} {w : World} {r : Fin X.g → ℝ}
  [SmoothKit] (h : p.Converges w r) {t : Fin X.g → ℂ}
include h

lemma act {w' : World} {g : OAI.NumberTheory.ShaFiniteness.AutC} (hg : X.Stable g) (hp : p.Stable g)
    (hw : ∀ z, w'.v (g z) = w.v z) (ht : t ∈ w.disc r) :
    X.act g (p.disc w t) = p.disc w' (g ∘ t) := by
  refine h.act_of_map hg ?_ hw ht
  intro j
  have he := (p.arc 0).act_coord hg.toStable j
  rw [hp.act_arc hg p.reg_zero, hg.act_zero] at he
  exact he.symm

lemma recenter (ht : t ∈ w.disc r) :
    p.Reg (p.disc w t) ∧ X.HasArcAt w (p.disc w) t (p.arc (p.disc w t)) := by
  have hi := (h.point ht).1
  obtain ⟨γ, hγ⟩ := X.exists_arcAt hi (fun j => (h.hasSeries j).analytic.analyticAt ht)
  have ha : p.IsArc (p.disc w t) γ := by
    refine ⟨hγ.base, fun a => ?_⟩
    rw [← p.eval_eval γ (by rwa [hγ.base]), h.eval ht, add_comm]
    obtain ⟨b, hb, hop⟩ := w.disc_open ht
    exact (hγ.eval (p.regAt_eval hi a)).unique ((w.hasSeriesAt_apply t a).congr hb
      fun u hu => congrFun (h.eval (hop u hu)).symm a)
  have hr := ha.reg hi
  exact ⟨hr, ha.eq_arc hr ▸ hγ⟩

end SAV.AV.Params.Converges
