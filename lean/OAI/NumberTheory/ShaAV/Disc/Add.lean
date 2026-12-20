module

public import OAI.NumberTheory.ShaAV.Disc.Basic
public import OAI.NumberTheory.ShaAV.Inf.Group

/-!
# Taylor series in a translated disc

Rewriting the disc lemmas in terms of a translated arc.
-/

public section

open OAI.NumberTheory.RankCircuits.EC (World)

namespace SAV.AV.Params.Disc

variable {X : AV} {p : X.Params}

private lemma add_aff (x y : X) {i : X.ι} (hi : X.coord (x + y) i ≠ 0) (j) :
    (X.lift x + p.arc y).aff i j =
      (p.arc y).eval (fun z => X.aff (x + z) i j) := by
  rw [← PV.Inf.eval_aff, PV.Inf.lift_add_eval]
  · exact X.regAt_aff (by simpa) j
  · simpa

variable [X.Standard] [X.Algebraic] {w : World} {r : ℝ}
  (h : p.Disc w r) {x : X} {i : X.ι} {t : Fin X.g → ℂ}

include h

lemma add_seriesAt (hi : X.Peak w x i) (ht : w.sup t < r) (j) :
    w.seriesAt (fun t' => X.aff (x + p.disc w t') i j) t =
      (X.lift x + p.arc (p.disc w t)).aff i j := by
  rw [h.add_seriesAt_eval hi ht, add_aff x _ (h.add_ne hi ht)]

lemma add_gauss (hi : X.Peak w x i) (j) :
    w.Gauss (fun _ => r) ((X.lift x + p.arc 0).aff i j) (w.loss 2) := by
  rw [add_aff x 0 (by simpa using hi.ne)]
  exact h.add_gauss_eval hi j

lemma add_form_seriesAt (hi : X.Peak w x i)
    {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d) (ht : w.sup t < r) :
    w.seriesAt (fun t' => f (x + p.disc w t') / X.coord (x + p.disc w t') i ^ d) t =
      (X.lift x + p.arc (p.disc w t)).eval (fun z => f z / X.coord z i ^ d) := by
  rw [h.add_form_seriesAt_eval hi hf ht, PV.Inf.lift_add_eval]
  exact X.regAt_div hf (g := X.var i ^ d)
    (by simpa using X.pow_mem (X.var_mem i) d)
    (pow_ne_zero _ (by simpa using h.add_ne hi ht))

end SAV.AV.Params.Disc
