module

public import OAI.NumberTheory.Langlands.RankHomScore
public import OAI.NumberTheory.Langlands.Score.ScoreDegreeDefs
public import OAI.NumberTheory.Langlands.Degree.HNDefs
import OAI.NumberTheory.Langlands.ScoreDegree
import OAI.NumberTheory.Langlands.RankHomGrid
import OAI.NumberTheory.Langlands.Degree.HN
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Detecting repeated slopes

For amplification with symmetry: if the symmetry-invariant cuts are
in the image, optimization commutes.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.RankHom

variable {L M : Type*}
    [CompleteLattice L] [Ranked L] [CompleteLattice M] [Ranked M]
    {r : RankHom L M} {D : Degree L} {E : Degree M}

public structure Detects (r : RankHom L M) (D : Degree L) (E : Degree M) : Prop where
  degree (x) : E (r x) = r.scale * D x
  invariant (y : M) :
    (∀ s : RankHom M M, s.scale = 1 → (∀ z, E (s z) = E z) → (∀ x, s (r x) = r x) →
      s y = y) → y ∈ Set.range r

theorem Detects.net (h : r.Detects D E) (t x) :
    E.net t (r x) = r.scale * D.net t x := by
  rw [Degree.net, Degree.net, h.degree, r.rk_apply, mul_left_comm t, sub_eq_add_neg,
    sub_eq_add_neg, ← EReal.coe_neg, ← EReal.coe_neg, ← mul_neg, EReal.coe_mul,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr r.scale_nonneg)
      (EReal.coe_ne_top _)]

variable [CutOK L] [CutOK M]

public theorem Detects.hn (h : r.Detects D E) :
    r.mapScore D.hn = E.hn := by
  refine Degree.IsHN.eq fun t => ?_
  rw [ge_mapScore]
  have inv (s : RankHom M M) (hs : s.scale = 1) (he : ∀ z, E (s z) = E z) :
      s (E.hn.ge t) = E.hn.ge t := by
    have hp : E.IsOpt t (s (E.hn.ge t)) := by
      rw [Degree.IsOpt, Degree.net, he, s.rk_apply, hs, one_mul]
      exact E.opt_hn_ge t
    exact eq_of_le_of_rk_ge hp.le_hn_ge (by rw [s.rk_apply, hs, one_mul])
  obtain ⟨x,hx⟩ := h.invariant _ fun s hs he _ => inv s hs he
  refine (E.net_le_profit ..).antisymm ?_
  rw [← E.net_hn_ge, ← hx, h.net, h.net, D.net_hn_ge]
  exact mul_le_mul_of_nonneg_left (D.net_le_profit ..) (EReal.coe_nonneg.mpr r.scale_nonneg)

private theorem fee {f : Score L} (hf : f.Bounded) (hd : ∀ x, E (r x) = r.scale * D x)
    (x : L) :
    (E + (r.mapScore f).degree) (r x) = r.scale * (D + f.degree) x := by
  rw [Degree.add_apply, Degree.add_apply, hd, Score.degree_apply hf.l2.l1,
    Score.degree_apply (hf.mapScore _).l2.l1,
    ← mapScore_ind, pair_mapScore, EReal.coe_mul,
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr r.scale_nonneg)
      (EReal.coe_ne_top _)]

public theorem Detects.add_score (h : r.Detects D E) {f : Score L} (hf : f.Bounded) :
    r.Detects (D + f.degree) (E + (r.mapScore f).degree) := by
  refine ⟨fee hf h.degree, fun y hy => h.invariant y (fun s hs he hr => hy s hs ?_ hr)⟩
  intro z
  have hd x : E (s x) = s.scale * E x := by rw [he, hs, EReal.coe_one, one_mul]
  have hm : s.mapScore (r.mapScore f) = r.mapScore f :=
    Score.ext (funext fun t => hr _)
  simpa only [hm, hs, EReal.coe_one, one_mul] using fee (hf.mapScore r) hd z

end OAI.NumberTheory.Langlands.RankHom
