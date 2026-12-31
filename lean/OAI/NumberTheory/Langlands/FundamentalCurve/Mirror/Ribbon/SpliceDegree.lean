module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Full
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tape.Splice

/-! Rates on both interval grades from taping. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open scoped Ac
set_option autoImplicit false

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
variable {X Y : C} {u : Mor Y X} {v : Mor X Y}

open ED Torsion Code Filter Topology
variable [Phases] [Division] [TorsionData] [UnaryLaws] [PhaseLaws] [TorsionLaws] [Random.API]
variable [Space C]


omit [PhaseLaws]
namespace Ribbon

private lemma lim {R : Ribbon X} {t} (h : R.Full t) (U) :
    Tendsto (fun d => (↑((R.tape d 0).score U - d * rk U : ℝ) : EReal)) atTop (𝓝 (R.deg U)) :=
  h.lim U

lemma splice {R : Ribbon X} {L H : Ribbon Y} {t a b}
    (h : R.Full t) (hl : L.Full a) (hh : H.Full b)
    (seq : ShortExactA u v)
    (hs : ∀ᶠ d in atTop, (R.tape d 0).Splice (L.tape d 0) (H.tape d 0) u v)
    (he : a + b = t) (U V) :
    R.deg (u.push U) = L.deg U ∧ R.deg (v.pull V) = ↑a + H.deg V := by
  have n := (len C).add seq
  have sc : ∀ᶠ d in atTop,
      (R.tape d 0).score (u.push U) = (L.tape d 0).score U ∧
      (R.tape d 0).score (v.pull V) = d * len C Y + a + (H.tape d 0).score V := by
    filter_upwards [h.high,hl.high,hh.high,hs] with d h l g s
    rw [← l 0]
    exact s.score seq (by rw [l,g,h,n,←he];ring) U V


  constructor
  · refine tendsto_nhds_unique (lim h _) ((lim hl U).congr' ?_)
    filter_upwards [sc] with d hd
    rw [hd.1,show rk (u.push U) = rk U from (len C).sb_push_monic seq.1 _]
  · refine tendsto_nhds_unique (lim h _)
      (((EReal.continuousAt_add (p:=(a,H.deg V)) ?_ ?_).tendsto.comp
        (tendsto_const_nhds.prodMk_nhds (lim hh V))).congr' ?_)
    · simp
    · simp
    · have r : rk (v.pull V) = rk V + len C Y := by
        rw [Sb.rk_eq,Length.sb_pull,seq.3.range,inf_top_eq,← seq.2.range,
          ← Length.rk, Length.rk_monic _ seq.1]; rfl
      filter_upwards [sc] with d hd
      dsimp only [Function.comp_apply]
      rw [hd.2,r,← EReal.coe_add]
      congr 1
      ring

end Ribbon
end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
