/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Hears
public import OAI.NumberTheory.RankCircuits.Flags.Chart

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}

lemma away {X : V.Flag} (h : X.Fits g) {t} (k : ¬ g.Mod t) :
    X.cut t = (0 : V.Flag).cut t := by
  obtain ⟨b,m,s⟩ := h
  rw [Flag.cut_zero]
  split
  · exact s.low (by trop)
  · exact s.high (by trop)

/-- Negligibility through g, integrated. -/
lemma hears_of_cut (hg : g ≤ G) {X : V.Flag} {Y : W.Flag} {f : V ⟶ₕ W}
    (hx : X.Fits g) (hy : Y.Fits g)
    (h : ∀ t, g.Tiny ((f.image (X.cut t)).leak (Y.cut t))) : Hears g X f Y := by
  have p : X.leak f Y =ₐ[G.res g.v] 0 := by
    layer t
    by_cases m : g.Mod t
    · right; rtrop only [m,h t,hg]
    · left; rw [away hx m, away hy m]
      simp only [Flag.cut_zero]
      split <;> simp
  rtrop only [p,hg]

/-- Trace proportionality from dimensional proportionality. -/
lemma tr_rat {c : G.R} (hg : g ≤ G) {X : V.Flag} {Y : W.Flag}
    (hx : X.Fits g) (hy : Y.Fits g)
    (e : V.dim =ₐ[G.res g.v] c * W.dim)
    (h : ∀ t, (X.cut t).dim =ₐ[G.res g.v] c * (Y.cut t).dim) :
    X.tr =ₐ[G.res g.v] c * Y.tr := by
  layer t

  by_cases m : g.Mod t
  · right
    simp only [mul_sub,Flag.cut_zero]
    split <;> simp only [Sub.dim_top, Sub.dim_bot, mul_zero, sub_zero]
      <;> rtrop only [hg,h t,e,m]
  · left; rw [away hx m, away hy m, sub_self, sub_self, mul_zero]

end OAI.NumberTheory.RankCircuits.Collision
