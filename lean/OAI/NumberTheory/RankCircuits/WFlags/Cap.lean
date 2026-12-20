/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.WFlags.Degree

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

namespace HX.Obj.Flag

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {F : V.Flag} {l r : ℝˢ}

lemma Within.window (h : F.Within l r) (e : l ≤ r) (f : V.Sub → G.R) (b : f ⊥ = 0)
    (ml : G.Mod l := by score_mod) (mr : G.Mod r := by score_mod)
    (d : Legal f := by legal) :
    F.lift f - G.res l * f ⊤ = lineInt l r (fun x => f (F.cut x)) ml mr := by
  rw [h.lift e f, b, mul_zero, sub_zero]; ring

end HX.Obj.Flag

namespace NSA

lemma lineInt_le {G g : Scale} (hg : g ≤ G) {l r : ℝˢ} (ml : g.Mod l) (mr : g.Mod r)
    {A B : ℝˢ → G.R}
    (h : ∀ x, l < x → x ≤ r → A x ≤ₐ[G.res g.v] B x)
    (a : Legal A := by legal) (b : Legal B := by legal) :
    lineInt l r A ≤ₐ[G.res g.v] lineInt l r B := by
  layer x
  split
  · exact .inr ⟨h x ‹_ ∧ _›.1 ‹_ ∧ _›.2, by rtrop⟩
  · exact .inl le_rfl

end NSA
namespace Square.Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y : C.Obj} {X' Y' : HPrime → H.Obj} {p : HPrime}
  (a : W.Bundle X X') (b : W.Bundle Y Y')

variable [C.Compact] {F : X.Flag} {l r : ℝˢ}

lemma dg_window (h : F.Within l r) (e : l ≤ r) (k : t.Speed := t.fast)
    (ml : G.Mod l := by score_mod) (mr : G.Mod r := by score_mod) :
    a.dg F k - G.res l * a.vol k = lineInt l r (fun x => a.d (F.cut x) k) ml mr := by
  have : Legal X' := a.legal_hot
  exact h.window e (fun u => a.d u k) (a.d_bot k)

variable {g : Scale} (hg : g ≤ G) (ml : g.Mod l) (mr : g.Mod r)
variable (h : F.Within l r) (e : l ≤ r)
include hg ml mr h e

lemma dg_window_upper {c : G.R} {k : t.Speed}
    (bound : ∀ x, l < x → x ≤ r → a.d (F.cut x) k ≤ₐ[G.res g.v] c) :
    a.dg F k - G.res l * a.vol k ≤ₐ[G.res g.v] (G.res r-G.res l) * c := by
  have : Legal X' := a.legal_hot
  rw [a.dg_window h e k, ←lineInt_const (ma := by trop) (mb := by trop) e]
  exact lineInt_le hg ml mr bound

lemma dg_window_lower {c : G.R} {k : t.Speed}
    (bound : ∀ x, l < x → x ≤ r → c ≤ₐ[G.res g.v] a.d (F.cut x) k) :
    (G.res r-G.res l) * c ≤ₐ[G.res g.v] a.dg F k - G.res l * a.vol k := by
  have : Legal X' := a.legal_hot
  rw [a.dg_window h e k, ←lineInt_const (ma := by trop) (mb := by trop) e]
  exact lineInt_le hg ml mr bound

lemma dg_window_compare {B : Y.Flag} (i : B.Within l r) {c : G.R} {k : t.Speed}
    (cmp : ∀ x, l < x → x ≤ r →
      a.d (F.cut x) k ≤ₐ[G.res g.v] b.d (B.cut x) k + c) :
    a.dg F k - G.res l * a.vol k ≤ₐ[G.res g.v]
      b.dg B k - G.res l * b.vol k + (G.res r-G.res l) * c := by
  have : Legal X' := a.legal_hot
  have : Legal Y' := b.legal_hot
  rw [a.dg_window h e k,b.dg_window i e k, ←lineInt_const (ma := by trop) (mb := by trop) e]
  layer x
  split
  · exact .inr ⟨cmp x ‹_ ∧ _›.1 ‹_ ∧ _›.2, by rtrop⟩
  · exact .inl (by simp)

omit hg ml mr h e
variable [W.Graded]

lemma dg_move (u : X ≃ₕ Y) (h : F.Within l r) (e : l ≤ r) (k : t.Speed := t.fast)
    (ml : t.h.Mod l := by rtrop) (mr : t.h.Mod r := by rtrop) :
    a.dg F k - G.res l * a.vol k ≤ₐ[G.res t.h.v]
      b.dg (u.move F) k - G.res l * b.vol k +
      (G.res r-G.res l) * a.pole b u.hom k := by
  apply a.dg_window_compare b t.gaps.2.2.le ml mr h e (h.move u)
  intro x _ _
  rw [Iso.cut_move]
  rtrop only [t.gaps,a.push_inj b u.hom u.injective (F.cut x) k]

lemma dg_auto (u : X.Aut) (h : F.Within l r) (e : l ≤ r) (k : t.Speed := t.fast)
    (ml : t.h.Mod l := by rtrop) (mr : t.h.Mod r := by rtrop) :
    a.dg F k ≤ₐ[G.res t.h.v] a.dg (u.move F) k +
      (G.res r-G.res l) * a.pole a u.hom k := by
  trop only [a.dg_move a u h e k ml mr]

end Square.Curve.Bundle
end OAI.NumberTheory.RankCircuits
