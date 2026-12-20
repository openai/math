/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Pole

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}

variable (a b) [C.Compact] {k l : t.Speed}

/-- Change of normalising constant from `l` (default fastest) to `k`. -/
def bump (k : t.Speed) (l : t.Speed := t.fast) : G.R :=
  a.clip ⊥ k - a.clip ⊥ l

@[legal] theorem legal_bump : Legal (@bump G _ C _ H t W) := by unfold bump; legal

theorem clip_mono (h : k.rate ≤ l.rate) (U : X.Sub) :
    a.clip U l ≤ a.clip U k := by
  obtain ⟨V,hv⟩ := a.best U l
  cash [hv.clip,a.le_clip U V k]

theorem bump_nonneg (h : k.rate ≤ l.rate) : 0 ≤ a.bump k l :=
  sub_nonneg.mpr (a.clip_mono h ⊥)

/-- Penalised degree is bounded by re-clipped degree plus bump. -/
theorem le_reclip (h : k.rate ≤ l.rate) (U V : X.Sub) :
    a.d V l - k.rate * U.delta V ≤ a.d U k + a.bump k l := by
  cash [a.clip_mono h V, a.clip_lip U V k] unfold [d,bump]

/-- Exact recovery. -/
theorem Best.reclip {a : W.Bundle X X'} {U V : X.Sub} (hv : a.Best U V k)
    (h : k.rate ≤ l.rate) :
    a.d U k + a.bump k l = a.d V l - k.rate * U.delta V := by
  cash [hv.clip, a.le_reclip h U V, a.mark_le_clip V l] unfold [d,bump]

variable [W.Graded]

theorem grade_reclip (h : k.rate ≤ l.rate) (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) :
    a.d U k + b.d V k ≤ₐ[t.h.v]
      a.d (f.stop U V) k + b.d (f.pass U V) k + a.pole b f l := by
  obtain ⟨U',hu⟩ := a.best U k
  obtain ⟨V',hv⟩ := b.best V k
  have e : a.d U k + b.d V k - (a.d (f.stop U V) k + b.d (f.pass U V) k) ≤
      a.d U' l + b.d V' l - (a.d (f.stop U' V') l + b.d (f.pass U' V') l) := by
    cash [hu.reclip h, hv.reclip h, f.delta_stop_pass U U' V V',
      a.le_reclip h (f.stop U V) (f.stop U' V'),
      b.le_reclip h (f.pass U V) (f.pass U' V')]
  rtrop -triggers only [e,a.grade b f U' V' l]

theorem pole_mono (h : k.rate ≤ l.rate) (f : X ⟶ₕ Y) :
    a.pole b f k ≤ₐ[t.h.v] a.pole b f l := by
  have e := a.grade_reclip (a ×ᵥ b) h ((Hom.id X).pair f) ⊤ ⊥
  have ker : ((Hom.id X).pair f).ker = ⊥ := by ext; simp [El.ext_iff]; simp +contextual
  rw [Hom.pass_bot, ← Hom.graphOver_eq_image, Hom.graphOver_top] at e
  simp [ker] at e
  change a.vol k - (a ×ᵥ b).d f.graph k ≤ₐ[t.h.v] _
  rtrop -triggers only [e, a.pole_pair a b (Hom.id X) f l, a.pole_id l]

end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square
