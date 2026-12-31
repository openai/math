module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sleeve.Lined
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Office.OfficeRetail
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizons.VarPinned

/-!
# An advertised horizontal energy
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]

variable {X : C} {s : Sheet S X} {x : M.Probe s.slot} {H : S.Horizons}

/-- Horizontal degree advertised for probe x. -/
structure Ad (H : S.Horizons) (s : Sheet S X) (x : M.Probe s.slot) where
  deg : S.Deg s.w s.E
  here : H.Here x deg

def advertise (H : S.Horizons) (s : Sheet S X) (x : M.Probe s.slot) : Ad H s x where
  deg := (H.total s.w s.E x).choose
  here := (H.total s.w s.E x).choose_spec

namespace Ad
variable (p : Ad H s x) {a b : Sb X}

def office : Office (Sb X) :=
  ⟨fun u => p.deg (s.inc.push u) ≠ ⊥, fun u => (p.deg (s.inc.push u)).toReal⟩

lemma agree (ha : s.reg a) : p.office.d a = M.eval (s.g a) (M.square x) := by
  simp only [office,H.agree p.here ha,EReal.toReal_coe]; rfl

lemma admits (ha : s.reg a) : p.office.reg a := H.finite p.here ha

lemma link (b : Board s) {u v} (h : u ≤ v)
    {A B} (eu : s.inc.push u = A) (ev : s.inc.push v = B) (k : A ≤ B) :
    ∃ f, (p.office.cell h).Link ((Office.retail p.deg).cell k) f ∧
      ∀ r, s.inc.push (RankIcc.val r) = (f r).val :=
  interval_link h k b.monic eu ev _ _ (fun r s e => by
    simp [Office.cell,Office.retail,office,Degree.rawP,Degree.rawD,e,eu])

lemma pressure (hs : Board s) (q : Ad H s x)
    (ha : s.reg a) (hb : s.reg b) (h : a ≤ b) (J : CutTilt (RankIcc h))
    (hJ : J.Uses fun r => s.reg r.val) (t) :
    (p.office.cell h).call J t = (q.office.cell h).call J t := by
  let k := s.inc.push_mono h
  obtain ⟨f,u,U⟩ := p.link hs h rfl rfl k
  obtain ⟨g,v,V⟩ := q.link hs h rfl rfl k
  obtain rfl : f = g := funext fun r => RankIcc.ext ((U r).symm.trans (V r))
  rw [← u.call, ← v.call,
    ((Office.sells p.deg).cell k (p.admits ha) (p.admits hb)).call,
    ((Office.sells q.deg).cell k (q.admits ha) (q.admits hb)).call]
  refine H.pressure p.here q.here ha hb k _ ?_ _ _ _ _ _
  change (J.refMap f).Uses (fun r => S.Regular s.w s.E r.val)
  rw [CutTilt.uses_refMap]
  refine hJ.mono ?_
  intro r hr
  simpa only [Function.comp_apply, ← U] using
    (show S.Regular _ _ (s.inc.push r.val) from hr)

lemma multiple (hs : Board s) (q : Ad H s x)
    (ha : s.reg a) (hb : s.reg b) (h : a ≤ b) :
    (p.office.cell h).Multiple (q.office.cell h) 1 where
  size := by simp
  total := by simp [Office.cell,p.agree ha,q.agree ha,p.agree hb,q.agree hb]
  call' t := by rw [mul_one,p.pressure hs q ha hb h [] (by simp)]

lemma good (hs : Board s) : p.office.Good := by
  let D : Degree (Sb X) := {
    toFun u := p.deg (s.inc.push u)
    bot := by simp
    top_ne_bot := p.admits hs.top
    bounded := p.deg.bounded.imp fun _ h _ => h _
    supermod u v := by
      simp only [Mor.push_sup,hs.monic.push_inf]
      exact p.deg.supermod ..
    usc := p.deg.usc.comp s.inc.continuous_push
  }
  exact D.goodRaw

variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

def room (hs : s.Valid) : Pin.Room M s.slot (Sb X) :=
  H.pin Booth.laws (r := s.r) ⟨s.inc,hs.monic,hs.range⟩ p.here

lemma valid (hp : H.Pinned Booth.laws) (hs : s.Valid) : (p.room hs).Valid :=
  hp hs.split _ p.here

lemma retail (hs : s.Valid) : p.office = Office.retail (p.room hs).h := rfl

end Ad

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
