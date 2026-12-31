module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.ProjectAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.MatchCarry
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase

/-!
# Reading every voucher as a certificate for any pure representative

After two calibrations, expressions as differential operators are also
expressions for **any** representative of the projected character (from
the intermediate step). Works on all pulls including enlarging support.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open AG

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]

namespace Window
variable {X : Node R.k} {P : Counter S σ} {w : Window X P}

lemma Matches.conveys {s j x y} (m : w.Matches s j x) (h : Node.Conveys j x y) :
    w.Matches s j y := by
  intro _ _ t _ u r e
  rw [← Node.Map.kPull_trans]
  apply h
  rw [Node.Map.kPull_trans]
  exact m t u r e

end Window

namespace City

variable {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City S σ T} [C.Flourishes] {i v z : C.Site}

lemma Road.matches (f : C.Road i v) {s j x} (m : i.w.Matches s j x) :
    v.w.Matches (f.script s) j (f.step.kPull x) :=
  m.along f.along f.nice f.good v.healthy

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]

def Road.Fired (f : C.Road i v) : Prop :=
  EO.Calibrates f.step.map (T.strict f.le)

omit [Finite σ] in
lemma Site.fire (i : C.Site) (t : T.Warm) : ∃ v, ∃ f : C.Road i v, f.Fired := by
  obtain ⟨_,⟨f⟩,_,h⟩ := i.high (t i.age)
  exact ⟨_,f,h⟩

omit [Finite σ] in
lemma Road.Fired.lift [Node.ProjectAPI R.k] {f : C.Road i v} (a : f.Fired) (j : ℕ) (α) :
    ∃ y, EO.charge y = EO.part j (f.step.pull α) :=
  Node.ProjectAPI.liftPart a _

theorem refresh [Node.ProjectAPI R.k]
    {f : C.Road i v} {g : C.Road v z} (a : f.Fired) (b : g.Fired)
    {s j α} (h : i.w.Voucher s j α)
    {y} (e : EO.charge y = EO.part j (f.step.pull α)) :
    z.w.Matches (g.script (f.script s)) j (g.step.kPull y) :=
  let ⟨_,m,r⟩ := h.witness
  (g.matches (f.matches m)).conveys
    (Node.ProjectAPI.project (u:=f.step) (v:=g.step) a b r e)

end City
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
