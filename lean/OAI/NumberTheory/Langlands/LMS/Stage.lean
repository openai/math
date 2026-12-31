module

public import OAI.NumberTheory.Langlands.LMS.LMSHeightDefs
public import OAI.NumberTheory.Langlands.LMS.Solar.Sun
public import OAI.NumberTheory.Langlands.EN.CostDefs

/-!
# Reference costs at a stage

`Stage.sys p`, `Stage.sun p`, `Stage.J p` uniformly over generic and local sites.
`Stage.J` uses the `EN.SunMap` definition of `J`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN

variable {C : Ac.{0}} [Tensor C] [Rows C] {V : Type} {n : V → ℝ}
  (S : Stage C n) {A : Row C}

abbrev sys : RefSite V → LMS C
  | .gen => S.G
  | .loc v => S.L v

def sun : (p : RefSite V) → S.G.Solar (S.sys p)
  | .gen => .refl S.G
  | .loc v => S.R v

@[simp] theorem sun_gen (x : S.G A) : S.sun .gen x = x := rfl

@[simp] theorem sun_loc (v) (x : S.G A) : S.sun (.loc v) x = S.R v x := rfl

def J (p : RefSite V) : S.G A → S.sys p A → ℝ := ((S.sun p).sunMap A).J

abbrev Refs (r : RefSpec V) (A : Row C) := ∀ i, S.sys (r.site i) A

def cost (r : RefSpec V) (z : S.Refs r A) (x : S.G A) : EReal :=
  augCost S.ht.h (fun p => (S.sun p).sunMap A) r z x

theorem cost_eq (r : RefSpec V) (z : S.Refs r A) (x : S.G A) :
    S.cost r z x = S.ht.h x - ↑(∑ i, r.w i * S.J _ x (z i)) := rfl

def minimizer (r : RefSpec V) (z : S.Refs r A) : S.G A :=
  hn (S.cost r z)

end OAI.NumberTheory.Langlands.LMS.Stage
