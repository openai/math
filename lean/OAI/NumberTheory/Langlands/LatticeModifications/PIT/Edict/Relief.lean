module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Lean
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Program.Test

/-! # Edict relief push -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

open _root_.CategoryTheory

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} (e : Edict M D ι)

open DG

structure Bends : Prop extends e.Leans where
  preserves (d : D) (X : e.program.test.Tw.Obj) : e.program.test.rel X →
    e.program.test.null ((cpx.map (toLeans.wind d)).obj X)

variable {e}

@[instance_reducible]
def Bends.up (h : e.Bends) (d : D) : e.program.test.Up e.program.test where
  f := h.toLeans.wind d
  add := inferInstanceAs (h.toLeans.wind d).Additive
  preserves := h.preserves d

@[instance_reducible]
def Bends.push (h : e.Bends) {d : D} (hd : e.head.eff d) : e.program.test.Push where
  move := h.up (-d)
  s := h.toLeans.fly hd

open Classical in
/-- Canonical effective relief. Dummy out of range. -/
def relief (e : Edict M D ι) (d : D) : e.program.test.Push :=
  if h : e.Bends ∧ e.head.eff d then h.1.push h.2
  else
    { move := {
        f := 𝟭 _
        preserves := fun _ t => e.program.test.null_of_rel t }
      s := 𝟙 (𝟭 _) }

theorem Bends.relief (h : e.Bends) {d : D} (hd : e.head.eff d) : e.relief d = h.push hd :=
  dite_eq_left (And.intro h hd)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
