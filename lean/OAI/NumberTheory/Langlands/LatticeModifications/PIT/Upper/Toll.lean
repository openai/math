module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Addr
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Course
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Casting

/-! # Paying for switches -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

/-- Packet switch at fixed label and rank, using only `cheap` packets. -/
inductive SwitchPath (e : Edict M D ι) (cheap : Addr I → Prop) :
    e.Packet → e.Packet → Prop where
  | edge (p q : e.Packet) :
      cheap (addr p) → cheap (addr q) →
      e.program.test.label p = e.program.test.label q →
      e.program.test.rank p = e.program.test.rank q →
      ∀ f : p ⟶ q, IsIso (e.program.test.gen.map f) →
      SwitchPath e cheap p q
  | symm {p q} : SwitchPath e cheap p q → SwitchPath e cheap q p
  | trans {p q r} : SwitchPath e cheap p q → SwitchPath e cheap q r → SwitchPath e cheap p r

/-- Hypothesis on `cheap`: ideal with ample supply of trials. -/
structure Subsidy (e : Edict M D ι) (cheap : Addr I → Prop) : Prop where
  sub {A B} : cheap B → In e.st A B → cheap A
  union {A B} : cheap A → cheap B → cheap (together A B)
  samples (A) (x : Qty) (d : D) : Own e A → e.st.F.supports x →
    ∃ z : TestCase M D, z.Ready e.st e.roles ∧ z.ctx.Use e.st A ∧
      z.caster.tag.width = x ∧ z.caster.tag.yaw = d ∧ cheap z.caster.text

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
