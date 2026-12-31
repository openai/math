module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Skiff.Trim.Rowlock

/-! # The regional graph and its representation at a given skiff -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter DG Bench _root_.CategoryTheory
open scoped Ac

variable {I : Type}

namespace Bench.Thread
variable (U : UFrame I) (B : I → Bench)

abbrev Coast (B : I → Bench) := ∀ i, (B i).S.Region

abbrev raft (r : Coast B) : Graph where
  Obj := thread U B
  edge x y := { f : Arr x y // Supported r f }

abbrev Inlet (r t : Coast B) := ∀ᶠ i in U.f, r i ≤ t i

variable {U B}
variable {r t : Coast B}

lemma Inlet.support (h : Inlet U B r t) {X Y : thread U B}
    {f : Arr X Y} (hf : Supported r f) : Supported t f :=
  (hf.and h).mono fun _ p => p.1.mono p.2

abbrev Inlet.incl (h : Inlet U B r t) : (raft U B r).Map (raft U B t) :=
  ⟨id, fun f => ⟨f.1, h.support f.2⟩⟩

theorem Inlet.refl : Inlet U B r r := .of_forall fun _ => le_rfl

end Bench.Thread
namespace PIT.Skiff.Trim

open Thread

variable {D : Type} [AddCommGroup D] {M : Machine I}
  {v : Skiff I D} {H : Hedge M}
  {r : Coast M.bench} (x : v.Trim H)
  (o : H.Open) (eff : D → Prop)

/-- Plug a skiff into the regional graph. -/
abbrev shoal : (raft H.st.U M.bench H.region).Map (H.grove.seeds eff) :=
  ⟨x.with eff, fun f => x.row eff o _ _ f.1 f.2⟩

variable {C : Type*} [Category* C] {eff} (y : (H.grove.seeds eff).Rep C)

/-- The regional action. -/
abbrev la := y.pre (x.shoal o eff)

/-- The regional action, restricted to the arrows supported in r. -/
abbrev lo (h : Inlet H.st.U M.bench r H.region) := (x.la o y).pre h.incl

end PIT.Skiff.Trim
end OAI.NumberTheory.Langlands.LatticeModifications
