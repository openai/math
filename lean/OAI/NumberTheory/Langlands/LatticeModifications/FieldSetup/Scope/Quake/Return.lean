module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead

/-!
# Returning from native boxes to readings

API: converse to `Ahead.terminal` up to a crossing loss.

Indeed: for a hit at `z i`, need accuracy of predecessor and post in owner
through that depth. In the native string box these hold with margin c if
owner matches s, and also if not a crossing leg (compatibility).
Remaining case: second crossed leg owned in the other side (the first is
owned on s by hypothesis). Then predecessor is common start of crossing,
accurate; post is opposite middle, accurate by the corner lemma with loss c
since its neighbors are accurate with margin c.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} (q : l.Quake)

/-- Return law. -/
structure Return : Prop where
  of_box {c} (hc : q.Toll c) {r : S.Reading} {X : q.Loupe r} {y : q.Pair}
    {z : S.clock.Osc → ℝ} (s : Bool)
    (hs : ∀ i j, q.shape.Adjacent i j → r (.inl (if s then j else i)) = s)
    {d} (hd : (q.profile s).Native p d)
    (hbox : Tags.String.Box (Tags.depth p (Grain p)) d (X.center.string s) (y.string s))
    (hle : ∀ i, z i + c ≤ q.outDepth s d i) :
    y ∈ X.shell z

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
