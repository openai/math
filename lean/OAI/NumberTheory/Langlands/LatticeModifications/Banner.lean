module

public import OAI.NumberTheory.Langlands.LatticeModifications.Viewlet

/-!
# Fixed tuples of quakes as wall scenes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup Scope Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

namespace FieldSetup.Scope.Quake

abbrev Balanced (q : l.Quake) (s : Bool) :=
  Neutral l.perm (q.profile s).word

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev rowShape (q : I → l.Quake) (s : I → Bool)
    (h : ∀ i, (q i).Balanced (s i)) : Shape (l.roster I) where
  profile i := (q i).profile (s i)
  neutral := h

abbrev rowScene (q : I → l.Quake) (s : I → Bool)
    (h : ∀ i, (q i).Balanced (s i)) : Scene (rowShape q s h) l.field where
  tag j := (q j.1).tag (((q j.1).arr (s j.1)).panelEquiv j.2)

abbrev oneShape (q : l.Quake) (s : Bool)
    (h : q.Balanced s) : Shape (l.roster Unit) :=
  rowShape (fun _ => q) (fun _ => s) (fun _ => h)

abbrev oneScene (q : l.Quake) (s : Bool)
    (h : q.Balanced s) : Scene (q.oneShape s h) l.field :=
  rowScene (fun _ => q) (fun _ => s) (fun _ => h)

def asPair {q r : l.Quake} (e : q = r) : q.Pair ≃ r.Pair :=
  Equiv.cast (congrArg Quake.Pair e)

def asString {q r : l.Quake} (e : q = r) (s : Bool) : q.String s ≃ r.String s :=
  Equiv.cast (congrArg (fun t : l.Quake => t.String s) e)

theorem asPair_string {q r : l.Quake} (e : q = r) (x : q.Pair) (s : Bool) :
    (asPair e x).string s = asString e s (x.string s) := by cases e; rfl

end FieldSetup.Scope.Quake

namespace Viewlet

variable {I : Type} [Fintype I] [DecidableEq I]
  {y : ℕ → S.QuakeShape} (P : Viewlet l y I) {v : Venue l y}
  {Z : Finset ℕ} {q : I → l.Quake}

/-- When viewed quakes are literally these. -/
def Shows (v : Venue l y) (q : I → l.Quake) :=
  ∀ i, v.quake (P.slot i) = q i

omit [Fintype I] [DecidableEq I] in
theorem Shows.balanced {P : Viewlet l y I} (h : P.Shows v q) (i : I) :
    (q i).Balanced (P.side i) :=
  h i ▸ (show (v.quake _).Balanced (P.side i) from P.neutral i)

variable {P}

theorem Shows.sees (h : P.Shows v q) :
    P.Sees v (Quake.rowScene q P.side h.balanced) := by
  cases funext h
  exact .refl

theorem Shows.strings (h : P.Shows v q) (hv : ∀ i, P.slot i ∈ Z)
    (a : v.Pose Z) (i : I) :
    h.sees.strings hv a i =
      (Quake.asPair (h i) (a.pair ⟨_, hv i⟩)).string (P.side i) := by
  cases funext h
  rfl

theorem Shows.atSlot (h : P.Shows v q) (i : I)
    (x : (Quake.rowScene q P.side h.balanced).Strings) :
    h.sees.atSlot i x = (Quake.asString (h i) _).symm (x i) := by
  cases funext h
  rfl

end Viewlet

end OAI.NumberTheory.Langlands.LatticeModifications
