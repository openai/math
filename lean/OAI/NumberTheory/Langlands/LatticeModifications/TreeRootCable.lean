module

public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCore
public import OAI.NumberTheory.Langlands.UFrame.Branch
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Fountain
public import OAI.NumberTheory.Langlands.LatticeModifications.Smooth

/-!
# Specializing preparations

For extending arithmetic coefficients over a second layer (e.g. a lag
or a duration), use the following procedure.

* One source year to an entire target family: a Reel says what it means
  for them to extend an entry at one word, compatibly with tie.
  For example, target cuts represent the original cut via an embedding
  into a limit.
* For each source year we have such a reel over a whole Branch fiber.
  The Passage condition asks that this relation transfers the
  word-tests for all pertinent tempos.
* Hence we can lift any whole station's record. In fact we can keep
  given lifts on any subdecks, even all its vertices: we are free to
  choose the lifted entries and then repair.

`CableKit` the interface; also includes the check transfer property
regardless of alignment only by Passage.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Supply Filter

variable {I J : Type}

namespace Script

structure Reel (S : Script) (T : Theme J) where
  rel (w) (p : S.entry w) (q : ∀ j, (T j).entry w) : Prop

namespace Reel

variable {S : Script} {T : Theme J}

def On (r : Reel S T) (s : Sigils) (x : S.Plan) (y : ∀ j, (T j).Plan) : Prop :=
  ∀ w, w ⊆ s → r.rel w (x w) (fun j => y j w)

structure Works (r : Reel S T) (V : UFrame J) : Prop where
  lifts (w p) : ∃ q, r.rel w p q

  congr {w p q q'} : (∀ᶠ j in V.f, q j = q' j) → r.rel w p q → r.rel w p q'
  tie {w p q} : r.rel w p q →
    ∀ (x : S.Plan) (y : ∀ j, (T j).Plan),
      (∀ a, a ⊂ w → r.rel a (x a) (fun j => y j a)) →
        r.rel w (S.tie w p x) (fun j => (T j).tie w (q j) (y j))

end Reel
end Script

namespace Theme

def Cable (S : Theme I) (T : Theme J) := ∀ i, Script.Reel (S i) T

variable {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}

namespace Cable

variable (r : S.Cable T)

def line (i : I) : Script.Reel (S i) T := r i

def Goes (d : Deck U) (x : S.Records) (y : T.Records) : Prop :=
  ∀ᶠ i in U.f, (r.line i).On (d.tray i).sigils (x.plan i) y.plan

def Works (p : U.Branch V) : Prop :=
  ∀ᶠ i in U.f, (r.line i).Works (p.over i)

/-- Through a single tempo's regime (fixed inventory). -/
def Sends (p : U.Branch V) (A : S.Patch) (B : T.Patch)
    (u : UFrame I) (s : I → Sigils) : Prop :=
  ∀ (x : S.Records) (y : T.Records),
    (∀ᶠ i in u.f, (r.line i).On (s i) (x.plan i) y.plan) →
    Agenda.Checks A.agenda u s x.plan →
    Agenda.Checks B.agenda (p.after u) (fun j => s (p.base j)) y.plan


def Passage (p : U.Branch V) (d : Deck U) (A : S.Patch) (B : T.Patch) : Prop :=
  ∀ e : Deck U, e ⊆ d → e.Nonempty → ∀ᶠ i in U.f,
    r.Sends p A B (e.epoch.inn i) (fun k => (e.tray k).sigils)

open Classical

/-- Prescription: a lift for one vertex. -/
def Peg (p : U.Branch V) (x : S.Records) (c : Card U) (d : Card V) (y : T.Records) : Prop :=
  c.Sync p.base d ∧ r.Goes {c} x y ∧
    ∀ᶠ j in V.f, (y.plan j).On (({d} : Deck V).tray j).sigils

structure Law (p : U.Branch V) (d : Deck U) (e : Deck V)
    (A : S.Patch) (B : T.Patch) (x : S.Records) : Prop where
  checks (y : T.Records) : r.Goes d x y →
    ∀ E : Deck V, E ⊆ e → E.Nonempty → ∀ᶠ j in V.f,
      Agenda.Checks B.agenda (E.epoch.inn j) (fun k => (E.tray k).sigils) y.plan
  exists_lift : ∃ y : T.Records, B.OK e y ∧ r.Goes d x y
  pair {c c' : Card U} {t t' : Card V} (y y' : T.Records) :
    c ∈ d → c' ∈ d → t ∈ e → t' ∈ e → c ≠ c' →
    r.Peg p x c t y → r.Peg p x c' t' y' →
    ∃ z : T.Records, B.OK e z ∧ r.Goes d x z ∧
      Agree {t} y z ∧ Agree {t'} y' z


lemma goes_congr_left {d : Deck U} {x x' : S.Records} {y : T.Records}
    (h : Agree d x x') (l : r.Goes d x y) : r.Goes d x' y := by
  filter_upwards [h,l] with i h l w hw
  rw [← h _ hw]
  exact l _ hw

end Cable
end Theme

class CableKit : Prop where
  law {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
    (r : S.Cable T) (p : U.Branch V) (d : Deck U) (e : Deck V)
    (A : S.Patch) (B : T.Patch) (x : S.Records) :
    r.Works p → d.Sync p.base e → r.Passage p d A B → A.OK d x →
    r.Law p d e A B x


/-!
### Transferring through epochs
-/

/-- Suppose a countable family of tests each hold eventually after an epoch
and then a branch. Then they each hold eventually after any tracing epoch.
Here the conclusion is *one* large set of outer indices for all tests.
This is why we ask for a zoom unbounded in inner fibers.
-/
lemma pass_after_epoch {U : UFrame I} {V : UFrame J} (p : U.Branch V)
    {E : U.Epoch} {F : V.Epoch} (ht : UFrame.Epoch.Traces p.base E F)
    {z : I → ℕ} (hz : ∀ᶠ i in U.f, Tendsto z (E.inn i).f atTop)
    {P : ℕ → J → Prop}
    (h : ∀ᶠ i in U.f, ∀ n, ∀ᶠ j in (p.after (E.inn i)).f, P n j) :
    ∀ᶠ j in V.f, ∀ n, ∀ᶠ k in (F.inn j).f, P n k := by
  have hx : ∀ᶠ j in V.f, ∀ n ≤ z (p.base j), (∀ᶠ k in (p.over (p.base j)).f, P n k) → P n j := by
    refine (p.assemble (P := fun i j => ∀ n ≤ z i, (∀ᶠ k in (p.over i).f, P n k) → P n j)).mpr
      (.of_forall fun i => ?_)
    refine (eventually_all_finite (Set.finite_Iic (z i))).mpr ?_
    intro n _
    by_cases he : ∀ᶠ j in (p.over i).f, P n j
    · exact he.mono fun _ h _ => h
    · exact .of_forall fun _ h => absurd h he

  filter_upwards [p.tendsto.eventually h, p.tendsto.eventually hz, F.eventually_iff.mp hx]
    with j hj zj xj n
  have h0 : ∀ᶠ k in (E.inn (p.base j)).f, ∀ᶠ k' in (p.over k).f, P n k' := hj n
  filter_upwards [xj, (ht j).eventually (zj.eventually (eventually_ge_atTop n)),
    (ht j).eventually h0] with k x hk
  exact x n hk


end OAI.NumberTheory.Langlands.LatticeModifications

