module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Aura
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Pinned.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chamber

/-!
# The chip cube's job

Fix broad width x, a yaw y (with fee f), a rational aperture j>0,
and D a cube dimension bigger than the unary dimension.
At chip count n ≥ D we need a raft of speaker maps:

* target a precise speaker at width x+n•y;
* sources y back;
* maps sending base (toll) cut into target, sending deadline cuts
  into target deadline cuts;
* the latter jointly generating modulo bottom deadline, at j,
  in the measurement chosen by any scope and pick.

We allow *any* such speakers with specified marker and mass.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable [Serre.Available.{0}]
variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

open LongBridge

/-- Toll and deadline parts of the raft condition. -/
structure Paddles (Q : Ministry.Floor r h e) (d : Bool) (f g : e.P.O.Fee)
    {a z : Client M} (o : Mor (voice r L a) (voice r L z)) : Prop where
  toll : o.push (heard r a (Q.screen (e.toll d f))) ≤ heard r z (Q.screen (e.toll d g))
  deadlines {j : ℝ} : 0 < j → ∀ᶠ n in atTop, ∀ K b,
    o.push (heard r a (Clerk.deadlines Q d f n K j b)) ≤
      heard r z (Clerk.deadlines Q d g n K j b)

abbrev landing (Q : Ministry.Floor r h e) (T : Clerk.Scope Ω) (k : T.R.Pick)
    (d : Bool) (j : ℝ) (f : e.P.O.Fee) (a : Client M) (b : Bool) (t : T.R.T) :=
  heard r a (schedule Q T d f j t (k t) b)

/-- Landing part: the maps together fill the target deadline interval. -/
def Lands (Q : Ministry.Floor r h e) (T : Clerk.Scope Ω) (k : T.R.Pick) (d : Bool)
    (j : ℝ) (f g : e.P.O.Fee) {ι : Type} [Fintype ι] {a : ι → Client M} {z : Client M}
    (o : ∀ i, Mor (voice r L (a i)) (voice r L z)) :=
  Covers T k (landing Q T k d j g z false)
    (fun t => landing Q T k d j g z true t ⊔
      Finset.univ.sup fun i => (o i).push (landing Q T k d j f (a i) false t))

def Raft (Q : Ministry.Floor r h e) (paint : Worth.Paint S r) : Prop :=
  ∀ (d : Bool) {x y f} {j : ℚ}, Broad e r paint x j → Yaw Q d y f →
  ∀ {D n : ℕ}, e.P.O.dim < D → D ≤ n + 1 →
  ∀ {m c}, Pinned r m → 0 ≤ c →
  ∀ (T : Clerk.Scope Ω) (k : T.R.Pick),
  ∃ (a : Fin D → Client M) (z : Client M),
    (∀ i, Speaking r (x + n • y) (a i) m c ∧ Precise r (x + n • y) (a i)) ∧
    Speaking r (x + (n + 1) • y) z m c ∧ Precise r (x + (n + 1) • y) z ∧
    ∃ o : ∀ i, Mor (voice r L (a i)) (voice r L z),
      (∀ i, Paddles Q d (n • f) ((n + 1) • f) (o i)) ∧
      Lands Q T k d j (n • f) ((n + 1) • f) o

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
