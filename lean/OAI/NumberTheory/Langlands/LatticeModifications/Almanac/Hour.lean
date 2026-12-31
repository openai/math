module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Credentials
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Diary

/-!
# An hour of overlapping receipts

For CM sharing we use demand-wise matching. Across two missions,
through requested demands, we want receipts sharing a remote bridge.
We may use slack:

* the bridge supplied to the first mission reads a possibly larger
  footprint at a higher order;
* the same bridge at the other mission reads a possibly smaller
  footprint at a lower order.

Speeds may be perturbed in these comparisons within those
order ratios.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Almanac

open Filter Anchor

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}

structure Finer {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}
    (U : UFrame I) {v : I → Venue l y} {x : ℕ}
    (f : Fleck v x) (u : ℝ) (g : Fleck v x) (u' : ℝ) : Prop where
  price : u ≤ u'
  speed (i) : u * g.blot.w i ≤ u' * f.blot.w i
  trace : f.blot.trace ⊆ g.blot.trace
  center : ∀ᶠ i in U.f, f.center i = g.center i

def Room (p q : Portico S) : Prop :=
  closure (p.U : Set (Offset S.n F)) ⊆ interior (q.U : Set (Offset S.n F)) ∧
  closure (p.V : Set (Offset S.n F)) ⊆ interior (q.V : Set (Offset S.n F))

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {b : Banner l a} {I : Type}
variable {X : I → WireSys B.N} {s : I → Shipment}
variable {o' : Outpost B} {l' : S.Scope o'.p} {a' : S.QuakeShape} {b' : Banner l' a'}

namespace Diary

variable (D : Diary o b X s)

abbrev towns := venues D.r.site
abbrev Plaint := b.Plaint D.towns
abbrev here (r : Route I) : Route D.r.Log := r.reindex (fun j => j.1)


abbrev slip (r : Route I) (t : Terrain l (fun _ => a)) (A : Badges)
    {x} (f : Fleck D.towns x) := (D.here r).lease o D.r.site t A f

def Accepts (V : UFrame I) (r : Route I) (t : Terrain l (fun _ => a))
    (A : Badges) {x} (f : Fleck D.towns x) (u : ℝ)
    (z : Remote S X (fun i => A.withZoom (r.zoom i))) : Prop :=
  ∃ j h, u ∈ Set.Ioo 0 j ∧ (D.slip r t A f).Settled (U := D.during V) h j ∧
    (D.slip r t A f).job.JetCert (D.during V) u (D.r.lifted z)

end Diary

variable (D : Diary o b X s) (E : Diary o' b' X s)

def Twin (V : UFrame I) (r : Route I)
    (t : Terrain l (fun _ => a)) (t' : Terrain l' (fun _ => a')) (A : Badges)
    {x x'} (f : Fleck D.towns x) (u : ℝ) (f' : Fleck E.towns x') (u' : ℝ) : Prop :=
  ∃ g v g' v' z, Finer (D.during V) f u g v ∧ Finer (E.during V) g' v' f' u' ∧
    D.Accepts V r t A g v z ∧ E.Accepts V r t' A g' v' z


def Hour (U : UFrame I) (d : D.Plaint) (d' : E.Plaint) : Prop :=
  Across U (fun V => ∃ r t t',
    D.P.Registered (D.during V) (D.here r) t ∧ E.P.Registered (E.during V) (E.here r) t' ∧
    Twin D E V r t t' r.X (b.left d.port d.c) d.q.1 (b'.left d'.port d'.c) d'.q.1 ∧
    Twin D E V r t t' r.Y (b.right d.port d.c) d.q.2 (b'.right d'.port d'.c) d'.q.2)

def Overlaps (U : UFrame I) (n : Cradle l a) : Prop :=
  ∀ B, b.Nears (D.during U) (n.center b D.towns B) → ∀ H > 0, ∀ d,
    ∃ c c' d',
      n.Reaches b (D.during U) B H c ∧ b'.Nears (E.during U) c' ∧
      ∀ p p', b.Reads p → b'.Reads p' → p.d = d → p'.d = d' → Room p p' →
        ∀ q q' : Fare, q.Fits b.j → q'.Fits b'.j → q.1 < q'.1 → q.2 < q'.2 →
        Hour D E U ⟨p,q,c⟩ ⟨p',q',c'⟩

/-- ABI for overlapping hours. -/
def HourLaw (S : FieldSetup F) (B : Backdrop) : Prop :=
  ∀ {o o' : Outpost B} {l : S.Scope o.p} {l' : S.Scope o'.p}
  {a a' : S.QuakeShape} {b : Banner l a} {b' : Banner l' a'}
  {n : Cradle l a} {n' : Cradle l' a'}
  {I : Type} {U : UFrame I} [U.CI] {X : I → WireSys B.N} {s : I → Shipment}
  {D : Diary o b X s} {E : Diary o' b' X s} {g c c' μ μ'},
    Calibrated D.r U (word s) g c → Calibrated E.r U (word s) g c' →
    D.P.Crown (D.during U) n μ → E.P.Crown (E.during U) n' μ' →
    n.Bright b (D.during U) D.towns → n'.Bright b' (E.during U) E.towns →
    b.j = b'.j → Overlaps D E U n → Overlaps E D U n' →
    Share U (swatch S X s) D E

end OAI.NumberTheory.Langlands.LatticeModifications.Almanac
