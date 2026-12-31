module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Coinage

/-!
# Years aligned across a branch

We can match two families of records **before** making any assertions
about their readiness as stations; so we are free to do that separately
on each side. Matching checks tickets (which remain literally the same)
and acceptance on the given Coinage.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open PIT Supply Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {S : Theme I} {T : Theme J}
variable [Serre.Available.{0}]
variable {U : UFrame I} {V : UFrame J}

/-- Methods for matching each old year with the fiber above it. -/
structure Calendar (x : Years K S) (b : U.Branch V) (y : Years K T) where
  day (i) : Coinage (x i) (b.over i) y

namespace Calendar
variable {x : Years K S} {b : U.Branch V} {y : Years K T}
variable (c : Calendar x b y)

@[instance_reducible]
def scope (m : S.Records) (n : T.Records) : Scope (x.rod m) b (y.rod n) where
  good i := (c.day i).accepts (m i) n
  foot i := (c.day i).foot _ _

structure Stable : Prop where
  changes : ∀ᶠ i in U.f, (x i).Changes (b.over i) y
  authority : ∀ᶠ i in U.f, (c.day i).Authority
  coherent : ∀ᶠ i in U.f, (c.day i).Coherent

structure Match (m : S.Records) (n : T.Records) : Prop where
  tray : ∀ᶠ j in V.f, (n j).tray = (m (b.base j)).tray
  accepts : (c.scope m n).Whole

variable {c} {m m' : S.Records} {n n' : T.Records}

/-- Enlarging inventory preserves sails for entries on old inventory. -/
theorem Match.sail (h : c.Match m n) (hc : c.Stable)
    (hm : ∀ᶠ i in U.f, (m' i).Enlarges (m i))
    (hn : ∀ᶠ j in V.f, (n' j).Enlarges (n j))
    {a d : I → Atom K Grade} {f : ∀ i, (x.rod m i).entry (a i) (d i)}
    {p : ∀ j, (y.rod n j).peg (a (b.base j))}
    {g : ∀ j, (y.rod n j).entry (a (b.base j)) (d (b.base j))}
    {f' : ∀ i, (x.rod m' i).entry (a i) (d i)}
    {g' : ∀ j, (y.rod n' j).entry (a (b.base j)) (d (b.base j))}
    (hs : (c.scope m n).Sail a d f p g)
    (hd : ∀ᶠ i in U.f, ∀ t, t ∉ (m i).tray.kit.tokens → (a i).g t = (d i).g t)
    (hl : ∀ᶠ i in U.f, ArrowEq (f i).arr (f' i).arr)
    (hr : ∀ᶠ j in V.f, ArrowEq (g j).arr (g' j).arr) :
    (c.scope m' n').Sail a d f' p g' := by
  filter_upwards [hc.coherent,h.accepts,hm,b.eventually_iff.mp hn,
    hs,hd,hl,b.eventually_iff.mp hr] with i ci hi hmi hni hsi hdi hli hri
  intro ok
  refine ci _ _ _ _ hi ok hmi hni _ _ _ _ _ _ _ hdi hli ?_ (hsi hi)
  filter_upwards [b.back i,hri] with j e hj
  subst i
  simpa using hj

end Calendar
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
