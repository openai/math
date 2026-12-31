module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Chain

/-!
# Specializations composing

The criterion has two parts:
* the solution reels carry through the triangle;
* whenever matching records on the three sides, `Foot.Chains`
  (fraction compatibility) holds.

The low test is per starting year. Thus this implies composition of
`Links` between shifts and chaining on the global scopes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J L : Type}
variable {U : UFrame I} {V : UFrame J} {W : UFrame L}
variable [Serre.Available.{0}]

variable {S : Theme I} {T : Theme J} {R : Theme L}
variable {b : U.Branch V} {c : V.Branch W}
variable {x : Years K S} {y : Years K T} {z : Years K R}

/-- Yearwise compatibility: through a family of second-stage coils. -/
structure Coil.Chains {D : UFrame J} {A : Script} {x : Year K A}
    (k : Coil x D y) (g : Shift y c z) (l : Coil x (c.after D) z) : Prop where
  reel (w a d e) : k.reel.rel w a d → (∀ᶠ j in D.f, (g.coil j).reel.rel w (d j) e) →
    l.reel.rel w a e
  foot (m : A.Record) (n : T.Records) (o : R.Records) (h h') :
    (k.day.foot m n h).Chains (g.calendar.scope n o) (l.day.foot m o h')

namespace Shift

def Chains (f : Shift x b y) (g : Shift y c z) (k : Shift x (b.trans c) z) : Prop :=
  ∀ᶠ i in U.f, (f.coil i).Chains g (k.coil i)

variable {f : Shift x b y} {g : Shift y c z} {k : Shift x (b.trans c) z}
variable {m : S.Records} {n : T.Records} {o : R.Records}

theorem Chains.links (h : f.Chains g k) (s : f.Links m n) (t : g.Links n o) :
    k.Links m o where
  tray := by
    filter_upwards [t.tray,c.tendsto.eventually s.tray] with _ e₁ e₂
    exact e₁.trans e₂
  reel := by
    filter_upwards [h,s.reel,b.eventually_iff.mp s.tray,b.eventually_iff.mp t.reel]
      with i hi fi eq gi w hw
    refine hi.reel _ _ _ _ (fi w hw) ?_
    filter_upwards [eq,gi,b.back i] with j ej gj bj
    exact gj w (by rwa [ej,bj])

theorem Chains.scope (h : f.Chains g k)
    (s : f.calendar.Match m n) (t : g.calendar.Match n o) :
    (f.calendar.scope m n).Chains (g.calendar.scope n o) (k.calendar.scope m o) :=
  Scope.chains_of_fiber s.accepts t.accepts (h.mono fun i hi => hi.foot (m i) n o)

end Shift
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
