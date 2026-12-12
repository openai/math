module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Outputs
public import OAI.NumberTheory.Transcendence.MixedTate.MT.NMT
public import OAI.NumberTheory.Transcendence.MixedTate.MT.IsMixedTate
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Hodge
public import OAI.NumberTheory.Transcendence.MixedTate.OneField
public import OAI.NumberTheory.Transcendence.Exponential.Plus.Conclusions
public import OAI.NumberTheory.Transcendence.Groups.RSys.Adjoin
public import OAI.NumberTheory.Transcendence.Fields.Core

/-!
# Joint systems with modular extensions

We work in frames. In paper four the category `𝓜⁺` used in the
character obstruction theorem is a category of Nori motives. We
therefore give both:

* `NPlus`, in Nori systems, given a family of lifted packets.
* `Plus`, in archimedean (Hodge-comparison) systems.

These are **predicates** for tensor generation. Group and torsor
are concretely those of any object as a system (take the sum of
generators when discussing a finite tensor category).

We always allow a partial choice of packets; this covers, in
particular, the full choices considered in the paper.
See `Two` for corroboration including:

* Modeling mixed Tate, 1-motives, Nori systems; their Betti
  and de Rham functors, periods.
* Calibrated modular extensions: existence, coverage by our
  packets, normalization and independence of choices.

In addition we want that `Plus` gives exactly `NPlus` via
archimedean realization (full on Hodge restriction). The comparator
statement `PlusIdentification` specifies this.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open Groups

namespace MixedTate

open RSys Modular

/-- Joint 1-motivic and mixed Tate systems. -/
abbrev Old : Pred qbar HT := Pred.Generate (IsOneMotivic ⊔ IsMixedTate)

/-- With modular packets. -/
abbrev Plus (c : Choice) : Pred qbar HT := Old.Adjoin fun i => (c.pkt i).E

/-- Jointly, in Nori systems. -/
abbrev NOld : Pred qbar (Gauge qbarMap) := Pred.Generate (NOne ⊔ NMT)

/-- With modular extensions, in Nori systems. -/
abbrev NPlus {c : Choice} (L : c.Lift) : Pred qbar (Gauge qbarMap) :=
  NOld.Adjoin fun i => (L.pkt i).E

lemma Old.tensorClosed : Old.TensorClosed := Pred.tensorClosed_generate _

lemma Old.one : IsOneMotivic ≤ Old := fun _ _ _ _ h => .of (.inl h)

lemma Old.tate : IsMixedTate ≤ Old := fun _ _ _ _ h => .of (.inr h)

lemma Plus.tensorClosed (c : Choice) : (Plus c).TensorClosed := Pred.tensorClosed_generate _

lemma Plus.old (c : Choice) : Old ≤ Plus c := Old.le_adjoin _

lemma Plus.packet (c : Choice) (i) : Plus c (c.pkt i).E := Old.adjoin_mem _ i

lemma NOld.tensorClosed : NOld.TensorClosed := Pred.tensorClosed_generate _

lemma NOld.one : NOne ≤ NOld := fun _ _ _ _ h => .of (.inl h)

lemma NOld.tate : NMT ≤ NOld := fun _ _ _ _ h => .of (.inr h)

variable {c : Choice}

lemma NPlus.tensorClosed (L : c.Lift) : (NPlus L).TensorClosed := Pred.tensorClosed_generate _

lemma NPlus.old (L : c.Lift) : NOld ≤ NPlus L := NOld.le_adjoin _

lemma NPlus.packet (L : c.Lift) (i) : NPlus L (L.pkt i).E := NOld.adjoin_mem _ i

end MixedTate

namespace Exponential

open MixedTate Modular

/-- Geometricity and period field identification for Plus;
also independence of the predicate itself from the choices made
(at the archimedean level). -/
class PlusFacts : Prop where
  geometric {c : Choice} (h : c.Good) : Plus c ≤ MumfordTate.HGeometric
  field {c : Choice} (h : c.Good) :
    (Plus c).periodField =
      (F1 ⊔ IsMixedTate.periodField).adjoinSet (Set.range c.coords)
  curves {c : Choice} (h : c.Good) : (Plus c).periodField ≤ Curves.periodField
  compare {c c' : Choice} (h : c.Good) (h' : c'.Good) (s : c.S ⊆ c'.S) : Plus c ≤ Plus c'
  base : Old.periodField ≤ baseField
  module_one {O : Orbit} {m : ℕ} {p : Packet O m} (h : p.Good) : IsOneMotivic p.V

/-- The character obstruction in Plus systems. -/
class PlusCharacter : Prop where
  main {c : Choice} (h : c.Good) {n : Type} [DecidableEq n] [Fintype n]
      {X : HSys n} :
    Plus c X → CharacterConclusion X.group X.P

/-- The cofinality assertion in Plus: in fact each object itself
admits a loop presentation with residual independence. -/
class PlusLoops : Prop where
  main {c : Choice} (h : c.Good) {n : Type} [DecidableEq n] [Fintype n]
      {X : HSys n} :
    Plus c X → LoopConclusion X.group X.P

/-- Joint and Plus systems: agreement on Nori and archimedean sides.

The choice is held fixed in this statement. Thus while choices
might a priori give different subcategories of Nori motives,
their archimedean realization is always full (condition on
groups; see RSys), with image exactly Plus.
-/
class PlusIdentification : Prop where
  exists_lift {c : Choice} : c.Good ↔ Nonempty c.Lift
  exists_full : ∃ c : Choice, c.Full ∧ c.Good
  old_motives : NOld ≤ IsNoriSys
  old_full : NOld.FullOn qbarHodgeGauge
  old_image : NOld.image qbarHodgeGauge = Old
  motives {c : Choice} (L : c.Lift) : NPlus L ≤ IsNoriSys
  full {c : Choice} (L : c.Lift) : (NPlus L).FullOn qbarHodgeGauge
  image {c : Choice} (L : c.Lift) : (NPlus L).image qbarHodgeGauge = Plus c

/-- Comparison field spelled out at Nori level. -/
def PlusField : Prop :=
  ∀ {c : Choice} (L : c.Lift),
    (NPlus L).periodField =
      (F1 ⊔ IsMixedTate.periodField).adjoinSet (Set.range c.coords)

/-- Paper four thm:main, for actual Nori systems as in §3. -/
def MotivicCharacter : Prop :=
  ∀ {c : Choice} (L : c.Lift) {n : Type} [DecidableEq n] [Fintype n]
    (X : NSys n), NPlus L X → CharacterConclusion X.group X.P

/-- Paper four prop:cofinal (stronger), together with connectedness
in MotivicCharacter. -/
def MotivicLoops : Prop :=
  ∀ {c : Choice} (L : c.Lift) {n : Type} [DecidableEq n] [Fintype n]
    (X : NSys n), NPlus L X → LoopConclusion X.group X.P

end Exponential

end OAI.NumberTheory.Transcendence
