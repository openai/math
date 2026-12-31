module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PairYears

/-!
# Alignment across widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open PIT Supply Filter _root_.CategoryTheory DG
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
    {S : Theme I} {T : Theme J}
    [Serre.Available.{0}]

/-- Wider sales give narrower sales by using the very same numerator and
denominator arrows (the eyes change, but the rods' entries do not). -/
def Coinage.Downs {R : Script} (x : Year K R) (p : Lamp x.bench)
    (Q : PairYears K T) (k : Coinage x V Q.yr) (l : Coinage { x with lamp := p } V Q.wide) :
    Prop :=
  ∀ (m : R.Record) (n : T.Records) (hk : k.accepts m n) (hl : l.accepts m n),
    m.Sound → (∀ᶠ j in V.f, (n j).Sound ∧ (n j).tray = m.tray) →
    ∀ c d f r g,
      (∀ t, t ∉ m.tray.kit.tokens → c.g t = d.g t) →
      (l.foot m n hl).Sail c d f r g → (k.foot m n hk).Sail c d f r g

namespace PairYears

variable (P : PairYears K S) (Q : PairYears K T) {b : U.Branch V}

def Downs (k : Calendar P.yr b Q.yr) (l : Calendar P.wide b Q.wide) : Prop :=
  ∀ᶠ i in U.f, Coinage.Downs (P.yr i) (P.lamp i) Q (k.day i) (l.day i)

structure Aligned (k : Shift P.yr b Q.yr) (l : Shift P.wide b Q.wide) : Prop where
  links {m n} : l.Links m n → k.Links m n
  downs : P.Downs Q k.calendar l.calendar

variable {P Q}

lemma Downs.sail
    {k : Calendar P.yr b Q.yr} {l : Calendar P.wide b Q.wide}
    (h : P.Downs Q k l)
    {m : S.Records} {n : T.Records}
    (a : l.Match m n)
    (hm : ∀ᶠ i in U.f, (m i).Sound)
    (hn : ∀ᶠ j in V.f, (n j).Sound)
    {c d : I → Atom K Grade} {f p g}
    (tokens : ∀ᶠ i in U.f, ∀ t, t ∉ (m i).tray.kit.tokens → (c i).g t = (d i).g t)
    (e : (l.scope m n).Sail c d f p g) :
    (k.scope m n).Sail c d f p g := by
  filter_upwards [h, a.accepts, hm, b.eventually_iff.mp hn, b.eventually_iff.mp a.tray, tokens, e]
    with i hi hl mi ni ti tok ee
  intro hk
  refine hi (m i) n hk hl mi ?_ _ _ _ _ _ tok (ee hl)
  filter_upwards [ni, ti, b.back i] with j nj tj bj
  exact ⟨nj, by rw [tj,bj]⟩

end PairYears

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
