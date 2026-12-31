module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterSpectrum
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.ShadeDefs

/-!
Germ annihilation protocol.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open scoped Ac

/-- Comparison for germ-annihilation with the narrower lamp. -/
def Lamp.FilteredBy {B : Bench} (p q : Lamp B) :=
  p.Compatible p.τ ∧
  ∀ {X Y} (f : B.Arr X Y), q.eye.map f = 0 →
    ∃ g : B.Arr X Y, p.eye.map f = p.eye.map g ≫ₐ p.τ.app _

variable {I D ι : Type} {M : Machine I} {a b : Batch M.N}

def MX.Fleck (f : MX M a b) (U : UFrame I) (q : Lamps M) :=
  ∀ᶠ i in U.f, ∀ k r s, (q i).eye.map ((f.val i k).at r s).arr = 0

/-- A passage kills matrix germs for the given narrow lamp on increasing widths
and same yaw. -/
def Passage.Filters (P : Passage M D) (st : Station I) (h : Heading D ι) (q : Lamps M) :=
  ∀ {x y} (f : MX M _ _),
    Lit st h x → Lit st h y →
    (∀ᶠ i in st.U.f, x.tag.year i ≤ y.tag.year i) →
    x.tag.yaw = y.tag.yaw → f.Fleck st.U q →
    P.pass true x y f

lemma Passage.Filters.kill {P : Passage M D} {st : Station I} {h : Heading D ι} {q : Lamps M}
    (l : P.Filters st h q) {R : Reader M D} (r : P.Reads R st h)
    (x y f) (hx : Lit st h x) (hy : Lit st h y)
    (k : ∀ᶠ i in st.U.f, x.tag.year i ≤ y.tag.year i)
    (d : x.tag.yaw = y.tag.yaw) (g : MX.Fleck f st.U q) :
    R.map x y f = 0 :=
  (r.kill hx hy (l f hx hy k d g)).2

/-- Germ-annihilation theorems. -/
class KrillLaw : Prop where
  shade : ∀ {B : Bench} {p q : Lamp B} {s : p.Shade q},
    s.Sound → p.FilteredBy q
  office {I D ι : Type} [AddCommGroup D] {M : Machine I} (o : Office M D)
    (e : Edict M D ι) (q : Lamps M) :
    0 ≤ e.st.pad → e.head.Valid e.st.F → e.guard = Guard.any M →
    o.Laws e → (∀ᶠ i in e.st.U.f, (o.lamp i).FilteredBy (q i)) →
    (o.lease e.st).Filters e.st e.head q

lemma KrillLaw.spectrum [KrillLaw] [AddCommGroup D] (b : Spectrum M D)
    {K : Type} (pick : K → M.Pick)
    (e : Edict M D ι) (q : Lamps M) (p : 0 ≤ e.st.pad) (v : e.head.Valid e.st.F)
    (g : e.guard = Guard.any M)
    (h : b.Laws pick e) (l : ∀ᶠ i in e.st.U.f, (b.lamp i).FilteredBy (q i)) :
    (b.lease pick e.st).Filters e.st e.head q := by
  intro x y f hx hy m n k t
  exact KrillLaw.office (b.pick (pick t)) e q p v g (h.pickLaws t) l f hx hy m n k

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
