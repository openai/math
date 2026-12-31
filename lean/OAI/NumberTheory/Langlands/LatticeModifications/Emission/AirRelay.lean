module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Wardrobe
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.PegWorks
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Relay

/-!
# Relay under horizontal expansion
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply _root_.CategoryTheory DG PIT Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {R : Wardrobe x} {S' : Wardrobe y}
variable {F G : Face}
variable {m m' : S.Records} {n n' : T.Records}

@[instance_reducible]
def widerCore (v : R.Includes U F m G m') :
    Graph.Map (x.lot U F m).core.graph (R.out.lot U G m').core.graph where
  obj a := ⟨a.val,v.grown a.property⟩
  map {a b} e := ⟨_,v.legal a.property b.property e.legal⟩

theorem widerPure (v : R.Includes U F m G m')
    (a : (x.lot U F m).core.V) (p : (x.lot U F m).Peg a.val)
    (legal : (x.lot U F m).hedge.Legal ((x.lot U F m).pure p)) :
    ∃ p' : (R.out.lot U G m').Peg a.val,
      (R.out.lot U G m').pure p' =
        ((widerCore v).map (i := a) (j := a) ⟨_,legal⟩).shoot ∧
      ∀ᶠ i in U.f, p i = p' i := by
  apply (R.out.lot U G m').purify p
  filter_upwards [v.covers] with i h
  symm
  exact (Car.Twin.ofEq (x i).bench.A (x := ((x.lot U F m).rod i).atom (a.val.atom i))
    (y := ((x.lot U F m).rod i).atom (a.val.atom i)) h rfl (p i)).clone_eq

theorem widerTwin (v : R.Includes U F m G m')
    (a c : (x.lot U F m).core.V) (e : (x.lot U F m).core.edge a c) :
    ∀ᶠ i in U.f, ArrowEq (e.shoot.val i).arr
      (((widerCore v).map e).shoot.val i).arr :=
  (v.twin a.property c.property e.shoot).mono fun _ h => h.arr

theorem outsideCore (a c : (x.lot U F m).core.V) :
    ∀ᶠ i in U.f, ∀ t, t ∉ (m i).tray.kit.tokens →
      (a.val.atom i).g t = (c.val.atom i).g t := by
  filter_upwards [a.property.usage.valid,c.property.usage.valid] with i h j
  exact fun t e => (Housed.deg h t e).trans (Housed.deg j t e).symm

theorem Calendar.Match.relay {c : Calendar x b y}
    (h : c.Match m n) (hc : c.Stable)
    (u : R.Includes U F m G m')
    (v : S'.Includes V F n G n')
    (hm : ∀ᶠ i in U.f, (m' i).Enlarges (m i))
    (hn : ∀ᶠ j in V.f, (n' j).Enlarges (n j))
    (ad : (c.projector F m n).Admits)
    (ad' : (R.change S' c G m' n').Admits) :
    Projector.Relay ad ad' (widerCore u) (widerCore v) where
  obj _ := rfl
  arrow i j w := by
    obtain ⟨s⟩ := ad.sale i j w
    obtain ⟨p,e,g⟩ := widerPure v (ad.image i) s.peg s.legal
    refine ⟨s,⟨p,?_,(widerCore v).map (i := ad.image i) (j := ad.image j) s.num,?_⟩,
      heq_of_eq (hedge_arrow_ext e.symm),.refl _⟩
    · exact e.symm ▸ ((widerCore v).map (i := ad.image i) (j := ad.image i) s.den).legal
    · apply h.sail hc hm hn _ (outsideCore i j)
        (widerTwin u i j w) (widerTwin v (ad.image i) (ad.image j) s.num)
      exact s.sail.congr (Eventually.of_forall fun _ => rfl) g
        (Eventually.of_forall fun _ => rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
