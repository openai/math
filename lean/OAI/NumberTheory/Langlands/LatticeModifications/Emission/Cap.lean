module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Glimpse.Last
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Stripe.Sweep
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Fires
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome

/-!
# Visibility comparison for the send-off
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply Travel _root_.CategoryTheory Lab Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
variable {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
variable {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m : S.Records} {c : Seal.Mode}


variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}

lemma Years.Choir.kit {π : (W.bind Z).Reindex U} (g : x.Choir π p s F m)
    (l : (bareDepot K c).Law) :
    Venue.Crew W ((bareDepot K c).crowd x π F m).A :=
  ⟨g.ci,inferInstance,_,g.rows.mono fun _ h => l.base.bench h⟩

namespace Glimpse

variable [DayLaw] {π : (W.bind Z).Reindex V}
variable (h : Glimpse F G) (l : (bareDepot K c).Law)

include h l

lemma batch {n} (a : y.Choir π q s F n) (b : y.Choir π q s G n) :
    Scene.Batch W (fun i => (y.pull (π.piece i)).scene (Z i) F (n.pull (π.piece i))) c
      ((bareDepot K c).crowd y π G n).A (F.route G)
      (fun i => ((y.pull (π.piece i)).fringe (Z i) c F G (n.pull (π.piece i))).cast) where
  source := a.kit l
  target := b.kit l
  safe := (h.ready a.full b.full c).license.safe
  ready := (a.rows.and b.rows).mono fun _ w => (h.ready w.1 w.2 c).source
  sold := ⟨1,(a.rows.and b.rows).mono fun _ w => (h.sale w.1 w.2 c).soldAt⟩

variable [Theme.GrowLaw] [CableKit] [Price.InitialAPI] [BookLaw] [SealLaw]

theorem sendOff (t : Tells K c)
    {B : T.Patch} {M : Face} {i : S.Pad U} {j : T.Pad V} {r : ℝ}
    (ne : F.Nonempty)
    (a : k.Fires p q s B π F M i j r)
    (b : k.Fires p q s B π G M i j r)
    (ad : (x.stage U).Admits c F G i.data)
    {v} (pay : Venue.Purse W ((bareDepot K c).crowd y π G j.data).A
      (F.route G (orth F).base) v)
    {z} (rows : ∀ᶠ o in W.f,
      let u := (y.pull (π.piece o)).fringe (Z o) c F G (j.data.pull (π.piece o))
      u.scene.Tender c u.v (F.route G) u.cast (v o) (z o)) :
    let D := bareDepot K c
    (D.enter U x F G i.data).pull ((D.sendOff k B π G M i j).pull
      (Venue.pool W (D.crowd y π G j.data).A v)) =
      (D.sendOff k B π F M i j).pull (Venue.pool W (D.crowd y π F j.data).A z) :=
  Scene.Stripe.sweep (h.dispatch l t ne a.delivers b.delivers)
    (Theme.Show.Admission.points ⟨h.sale a.delivers.src b.delivers.src c, ad⟩)
    (h.batch l a.choir b.choir) (l.scanRules.passport a.choir)
    (l.scanRules.passport b.choir) (t.scan h a.choir b.choir) pay rows

end Glimpse
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
