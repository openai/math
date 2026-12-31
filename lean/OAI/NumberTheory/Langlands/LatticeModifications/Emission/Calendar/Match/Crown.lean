module

public import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern

/-!
# Bare daywheel pairing through Calendar
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Emission
open Supply PIT Filter

variable {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V}
variable {K : Ac.{0}} [Tensor K] {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {p : x.Buttons} {q : y.Buttons}
variable [Serre.Available.{0}]
variable {m : S.Records} {n : T.Records} {A F : Face} {s : ℕ → ℕ}

namespace Calendar.Match

variable {c : Calendar x b y} {d : Deck U} {e : Deck V}
variable (h : c.Match m n) (st : c.Stable)
    (rp : ∀ᶠ i in U.f, (c.day i).Replicates (p i) q)
    (ay : y.Age V q s e F n)

include h rp ay

private theorem carries (P : Blueprint) :
    c.Carries m n F P (fun i _ => p i (m i)) (fun j _ => q j (n j)) := by
  filter_upwards [rp,b.eventually_iff.mp h.tray,b.eventually_iff.mp ay.sound,
    b.eventually_iff.mp ay.stocks] with i u tray sound stocks
  intro g k _ B chip v cv
  obtain ⟨w,r,f⟩ := u (m i) n g B chip.legal v cv.2.2
  refine ⟨w,r,?_⟩
  filter_upwards [f,tray,sound,stocks,b.back i] with j f t so x e
  exact ⟨x.rank _ so B (by rw [t,e];exact chip.legal) _ f,trivial,f⟩

include st

theorem floatwheel [PairMintLaw] (ax : x.Age U p s d F m)
    {σ : Type} [Finite σ] {L : Daylot σ} (inc : L.Ok F s) :
    ∃ (l : x.Floatwheel p m L) (r : y.Floatwheel q n L),
      l.Ready U F ∧ r.Ready V F ∧
        ∀ᶠ i in U.f, ∀ hit, Atlas.Matched ((c.day i).foot (m i) n hit).grade
          (l.atlas.frame i ()) (fun j => r.atlas.frame j ()) := by
  let P (a : σ) := (x.spokes p m L a).blueprint
  exact h.pair st (P := P)
    (o := (x.edict m U F).toOrders) (f := bareHead F)
    (o' := (y.edict n V F).toOrders) (f' := bareHead F)
    (u := fun _ i _ => p i (m i)) (v := fun _ j _ => q j (n j))
    (ax.works inc) (ay.works inc).backs (fun a => carries h rp ay (P a)) ax.basic

/-- Ready wheels on both sides with matched atlas frames.
The source wheel here need not be canonical. -/
theorem daywheel [PairMintLaw] (ax : x.Age U p s d F m) (inc : A ⊆ F) :
    ∃ (l : x.Daywheel p s m A) (r : y.Daywheel q s n A),
      l.Ready U F ∧ r.Ready V F ∧
        ∀ᶠ i in U.f, ∀ hit, Atlas.Matched ((c.day i).foot (m i) n hit).grade
          (l.atlas.frame i ()) (fun j => r.atlas.frame j ()) :=
  floatwheel h st rp ay ax (Face.daylot_ok inc)

end Calendar.Match
end Emission

end OAI.NumberTheory.Langlands.LatticeModifications
