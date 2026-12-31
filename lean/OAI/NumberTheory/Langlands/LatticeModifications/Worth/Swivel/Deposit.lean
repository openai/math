module

public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Mouth

/-!
# Deep inlet coverage

Even in the nonstationary case, we can deposit the full sticker
advance at exact-depth links. This uses tracking to hit the `here`
region with shortfall zero and then the ticketing argument, not
requiring anything uniform in depth as `n` varies.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel

open Campaign Filter Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I}
  {r : Station I l y} {A : Badges} {s : Spire l} {a : Airspace s}
  (h : Swivel r A a) {Ω : Set (Offset S.n F)} {k : Jordan (Offset.Haar S.n F S.b)}

variable {hΩ : Ω.Nonempty} {P : Dome (l.imprint hΩ) a.fan} {n : ℕ} {j : ℝ}
  {v : Viewport U} {E : Type*} [Lattice E] [Ranked E] [Lowers E] [OrderBot E]

lemma deposit [Roofs] (hk : ↑k ⊆ Ω) (lim : Venue.Limit U A.slots r.v r.v0)
    (one : ∀ i, v.width i = 1)
    {B : Surface (U.Sky (r.poses A)) E} (rich : B.Rich (r.Home U A))
    (b : a.Bright P n j 0) :
    B.Covers ((h.roll Ω k).bid B (a.post P n j 0))
      (r.inlet A v (r.Home U A) s.x s.y s.w (a.depth n) k)
      (fun _ => a.advance n j) := by
  rintro w ⟨hw,hx⟩
  refine h.covers_ticket
    (Registry.strikes_bid (rich.subset h.country) b.capped) hw ?_
  change ∀ᶠ d in w.f, d.2.Linked s.x s.y s.w (v.width d.1 * a.depth n) k at hx
  filter_upwards [hx,w.tendsto.eventually (h.eventually_here lim n)] with d hd u
  rw [one,one_mul] at hd
  obtain ⟨z,hz⟩ := h.linked_ticket hk hd
  refine ⟨z,hz,?_⟩
  obtain ⟨m,e⟩ := u _ _ hd
  unfold Airspace.post Sticker.atD
  rw [b.toCard.sticker_here _ _ _ m,e,sub_zero,map_zero,add_zero]
  exact le_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel
