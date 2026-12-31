module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ride.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.ProvinceBand
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Maker

/-!
# Welcoming the riders
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ride

open Filter Crystal

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p}
  {H : Fleet R p} {fit : l.Quake → Prop}
  (d : Ride H fit) {Z : Finset ℕ}

lemma friends : ∃ B, (∀ i, 0 < B i) ∧ d.r.Friends d.U ⊤ Z B (d.ok Z) := by
  let g (b : d.mask) := ‖d.r.s0.color b.val.col‖
  obtain ⟨r,h⟩ := (Set.finite_range g).bddAbove
  refine ⟨fun _ => max 1 r + 1, fun _ => by positivity, fun _ a => d.station.mono a.sub,
    fun _ a => a.slots, ?_⟩
  intro A a i _ f hf
  have hm : f ∈ d.mask := a.sub (Badges.mem_atSlot.mp hf.1).1
  exact ⟨(lt_of_le_of_lt (h (Set.mem_range_self (f := g) ⟨f,hm⟩))
    (lt_of_le_of_lt (le_max_right _ _) (lt_add_one _))), 0, rfl⟩

lemma thick : d.v.Thick :=
  ⟨1,one_pos,.of_forall fun i => (d.width i).ge⟩

variable [Serre.Available.{0}] {T : Tuning}
  {σ : Type} (L : Legend l d.y Z σ)

lemma license {tent} (f : Fleet.Issues.{0} H l tent T) :
    d.box.License ⊤ tent T := f d.r d.q d.v d.member d.thick ⊤

def Program : Prop :=
  (∃ A, d.ok Z A) → ∀ tent : BoxTent S,
    ∀ B : ℕ → ℝ, (∀ i, 0 < B i) →
      ∃ K : Set (S.Pegboard Z → ℝ), GoodCone K ∧ 1 ∈ wing K ∧
        L.O.Heats (d.ok Z) (L.width d.t)
          (fun q => d.box.Scores (tent.strip d.r d.U B K) 1 (d.still L) q (fun _ => True))

lemma welcome (f : Fleet.BoxLaw.{0} H T) (h : L.Honest)
    (e : ∀ A, d.ok Z A → d.Fare L A)
    (p : d.Program L) :
    d.Welcome L T where
  fare := e _
  gigs existsA y b hy := by
    obtain ⟨tent,a⟩ := f l
    obtain ⟨B,hb,g⟩ := d.friends (Z := Z)
    obtain ⟨_,gc,w,ps⟩ := p existsA tent B hb
    have eq : Fintype.card (S.Pegboard Z) = L.O.dim := by
      unfold FieldSetup.Pegboard
      rw [h.dim, Fintype.card_prod, Fintype.card_coe, ClockData.card_osc, Nat.mul_comm]
    rw [← eq]
    exact (d.license a).gig g gc w (h.sound.cue_sound hy) (fun _ => ⟨zero_le_one,le_rfl⟩)
      (ps y b hy)

end OAI.NumberTheory.Langlands.LatticeModifications.Ride
