module

public import OAI.NumberTheory.Langlands.LatticeModifications.OZero.Sampler
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.River
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Domain

/-!
# Earnings through strict anchors and individual samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.OZero

open scoped Ac

open Filter Supply PressureRoots Emolument

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {I : Type} [GenericKit.{0}]
  {p : Nat.Primes} {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : Vox R p C} {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable (σ : Sampler D l y) (b : Bank) (U : UFrame I) (T : I → Terrain l y)
  (t : Terrain l y) (q : Gears) (A : Badges) (z : I → Badge → ℕ)
  (Ω : I → ℝ) (h : ∀ i, (T i).venue.Pose A.slots → ℝ) (d : I → Badge → ℝ)

/-- A price bound and long-duration condition. Window itself can vary
and needn't be bounded above. -/
def Reach : Prop :=
  ∃ H > (0 : ℝ), ∀ᶠ i in U.f, 0 < Ω i ∧
    (∀ P, h i P ≤ Ω i ∧ h i P ≤ H) ∧ Long (A.withZoom (z i)) (d i) H

/-- Prices invariant under reframing the pose. -/
def Reframable : Prop :=
  ∀ᶠ i in U.f, ∀ x u, Reframe x u → h i x = h i u

/-- Earnings are computed with actual samples through Ω.
`tight` asks to restrict to Tight anchors, with the same outcome.
Using `Offers` means an array uses a fixed finite union and a
fixed budget, with samples at common durations. -/
def earnings (tight : Bool) :
    Offers (rate U T q (fun i => A.withZoom (z i)))
      (fun i => Sb (win (Ω i) (D.parcel S (A.withZoom (z i))))) where
  Pose i := (T i).venue.Pose A.slots
  Region := {s : Finset (MSAnchor b t.venue A) // tight = true → ∀ a ∈ s, a.Tight}
  band s i := {x | ⟨i,x⟩ ∈ regions (Terrain.land T t z) s.val}
  offer i x := σ.sample (T i) (A.withZoom (z i)) x (d i) (Ω i) (h i x)


/-- Rectangle invariance. -/
def Stable : Prop :=
  ∀ᶠ i in U.f, ∀ (x u : (T i).venue.Pose A.slots), Reframe x u →
    D.rect (T i) (A.withZoom (z i)) x = D.rect (T i) (A.withZoom (z i)) u

omit [GenericKit] in
lemma bank_iff (n : ℕ) (i : I) (x : (T i).venue.Pose A.slots) :
    x ∈ bank b (T i) (A.withZoom (z i)) n ↔
      ⟨i,x⟩ ∈ b.tier (Terrain.land T t z) A n :=
  and_congr (Terrain.land_allows ..).symm Iff.rfl


variable {σ b U T t q A z Ω h d} {tight : Bool}

lemma earnings_close (hv : σ.Valid) (reach : Reach U T A z Ω h d)
    (hr : (Terrain.land T t z).Valid U A) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U.f, ∀ x ∈ bank b (T i) (A.withZoom (z i)) n,
      let w := A.withZoom (z i)
      let v := σ.sample (T i) w x (d i) (Ω i) (h i x)
      let r := needle D (T i) w x (Ω i) (h i x)
      gap v r ≤ ε * w.mass ∧ gap r v ≤ ε * w.mass := by
  obtain ⟨H,hH,dur⟩ := reach
  filter_upwards [dur, hv hr n (ε/H) (div_pos he hH)] with i ok comp x hx
  let w := A.withZoom (z i)
  have a : w.forget.slots ⊆ A.slots := by simp [w]
  have c := comp a x hx.1 _ _ _ ok.1 hH (ok.2.1 x).1 (ok.2.1 x).2 (d i) ok.2.2
  have bd : ε/H * w.mass * max (h i x) 0 ≤ ε * w.mass := calc
    _ ≤ ε/H * w.mass * H :=
      mul_le_mul_of_nonneg_left (max_le (ok.2.1 x).2 hH.le)
        (mul_nonneg (div_pos he hH).le w.mass_pos.le)
    _ = _ := by rw [mul_right_comm, div_mul_cancel₀ _ hH.ne']
  exact ⟨c.1.trans bd, c.2.trans bd⟩

lemma earnings_le (hv : σ.Valid) (reach : Reach U T A z Ω h d)
    (hr : (Terrain.land T t z).Valid U A)
    (anchors : Reanchors b (Terrain.land T t z) A U.f) :
    (earnings σ b U T t q A z Ω h d tight).Refines
      (bankBids b U D T q (fun i => A.withZoom (z i)) Ω h) := by
  intro s ε he
  obtain ⟨n, fit⟩ := anchors.fits s.val
  refine ⟨n, ?_⟩
  filter_upwards [earnings_close (b := b) hv reach hr n he] with i close x hx
  have mem : x ∈ bank b (T i) (A.withZoom (z i)) n :=
    (bank_iff b _ t ..).mpr (fit hx)
  exact ⟨x, mem, (close x mem).1⟩

lemma le_earnings (hv : σ.Valid) (reach : Reach U T A z Ω h d)
    (hr : (Terrain.land T t z).Valid U A)
    (anchors : Reanchors b (Terrain.land T t z) A U.f)
    (inv : Reframable U T A h) (stab : Stable (D := D) U T A z) :
    (bankBids b U D T q (fun i => A.withZoom (z i)) Ω h).Refines
      (earnings σ b U T t q A z Ω h d tight) := by
  intro n ε he
  obtain ⟨s,ts,cover⟩ := anchors.covers n
  obtain ⟨m,fit⟩ := anchors.fits s
  refine ⟨⟨s,fun _ => ts⟩, ?_⟩
  filter_upwards [earnings_close (b := b) hv reach hr m he, cover, inv, stab] with
    i close cover inv stab x hx
  obtain ⟨u,rm,mem⟩ := cover x ((bank_iff ..).mp hx)
  refine ⟨u,mem,?_⟩
  let w := A.withZoom (z i)
  have eq : needle D (T i) w x (Ω i) (h i x) = needle D (T i) w u (Ω i) (h i u) := by
    unfold needle
    rw [inv x u rm, stab x u rm]
  change gap (needle D (T i) w x (Ω i) (h i x)) _ ≤ _
  rw [eq]
  exact (close u ((bank_iff ..).mpr (fit mem))).2

/-- Thus the same envelope criterion through strict arrays
and the actual samples. -/
theorem earnings_iff (hv : σ.Valid) (reach : Reach U T A z Ω h d)
    (hr : (Terrain.land T t z).Valid U A)
    (anchors : Reanchors b (Terrain.land T t z) A U.f)
    (inv : Reframable U T A h) (stab : Stable (D := D) U T A z)
    {B} :
    (earnings σ b U T t q A z Ω h d tight).Envelope B ↔
      (bankBids b U D T q (fun i => A.withZoom (z i)) Ω h).Envelope B := by
  have eu := earnings_le (tight := tight) (q := q) hv reach hr anchors
  have ue := le_earnings (tight := tight) (q := q) hv reach hr anchors inv stab
  exact ⟨fun h => h.transport eu ue, fun h => h.transport ue eu⟩

end OAI.NumberTheory.Langlands.LatticeModifications.OZero
