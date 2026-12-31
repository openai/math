module

public import OAI.NumberTheory.Langlands.Search.Spark
public import OAI.NumberTheory.Langlands.Search.Bridge
public import OAI.NumberTheory.Langlands.Search.Compartment

/-!
# Igniting search payments by prism coincidences

Single-place criterion. Coincidence with any requested accuracy suffices,
so units conversion in the error tolerance has no effect on payment bands.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Search

variable {L X : Type} [CompleteLattice L] [Ranked L]
  [Lattice X] [Ranked X] [BT X] {o : X}

/-- Payment condition at one primer (place), in original, pre-lift units. -/
def Heat (P : Prism L o) (α err : ℝ) (f g : Score L) : Prop :=
  f.Bounded ∧ g.Bounded ∧ 0 < α ∧
    d₂ (P.send (f.scale α)) (P.send (g.scale α)) ≤ α * err

class HeatResults : Prop where
  paid {L X : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    [Lattice X] [Ranked X] [BT X] [RankCC X] {o : X}
    {S Y : Type} [CompleteLattice S] [Ranked S] [CutOK S]
    [Lattice Y] [Ranked Y] [BT Y] [RankCC Y] [MetricSpace Y] [BTMetric Y] [CompleteSpace Y] {p : Y}
    {P : Prism L o} {Q : Prism S p} {D : Degree L} {E : Degree S}
    {H : Score L → Score S} {T : X → Y} {Λ n α err : ℝ} {f g} :
    LocalCompartment Λ D E H n P Q T →
    Heat P α ((Real.sqrt (den L) * Λ) * err) f g →
    PaidBy (prismBonus Q) α err (H f) (H g)

variable {V S : Type} [CompleteLattice S] [Ranked S]
  {H : Score L → Score S} {h : S → EReal} {n : V → ℝ} {bonus : V → ℝ → ℝ → S → S → ℝ}

omit [Ranked L] in
lemma WithBonus.spark (hb : WithBonus h n bonus) (hn : ∀ v, 0 ≤ n v) :
    Spark H h n (fun v α e f g => PaidBy (bonus v) α e (H f) (H g)) := by
  intro B err pred hB
  choose f g hp using fun i : B.s => (hB i i.property).2
  have ht : B.total n = ∑ i : B.s, n i * B.α i := by
    rw [Batch.total, ← Finset.sum_attach, Finset.attach_eq_univ]
  exact hb.canPay B.s (fun i => B.α i) f g (fun _ => hn _) (fun i => (hB i i.property).1) ht.le
    (fun i => (hp i).2) (fun i => (hp i).1)

end OAI.NumberTheory.Langlands.Search
end

/-!
# Pitches for many labels

Primes for sending label g are reserved exclusively for g. A whole row
of reserve tests can be paid from one bill as long as, at each label,
their left endpoints have spacing at least the width of the bill window.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Search

open Real

variable {L S G : Type} [CompleteLattice L] [CompleteLattice S] [Ranked S]
  (H : Score L → Score S) (h : S → EReal)

/-- All-to-one transfer criterion. `w` is per-label mass. -/
structure Broadcast (w : ℝ) (old : G → ℝ → Score L) (out : ℝ → Score L) : Prop where
  pitch (g : G) (z : ℝ) : Pitch H h w (old g z) (fun t f => f = out t)
  many {ι : Type} [Fintype ι] (g : ι → G) (z : ι → ℝ) {b : ℝ}
    (hgap : ∀ i j, i ≠ j → g i = g j → b ≤ |z i - z j|) {R : Finset (Score L)}
    (hR : ∀ i, old (g i) (z i) ∈ R) :
    MassPitch H h (Fintype.card ι * w) b R (fun t f => f = out t)

variable {H h} {w : ℝ} {old : G → ℝ → Score L} {out : ℝ → Score L}
  {V : Type} {n : V → ℝ} {P : V → ℝ → ℝ → Score L → Score L → Prop}

lemma Spark.broadcast (hP : Spark H h n P) (A : G → Set V)
    (hA : ∀ g k v, v ∈ A g → v ∈ A k → g = k) (time : V → ℝ)
    (hf : ∀ g z err, 0 < err → ∀ a b, a ≤ b →
      Fuel n (w * (exp b - exp a)) (fun X v α =>
        v ∈ A g ∧ z + time v - X ∈ Set.Ico a b ∧
        P v α err (old g z) (out (z + time v)) ∧
        P v α err (out (z + time v)) (old g z))) :
    Broadcast H h w old out := by
  constructor
  · intro g z
    apply hP.pitch_fuel (fun v => z + time v)
    intro err he a b hab
    exact (hf g z err he a b hab).mono
      (fun _ _ _ hv => ⟨hv.2.1, _, rfl, hv.2.2⟩)
  · intro ι fin g z b hgap R hR
    apply hP.massPitch
    intro err he l r hl hb
    have h1 := Fuel.sum (fun i => hf (g i) (z i) _ he _ _ hl) (by
      rintro i j X v _ _ ⟨hi,⟨hi1,hi2⟩,_⟩ ⟨hj,⟨hj1,hj2⟩,_⟩
      by_contra hn
      exact (hgap i j hn (hA _ _ _ hi hj)).not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩))
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at h1
    apply h1.mono
    rintro X v _ ⟨i, _, hv, hp, _⟩
    exact ⟨_, _, hp, hR i, _, hv, by rw [add_sub_cancel]⟩

end OAI.NumberTheory.Langlands.Search
