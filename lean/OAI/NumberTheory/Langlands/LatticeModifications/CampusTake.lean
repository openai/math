module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Staves
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.WorkerSample

/-!
# Taking stock

A general purpose interface for repeatedly taking a set of workers,
possibly from multiple badges (which must share one microphone).
User-facing (hire recipes, film properties on coupons, etc.) the stock
is static in the relevant variables. No transporting across microphone
equalities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {K : LabelKit}

/-- The bill estimates the rank from above. -/
def Rates.Stock.bill {m : Micro} (w : Rates.Stock m) : ℝ :=
  m.tail ^ Fintype.card w.Leaf

namespace Rates.Stock
variable {m : Micro} (w : Rates.Stock m)
lemma bill_pos : 0 < w.bill := by unfold bill; positivity
positivity_by bill _ using bill_pos
end Rates.Stock

structure Take where
  badges : Badges
  workers : Reserve

namespace Take

variable (T : Take)

abbrev Leaf (m : Micro) : Type :=
  Σ b : T.badges, {j : m.Worker // T.workers b j.1 = true}

abbrev stock (x : Badge → Chip) (m : Micro) : Rates.Stock m where
  Leaf := T.Leaf m
  chip a := x a.1
  worker a := a.2

lemma card (x : Badge → Chip) (m : Micro) :
    Fintype.card (T.stock x m).Leaf ≤ T.badges.card * (m.trunc * 2) := by
  change Fintype.card (T.Leaf m) ≤ _
  unfold Leaf
  rw [Fintype.card_sigma]
  apply Finset.sum_le_card_nsmul _ _ (m.trunc * 2) ?_ |>.trans
  · simp
  · intro i _
    exact (Fintype.card_subtype_le _).trans (by simp)

variable {F : Type} [Field F] [NumberField F] {p : Nat.Primes} {S : FieldSetup F}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}

abbrev songs (x : Badge → Chip) (m : Micro) {Z} {v : Venue l y}
    (s : Schedule S.clock) (X : v.Pose Z)
    (slots : ∀ b ∈ T.badges, b.slot ∈ Z) :
    (T.stock x m).Songs S.chassis p :=
  fun a => X.songs s a.1 (slots _ a.1.2) m _

def Uniform (k : MicroLens) (m : Micro) : Prop :=
  ∀ b ∈ T.badges, k.micro b = m

/-- Splitting stock from P; Q is what is left. -/
structure Splits (A : Badges) (P Q : Reserve) : Prop where
  sub : T.badges ⊆ A
  either_iff : ∀ b ∈ A, ∀ j,
    P b j = true ↔ (b ∈ T.badges ∧ T.workers b j = true) ∨ Q b j = true
  exclusive : ∀ b ∈ T.badges, ∀ j, T.workers b j = true → Q b j ≠ true

section products

variable {M : Type*} [CommMonoid M]
variable (Y : Badge → (m : Micro) → m.Leaf → M)

def body (A : Badges) (k : MicroLens) (P : Reserve) : M :=
  ∏ b ∈ A, ∏ j ∈ (P.bits b).leaves (k.micro b), Y b _ j

def lot (m : Micro) : M :=
  ∏ a : T.Leaf m, Y a.1 m (some a.2)

lemma Splits.prod {T : Take} {A P Q} (sp : T.Splits A P Q)
    {k : MicroLens} {m} (u : T.Uniform k m) :
    body Y A k P = T.lot Y m * body Y A k Q := by
  let extra (b : Badge) :=
    ∏ j ∈ ((P.bits b).leaves (k.micro b) \ (Q.bits b).leaves (k.micro b)), Y b _ j
  have mem (b) (hb : b ∈ A) (j : (k.micro b).Worker) :
      some j ∈ (P.bits b).leaves _ \ (Q.bits b).leaves _ ↔
      b ∈ T.badges ∧ T.workers b j.1 = true := by
    simp only [Finset.mem_sdiff, TrimBits.worker, Reserve.bits]
    rw [sp.either_iff b hb]
    exact ⟨fun h => h.1.resolve_right h.2,
      fun h => ⟨.inl h, sp.exclusive b h.1 _ h.2⟩⟩
  have eq : T.lot Y m = ∏ b ∈ A, extra b := by
    rw [← Finset.prod_subset (f := extra) sp.sub]
    · rw [lot, Fintype.prod_sigma, ← Finset.prod_attach T.badges]
      apply Fintype.prod_congr
      intro b
      rw [← u b b.2]
      refine Finset.prod_bij (fun j _ => some j.val)
        (fun j _ => (mem b (sp.sub b.2) _).mpr ⟨b.2,j.2⟩)
        (fun _ _ _ _ h => Subtype.ext (Option.some.inj h)) ?_ (fun _ _ => rfl)
      rintro (_|j) hj
      · simp [Reserve.bits] at hj
      exact ⟨⟨j, ((mem b (sp.sub b.2) _).mp hj).2⟩,Finset.mem_univ _,rfl⟩
    · intro b hb hnot
      apply Finset.prod_eq_one
      rintro (_|j) hj
      · simp [Reserve.bits] at hj
      exact (hnot ((mem b hb _).mp hj).1).elim
  rw [eq, body, body, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro b hb
  symm
  apply Finset.prod_sdiff
  rintro (_|j)
  · simp [Reserve.bits]
  simp only [TrimBits.worker, Reserve.bits]
  exact fun hj => (sp.either_iff _ hb _).mpr (.inr hj)

end products

end Take
end OAI.NumberTheory.Langlands.LatticeModifications
