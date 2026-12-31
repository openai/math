module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Turn

/-!
# Invariant inf and reading sweep prices
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {X : Sheet p} {P r : ℝ} {N : ℕ}
  {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}

/-- The prices of a scalar `u` on a domain of poses are recoverable by a
forecast. In the fine (width-independent) guarantee we can prescribe a
point where the recovery is sharp; elsewhere we only recover a lower bound.
The domain can cover a pose more than once.
-/
structure Recovery {D : Type} (pose : D → v.Pose Z) (u : D → ℝ)
    (rain : v.Pose Z → ℝ) (allowed : Set (v.Pose Z))
    (w : Arrays S Z) (H P ε : ℝ) (N : ℕ) (K : ℝ) : Prop where
  estimate {x} (hx : pose x ∈ allowed) : |u x - rain (pose x)| ≤ ε * H + K
  select (b) : pose b ∈ allowed →
    ∃ f : Forecast v Z rain allowed w H P ε N,
    ∀ (d : Camp v Z), d.Good P N → ∀ y,
      (d.pose y = pose b → f.bar d y ≤ u b + K) ∧
      (∀ x, pose x ∈ allowed → d.pose y = pose x → u x - K ≤ f.bar d y)

namespace Camp

variable {c : Camp v Z}

/-- A camp with a marking semi-action. -/
structure Wind (c : Camp v Z) where
  go : c.D → l.J → c.D
  comp (x j k) : go (go x k) j = go x (j * k)
  pose (x j) : c.pose (go x j) = (c.pose x).remark (fun _ => j)

namespace Wind

variable {rain : v.Pose Z → ℝ} {allowed : Set (v.Pose Z)}
  {w : Arrays S Z} {n n₀ : ℕ} {a : v.Pose Z} {H ε : ℝ}
  (f : Forecast v Z rain allowed w H P ε N)
  (cl : ClimateAt rain allowed ε n n₀ a)

variable (g : c.Wind)

/-- Shift-invariant potential as a possibly degenerate infimum over all
changes of marking. -/
def shade (x : c.D) :=
  ⨅ j, f.u c (g.go x j)

lemma shade_go (x k) : g.shade f (g.go x k) = g.shade f x := by
  simp only [shade,comp]
  exact (Equiv.mulRight k).iInf_comp (g := fun j => f.u c (g.go x j))

variable {V : ℝ} (good : c.Good P N) (bd : ∀ x, |cost w (c.volt x)| ≤ V)

include cl good bd

lemma u_estimate {x} (hx : c.pose x ∈ allowed) (j) :
    |f.u c (g.go x j) - rain (c.pose x)| ≤ ε * H + V := by
  have h := f.estimate (d := g.go x j) good (by rw [g.pose]; exact cl.remark hx _)
  rw [g.pose, cl.invariant] at h
  rw [abs_le]
  have b := bd (g.go x j)
  rw [abs_le] at b h
  constructor <;> linarith

lemma shade_le {x} (hx : c.pose x ∈ allowed) (j) :
    g.shade f x ≤ f.u c (g.go x j) := by
  refine ciInf_le ⟨rain (c.pose x) - (ε * H + V), ?_⟩ j
  rintro _ ⟨k,rfl⟩
  have h := (abs_le.mp (g.u_estimate f cl good bd hx k)).1
  dsimp; linarith

lemma estimate {x} (hx : c.pose x ∈ allowed) :
    |g.shade f x - rain (c.pose x)| ≤ ε * H + V := by
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le]
    exact le_ciInf fun j =>
      (le_sub_iff_add_le.mp (abs_le.mp (g.u_estimate f cl good bd hx j)).1)
  · exact (sub_le_sub (g.shade_le f cl good bd hx 1) le_rfl).trans
      (abs_le.mp (g.u_estimate f cl good bd hx 1)).2

omit cl good bd in
lemma approach (x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j, f.u c (g.go x j) ≤ g.shade f x + δ := by
  obtain ⟨j,hj⟩ := exists_lt_of_ciInf_lt
    (show g.shade f x < g.shade f x + δ from by linarith)
  exact ⟨j,hj.le⟩

lemma read_turn (hP : 0 ≤ P) (j) {d : Camp v Z} (hd : d.Good P N)
    {y} {x} (hx : c.pose x ∈ allowed) (he : d.pose y = c.pose x) :
    |(f.turn cl (fun _ => j)).bar d y - f.u c (g.go x j)| ≤ P + V := by
  let e := d.turn (fun _ => j)
  have eq : c.pose (g.go x j) = e.pose y := by
    rw [g.pose, ← he]
  have h := (f.compare good (hd.turn _) (by rw [g.pose]; exact cl.remark hx _) eq).trans
    (mul_le_of_le_one_left hP cl.error.2)
  change |_ - f.bar (d.turn _) y| ≤ P at h
  rw [Forecast.turn_bar]
  rw [abs_le] at h ⊢
  have b := abs_le.mp (bd (g.go x j))
  constructor <;> linarith

lemma recovery (hP : 0 ≤ P) {K : ℝ} (hK : P + V + 1 ≤ K) :
    Recovery c.pose (g.shade f) rain allowed w H P ε N K where
  estimate hx := (g.estimate f cl good bd hx).trans (by linarith)
  select b hb := by
    obtain ⟨j,hj⟩ := g.approach f b (show (0:ℝ) < 1 from zero_lt_one)
    refine ⟨f.turn cl (fun _ => j), fun d hd y => ⟨fun he => ?_, fun x hx he => ?_⟩⟩
    · have h := (abs_le.mp (g.read_turn f cl good bd hP j hd hb he)).2
      linarith
    · have h := (abs_le.mp (g.read_turn f cl good bd hP j hd hx he)).1
      have := g.shade_le f cl good bd hx j
      linarith

end Wind
end Camp

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
