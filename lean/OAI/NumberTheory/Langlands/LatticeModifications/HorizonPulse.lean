module

public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Table.Clock
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Pomade.Window

/-!
# Finite criterion for a single clock

The ordinary-word saturation hypothesis used with this clock can be stated
as a finite accuracy test at a common zoom integer. This works even across
countably many different requests (e.g. palette expansions at rational
auxiliary parameters).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Legation.Table
open Supply Tender _root_.Filter

variable {α : Type}

/-- Finite list criterion: each job specifies a zoom condition; we must be
able to cash the listed jobs at one zoom, which can be arbitrarily large. -/
def Pulse (P : α → ℕ → Prop) : Prop :=
  ∀ (l : Finset α) (N : ℕ), ∃ k ≥ N, ∀ a ∈ l, P a k

variable {P : α → ℕ → Prop}

theorem Pulse.exists_clock [Countable α] (h : Pulse P) :
    ∃ θ, Fast θ ∧ ∀ a, ∀ᶠ k in θ.f, P a k := by
  obtain ⟨l, t⟩ := (atTop (α := Finset α)).exists_seq_tendsto
  choose k ge ok using (fun n => h (l n) n)
  let θ : UFrame ℕ := ⟨UFrame.omega.ultra.map k⟩
  have fast : Fast θ :=
    ⟨(tendsto_atTop_mono ge tendsto_id).mono_left UFrame.omega_le_atTop, k, le_rfl⟩
  refine ⟨θ, fast, fun a => ?_⟩
  change ∀ᶠ i in UFrame.omega.f, P a (k i)
  apply Eventually.filter_mono UFrame.omega_le_atTop
  filter_upwards [t.eventually (eventually_ge_atTop {a})] with i hm
  exact ok i a (Finset.singleton_subset_iff.mp hm)

variable {θ : UFrame ℕ}

theorem pulse (t : θ.f ≤ atTop) (h : ∀ a, ∀ᶠ k in θ.f, P a k) :
    Pulse P := by
  intro l N
  exact ((eventually_ge_atTop N).filter_mono t |>.and <|
    (eventually_all_finset l).mpr fun a _ => h a).exists

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {W : WireSys B.N} {D : Type}

def Cashable (x : D → Row S W) (A : Badges) (N k : ℕ) : Prop :=
  ∃ p, ∀ m < N, tariff x (lot A zoom k) m p

variable {x : D → Row S W} {A : Badges}

/-- From finite cash conditions at θ: can pay even on clocks aligned to θ. -/
theorem wins_of_cashable (t : θ.f ≤ atTop)
    (h : ∀ n, ∀ᶠ k in θ.f, Cashable x A n k) {I : Type} {U : UFrame I} {z}
    (p : (clock θ).permits U A z) :
    ∃ m, ∀ d, (x d).Wins U A z m := by
  obtain ⟨k, tk, e⟩ := p
  have pos : Query.Possible U.f (fun i => tariff x (lot A z i)) := by
    rw [show lot A z = lot A zoom ∘ k from funext fun i => Badges.withZoom_congr (e i)]
    exact fun n => tk.eventually (h n)
  exact ⟨_, fun d n => (pos.pass (tk.mono_right t) n).mono fun _ v => v d⟩

omit [GenericKit] [VelocityKit] in
theorem zoom_permit : (clock θ).permits θ A zoom := ⟨_, tendsto_id, fun _ _ _ => rfl⟩

theorem cashable_of_wins [Finite D] (h : ∃ m, ∀ d, (x d).Wins θ A zoom m) (n : ℕ) :
    ∀ᶠ k in θ.f, Cashable x A n k := by
  obtain ⟨m, g⟩ := h
  exact Query.Pass.possible (pass_wallet.mpr g) n

def Jobs (x : D → Row S W) (f : Face) (A : Badges) (n k : ℕ) : Prop :=
  Sample f A → Cashable x A n k

variable {f : Face}

theorem hydra_of_jobs (t : θ.f ≤ atTop) (h : ∀ A n, ∀ᶠ k in θ.f, Jobs x f A n k) :
    (clock θ).Hydra x f :=
  fun _ _ _ r q => wins_of_cashable t (fun n => (h _ n).mono fun _ v => v (sample r q)) q

theorem jobs_of_hydra [Finite D] (t : θ.f ≤ atTop) (h : (clock θ).Hydra x f)
    (A : Badges) (n : ℕ) : ∀ᶠ k in θ.f, Jobs x f A n k := by
  by_cases s : Sample f A
  · exact (cashable_of_wins (h _ _ _ (s.rate t) zoom_permit) n).mono fun _ v _ => v
  · exact .of_forall fun _ w => (s w).elim

end OAI.NumberTheory.Langlands.LatticeModifications.Legation.Table

/-!
# Ordinary-word budget for timetable and stamp assurance

A finite-list zoom criterion, accounting also for precisely
the ordinary expansion tests in Pomade's low criterion.

Set-up:
* ready lineup, palette X and unary f as in `Travel.Travel`;
* use f itself for the stamp tests;
* fix auxiliary colors and new columns in advance;
  assume sensor availability as in Pomade at these columns, and
  other eligibility (colors, etc.) as needed.

Accounting:
* assuming our criterion, a schedule based on just one zoom ultrafilter
  indeed supports both ordinary Ledger and Pomade hypotheses,
  **and** Rush decks are available;
* conversely, even postulating these ordinary budgets
  on some single free zoom ultrafilter (regardless of availability of
  Rush decks) would imply the criterion.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet.Pomade.Clock

open ArithmeticIntersections Arith Supply Wall Filigree Solo Legation Legation.Table _root_.Filter

variable {θ : UFrame ℕ}

abbrev window (T : Table) : Window := ⟨@T.permits⟩

/-- Which word expansions, in the single-zoom regime?
A is the starting word; C the expansion by a column c. -/
structure Extra (f : Face) (c : Col) (C : Badges) : Prop where
  sample : Sample (insert c f) C
  small : ∀ b ∈ C, b.exp < 1
  original : ∃ A, Sample f A ∧ A.slots = {c.1} ∧
    A ⊆ C ∧ C.face = insert c A.face ∧
    ∃ a ∈ A, ∀ b ∈ C, b ≠ a → a.chip.expo < b.chip.expo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  {R : Type}

abbrev pair (d d' : R) (b : Bool) : R := if b then d else d'

def Added (L : Lineup W R) (f : Face) (c : Col) (Z : Col → S.clock.Color)
    (C : Badges) (d d' : R) (n k : ℕ) : Prop :=
  Extra f c C → Cashable ((L.pack (insert c f) Z).row ∘ pair d d') C n k

variable {L : Lineup W R} {f : Face} {c : Col} {Z : Col → S.clock.Color}

theorem slow_of_added (t : θ.f ≤ atTop)
    (h : ∀ C d d' n, ∀ᶠ k in θ.f, Added L f c Z C d d' n k) :
    Slow L (window (clock θ)) f c Z := by
  intro I U A z q r slots _ C w r' small sub add same a ha fast adj d d'
  obtain ⟨k, tk, hz⟩ := q
  have hw (i b) : w i b = k i := by
    by_cases hb : b ∈ A
    · exact (same i b hb).symm.trans (hz i b hb)
    rw [adj i b hb]
    exact (same i a ha).symm.trans (hz i a ha)
  have p : (clock θ).permits U C w := ⟨k, tk, fun i b _ => hw i b⟩
  have extra : Extra f c C := by
    refine ⟨sample ⟨r', by simp [slots_extended slots add]⟩ p, small, A,
      sample ⟨r, by simp [slots]⟩ ⟨k, tk, hz⟩, slots, sub, add, a, ha, fun b hb ne => ?_⟩
    have x := fast.2 b hb ne
    have zm (b) : (fun i => (Terrain.lens (w i)).micro b) = zoomMicro ∘ k :=
      funext fun i => congrArg zoomMicro (hw i b)
    beta_reduce at x
    rw [zm a, zm b] at x
    exact (x.resolve_right (FasterMicro.not_self _ _)).2
  obtain ⟨m, g⟩ := wins_of_cashable t
    (fun n => (h C d d' n).mono fun _ v => v extra) p
  exact ⟨m, g true, g false⟩

theorem added_of_slow (t : θ.f ≤ atTop) (h : Slow L (window (clock θ)) f c Z)
    (C d d' n) : ∀ᶠ k in θ.f, Added L f c Z C d d' n k := by
  by_cases e : Extra f c C; swap
  · exact .of_forall fun _ w => (e w).elim
  obtain ⟨A, s, slots, sub, add, a, ha, fast⟩ := e.original
  obtain ⟨m, g, g'⟩ := h _ _ _ zoom_permit (s.rate t).toOn slots
    (fun _ b => e.small _ (sub b)) _ _ (e.sample.rate t).toOn e.small
    sub add (fun _ _ _ => rfl) a ha
    ⟨sub ha, fun b hb ne => FasterChip.same (fast b hb ne)⟩
    (fun _ _ _ => rfl) d d'
  have win (b) : ((L.pack (insert c f) Z).row ∘ pair d d') b |>.Wins θ C zoom m := by
    cases b
    · exact g'
    · exact g
  exact (cashable_of_wins ⟨m, win⟩ n).mono fun _ v _ => v

/-- For each slice, the added column to be used for expansion by each hue.
Fix the Seasoning and these columns in advance. -/
structure Infusion (L : Lineup W R) (h : Face) where
  s : Seasoning (L.a.order false)
  col : h.slots → Lift → Col
  atSlot (j u) : (col j u).1 = j
  new (j : h.slots) (u) : col j u ∉ slice h j

namespace Infusion

variable {h : Face} (i : Infusion L h) (X : Col → S.clock.Color)

abbrev hue (j : h.slots) (u : Lift) :=
  extend X (slice h j) (i.s.hue u)

def cost : Badges × ℕ × Option (↥h.slots × Lift × R × R) → ℕ → Prop
  | (A, n, none) => Jobs (L.pack h X).row h A n
  | (A, n, some (j, u, d, d')) => Added L (slice h j) (i.col j u) (i.hue X j u) A d d' n

/-- Any finitely many of our `cost` conditions can be met at a common zoom;
the zoom can be arbitrarily high. -/
def Budget := Pulse (i.cost X)

/-- Both timetable ordinary-word hypotheses for Travel. -/
structure Allows (T : Table) : Prop where
  hydra : T.Hydra (L.pack h X).row h
  slow (j u) : Slow L (window T) (slice h j.val) (i.col j u) (i.hue X j u)

variable {i X}

theorem Budget.exists_clock [Countable R] (b : i.Budget X) :
    ∃ θ, Fast θ ∧ i.Allows X (clock θ) := by
  obtain ⟨θ, t, f⟩ := Pulse.exists_clock b
  exact ⟨θ, t, hydra_of_jobs t.1 (fun A n => f (A, n, none)),
    fun j u => slow_of_added t.1 (fun C d d' n => f (C, n, some (j, u, d, d')))⟩

theorem Allows.budget [Finite R] (t : θ.f ≤ atTop) (a : i.Allows X (clock θ)) :
    i.Budget X := by
  apply pulse t
  rintro ⟨A, n, _ | ⟨j, u, d, d'⟩⟩
  · exact jobs_of_hydra t a.hydra A n
  · exact added_of_slow t (a.slow j u) A d d' n

theorem Allows.test {m : L.Seal} {e : Exhibit L m} {T : Table} (a : i.Allows X T)
    (colors : ∀ d : R, ∀ c ∈ h, S.clock.Strict (L.a.order false) (X c) ∧
      S.clock.Spread (Real.log (L.donor d).p) (X c))
    (sensors : ∀ j u (x : e.s.I → ℤ) y, y ∈ e.market →
      L.Light (insert (i.col j u) (slice h j)) (i.hue X j u) (e.point x) y) :
    Test e (window T) h X := by
  refine ⟨colors, i.s, fun j hj u => ?_⟩
  let l : h.slots := ⟨j, hj⟩
  exact ⟨_, i.atSlot l u, i.new l u, a.slow l u, sensors l u⟩

end Infusion
end OAI.NumberTheory.Langlands.LatticeModifications.Billet.Pomade.Clock
