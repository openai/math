module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.FixedRecentering

/-!
# Doubling closure for geometry and calibrated tests

*Arithmetic estimates* & *p-adic Schanuel*. Uniform persistence at all higher dyadic levels.
Reuse tick calculus (MetricCompletion.Seed etc.) and page declarations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.DoubleCast

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel
open scoped Alphabet

section

open Function

variable {α β : Type*} {f : α → α} {g : β → β}
  {l : Filter α} {P : α → Prop}

/-- Enlarge a filter by iterating `f`, so eventually all further iterates are good. -/
def roll (f : α → α) (l : Filter α) : Filter α :=
  (l.curry (⊤ : Filter ℕ)).map fun i => f^[i.2] i.1

lemma eventually_roll :
    (∀ᶠ x in roll f l, P x) ↔ ∀ᶠ x in l, ∀ k : ℕ, P (f^[k] x) := by
  simp only [roll, eventually_map, eventually_curry_iff, eventually_top]

lemma le_roll : l ≤ roll f l := by
  rw [le_def]
  intro s h
  change ∀ᶠ x in _, x ∈ s at h ⊢
  exact (eventually_roll.mp h).mono fun _ a => a 0

lemma persist (h : ∀ᶠ x in roll f l, P x) :
    ∀ᶠ x in roll f l, ∀ k : ℕ, P (f^[k] x) := by
  rw [eventually_roll] at *
  exact h.mono fun _ a j k => iterate_add_apply f k j _ ▸ a (k+j)

lemma roll_induction (start : ∀ᶠ x in l, P x)
    (step : ∀ᶠ x in roll f l, P x → P (f x)) :
    ∀ᶠ x in roll f l, P x := by
  rw [eventually_roll] at step ⊢
  filter_upwards [start, step] with x h ih
  intro k
  induction k with
  | zero => exact h
  | succ k hk => rw [iterate_succ_apply']; exact ih k hk

lemma roll_tendsto {u : α → β} {b : Filter β} (start : Tendsto u l b)
    (step : ∀ᶠ x in roll f l, u (f x) = u x) :
    Tendsto u (roll f l) b := by
  apply tendsto_def.2
  intro s hs
  change ∀ᶠ x in _, u x ∈ s
  apply roll_induction (start.eventually_mem hs)
  exact step.mono fun x h hx => h.symm ▸ hx

lemma map_roll {u : α → β} (h : Semiconj u f g) :
    (roll f l).map u = roll g (l.map u) := by
  refine Filter.ext fun s => ?_
  change (∀ᶠ x in _, x ∈ s) ↔ (∀ᶠ x in _, x ∈ s)
  rw [eventually_map, eventually_roll, eventually_roll, eventually_map]
  apply iff_of_eq
  congr 1
  funext x
  exact propext (forall_congr' fun k => by rw [h.iterate_right k x])

end

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] {F : ThermalInput} [F.Policy]
  {X : Type} [Alphabet X]
  {A B : Reel F.sea.Reg} {n : ℕ}

/-- The reel used for physical doubling, at one fixed j. -/
abbrev track (A : Reel F.sea.Reg) (j : F.J) : Reel (Safe F.C.mood) where
  birth := A.birth
  obj n := ((A.obj n).obj j).val
  next h := F.hatch (A.next h) j

lemma square {g : A.obj n ⇝ B.obj n} {g' : A.obj (n+1) ⇝ B.obj (n+1)}
    (s : Square g g') (j : F.J) :
    Square (A := track A j) (B := track B j) (F.hatch g j) (F.hatch g' j) :=
  fun a b => congrArg (fun w => F.hatch w j) (s a b)

/-- Physical duplication at any position on such a track. -/
abbrev shift (j : F.J) (a : A.birth ≤ n) :=
  tick (X := Dome F.C F.Bin) (A := track A j) a

lemma shift_dist (j : F.J) (a : A.birth ≤ n)
    (x y : Dome F.C F.Bin ((A.obj n).obj j).val) :
    dist (shift j a x) (shift j a y) / F.unit (n+1) = dist x y / F.unit n := by
  rw [shift, dist_tick, F.unit_succ]
  exact mul_div_mul_left _ _ (by positivity)

/-- Duplication in fresh pages (no dependence on j). -/
def dup (x : Dome F.C F.Bin (F.page n X)) : Dome F.C F.Bin (F.page (n+1) X) :=
  run (F.nextG n X) (x ⊠ x)

lemma via (j : F.J) (x : Dome F.C F.Bin (F.page n X)) :
    dup x = shift j (A := F.fresh X) (Nat.zero_le n) x := rfl

lemma dup_dist (x y : Dome F.C F.Bin (F.page n X)) :
    dist (dup x) (dup y) / F.unit (n+1) = dist x y / F.unit n :=
  shift_dist (Classical.choice (F.u : Filter F.J).nonempty_of_neBot)
    (A := F.fresh X) (Nat.zero_le n) x y

lemma dupW [∀ R, WSpace (Dome F.C F.Bin R)] [PreservesInterpolation (Dome F.C F.Bin)] :
    WMap (dup (X := X) (F := F) (n := n)) :=
  wMap_tick (A := track (F.fresh X)
    (Classical.choice (F.u : Filter F.J).nonempty_of_neBot)) (Nat.zero_le n)

variable {D : Arena} {G : Glow D}

def dbl (c : G.Cast F (Dome F.C F.Bin)) : G.Cast F (Dome F.C F.Bin) where
  n := c.n + 1
  cueN := c.cueN
  cueJ := c.cueJ
  act :=
    { toFun := fun x => dup (c.act x)
      continuous_toFun :=
        (continuous_run _).comp
          (continuous_pack.comp (c.act.continuous.prodMk c.act.continuous)) }

lemma dbl_iterate (k : ℕ) (c : G.Cast F (Dome F.C F.Bin)) :
    (dbl^[k] c).n = c.n + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact congrArg (· + 1) ih

/-- Requests valid along the season may all be sustained through
all further doublings. Quantification over predicates includes
conjunctions; a sustained common realization is thus available. -/
def StableDoubling (s : G.Season F (Dome F.C F.Bin)) : Prop :=
  ∀ ⦃P : G.Cast F (Dome F.C F.Bin) → Prop⦄, (∀ᶠ c in s.L, P c) →
    (∀ᶠ c in s.L, ∀ k : ℕ, P (dbl^[k] c))

theorem StableDoubling.sequence {s : G.Season F (Dome F.C F.Bin)} (hs : StableDoubling s)
    {P : G.Cast F (Dome F.C F.Bin) → Prop} (h : ∀ᶠ c in s.L, P c) :
    ∀ᶠ j in atTop, ∃ u : ℕ → G.Cast F (Dome F.C F.Bin),
      ∀ n, j ≤ n → (u n).n = n ∧ u (n+1) = dbl (u n) ∧ P (u n) := by
  filter_upwards [s.showtime (hs h)] with j hj
  obtain ⟨c, rfl, hall⟩ := hj
  refine ⟨fun n => dbl^[n-c.n] c, fun n hn => ⟨?_, ?_, hall _⟩⟩
  · rw [dbl_iterate, Nat.add_sub_cancel' hn]
  · dsimp only
    rw [Nat.succ_sub hn, Function.iterate_succ_apply']

lemma shift_pack (j : F.J) (a : A.birth ≤ n) (b : B.birth ≤ n)
    (x : Dome F.C F.Bin ((A.obj n).obj j).val)
    (y : Dome F.C F.Bin ((B.obj n).obj j).val) :
    shift j (A := A ◇ B) (max_le a b) (x ⊠ y) = shift j a x ⊠ shift j b y :=
  tick_pack (A := track A j) (B := track B j) a b x y

variable {Y : Type} [Alphabet Y]

lemma dup_map (e : X ≃ Y) (x : Dome F.C F.Bin (F.page n X)) :
    run (F.mapG (n+1) e) (dup x) = dup (run (F.mapG n e) x) := by
  obtain ⟨j⟩ := (F.u : Filter F.J).nonempty_of_neBot
  have h : Strict (F.freshMap e) := strict_ok
  exact (square (h n) j).tick (Nat.zero_le n) (Nat.zero_le n) x

lemma dup_zip (x : Dome F.C F.Bin (F.page n X)) (y : Dome F.C F.Bin (F.page n Y)) :
    run (F.zipG (n+1) X Y) (dup x ⊠ dup y) = dup (run (F.zipG n X Y) (x ⊠ y)) := by
  obtain ⟨j⟩ := (F.u : Filter F.J).nonempty_of_neBot
  rw [via j x, via j y, ← shift_pack]
  have h : Strict (F.freshZip X Y) := strict_ok
  exact (square (h n) j).tick (Nat.zero_le n) (Nat.zero_le n) (x ⊠ y)

lemma dup_gate (g : F.fresh X ⇝ F.fresh Y) {w : ∀ n, F.page n X ⇝ F.page n Y}
    (ok : ∀ᶠ n in atTop, ∀ᶠ j in F.u, w n = F.hatch (g.g n) j) :
    ∀ᶠ n in atTop, ∀ x, run (w (n+1)) (dup x) = dup (run (w n) x) := by
  filter_upwards [ok, (tendsto_add_atTop_nat 1).eventually ok, g.eventual] with n hn hn' sq x
  obtain ⟨j, h, h'⟩ := (hn.and hn').exists
  rw [h, h']
  exact (square sq j).tick (Nat.zero_le n) (Nat.zero_le n) x

lemma dup_paint (x : F.room (F.fresh X)) (a : ∀ n, Dome F.C F.Bin (F.page n X))
    (h : ∀ n, F.Paint n (fun _ => a n) x) (n : ℕ) :
    a (n+1) = dup (a n) := by
  have h' : F.Paint (n+1) (fun _ => dup (a n)) x := (h n).tick (Nat.zero_le n)
  have e : dist (a (n+1)) (dup (a n)) / F.unit (n+1) = dist x x :=
    tendsto_nhds_unique tendsto_const_nhds ((h _).dist h')
  rw [dist_self, div_eq_zero_iff] at e
  exact dist_eq_zero.mp (e.resolve_right (F.unit_pos _).ne')

end OAI.NumberTheory.Transcendence.PeriodBounds.DoubleCast
