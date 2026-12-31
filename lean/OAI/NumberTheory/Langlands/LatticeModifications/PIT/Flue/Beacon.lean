module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Flue.Connect
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Surge
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! Induction principle for positive open marked comparisons. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Supply Filter
open scoped Topology Ac

namespace Flue

/-- Drive a slow-diagonal protocol on burst years from a base-year index. -/
lemma throttle {I : Type} {U : UFrame I} [U.CI] {J : I → Type} {V : ∀ i, UFrame (J i)}
    {P : (Sigma J → ℕ) → Prop}
    (r : Sluggish (U.bind V) P) :
    Sluggish U (fun k => P (fun t => k t.1)) := by
  obtain ⟨m, t, r⟩ := r
  have e n : ∀ᶠ i in U.f, ∀ᶠ j in (V i).f, n ≤ m ⟨i, j⟩ :=
    U.eventually_bind.mp (t.eventually (eventually_ge_atTop n))
  refine (Sluggish.stretch (fun _ => Eventually.of_forall e)).mono ?_
  intro k hk b
  exact r _ (hk.comp (U.bindFst V).tendsto) (U.eventually_bind.mpr (b 0))

variable {I : Type} {s : Station I} {z : Qty}

structure Beacon (s : Station I) (z : Qty) (m : I → Marker) (A : I → Tokens) : Prop
    extends Mark s z A m where
  spare : RoleSpare s.U A

/-- Static sequence of amendment steps, at positive widths tending to zero. -/
structure Ladder (s : Station I) (m : I → Marker) (A : I → Tokens) (y : ℕ → Qty)
    (Y : ℕ → I → Tokens) : Prop where
  step (n) : Step s A m (y n) (Y n)
  shrinking : Tendsto y atTop (𝓝 0)

structure Rung (s : Station I) (m : I → Marker) (A Y : I → Tokens) : Prop where
  fits : Fits s A m Y
  allowed : Allowed s.U s.K s.F Y
  spare : RoleSpare s.U Y
  width : Approaches s.U s.F (fun i => (Y i).width) 0

variable {A : I → Tokens} {m : I → Marker}

lemma Rung.next {Y} (r : Rung s m A Y) (a : s.Adjusted) (h : Beacon s z m A) :
    Beacon s z m (fun i => A i ∪ Y i) := by
  have v := h.spare.union r.spare
  refine ⟨?_, v⟩
  rw [← add_zero z]
  exact h.toMark.more r.fits r.allowed r.width (by simpa only [add_zero] using h.white)
    (a.trim _ v)

lemma annual {u : UFrame I} [u.CI] {P : ℕ → I → Prop} (h : ∀ n, ∀ᶠ i in u.f, P n i) :
    Sluggish u (fun k => ∀ᶠ i in u.f, P (k i) i) :=
  (Sluggish.stretch (R := fun _ => P) fun _ => Eventually.of_forall h).mono fun _ _ hh => hh 0

theorem Ladder.rungs {y Y} [s.U.CI] (l : Ladder s m A y Y) (a : s.Adjusted) :
    Sluggish s.U (fun k => Rung s m A (fun i => Y (k i) i)) := by
  obtain ⟨_, sp, _, e⟩ := a.stock.inflating.buffered_cover
    (fun n => (l.step n).1.allowed.valid) (fun n => (l.step n).1.spare)
  apply (annual (fun n => (l.step n).1.allowed.valid) |>.and (annual e) |>.and
    (annual (fun n => (l.step n).1.size)) |>.and
    (annual (fun n => (l.step n).1.allowed.fits)) |>.and
    (annual (fun n => (l.step n).2.disj)) |>.and
    (annual (fun n => (l.step n).2.before))).mono
  rintro k tk ⟨⟨⟨⟨⟨valid, le⟩, size⟩, ft⟩, dis⟩, before⟩
  refine ⟨⟨dis, before⟩, ⟨valid, ft⟩, sp.mono le, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ => rfl
  · exact size.mono fun i h => h ▸ (l.step (k i)).1.white.supports
  · exact size.mono fun i h => h ▸ (l.step (k i)).1.white.nonneg
  · exact (l.shrinking.comp tk).congr' (size.mono fun _ h => h.symm)

private lemma shrink (h : s.F.White z) :
    ∃ y : ℕ → Qty, (∀ n, s.F.White (y n)) ∧ Tendsto y atTop (𝓝 0) := by
  refine ⟨fun n c => z c / ((n:ℚ)+1), fun n => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro c g
    dsimp only
    rw [h.supports c g, zero_div]
  · exact fun _ => div_nonneg (h.nonneg _) (by positivity)
  · intro r hr
    obtain ⟨k, hk⟩ := h.positive r hr
    exact ⟨_, div_pos hk (by positivity)⟩
  · exact tendsto_pi_nhds.mpr fun _ => tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma base (h : Mark s z A m) :
    ∃ C : I → Tokens, (∀ i, C i ⊆ A i) ∧ ∀ᶠ i in s.U.f, Principal (A i) (C i) := by
  have (i : I) : ∃ X, X ⊆ A i ∧ (0 ≤ (A i).width → Principal (A i) X) := by
    by_cases e : 0 ≤ (A i).width
    · obtain ⟨_, p⟩ := Tokens.has_principal e
      exact ⟨_, p.subset, fun _ => p⟩
    · exact ⟨_, Finset.Subset.refl _, fun f => (e f).elim⟩
  choose C l r using this
  exact ⟨C, l, h.width.le.mono fun _ g => r _ (h.white.nonneg.trans g)⟩

/-- If an assertion on all marked (including non-open) positive words is
preserved along slow amendments and holds on ordinary ones, it holds on
marked *open* positive words. The shared word at the end of the amendments
need not be open. -/
theorem reach (a : s.Adjusted) (P : (I → Tokens) → Prop)
    (plain : ∀ {B}, OrdMark s z B m → RoleSpare s.U B → P B)
    (sym : ∀ {B y Y}, Beacon s z m B → Ladder s m B y Y →
      Sluggish s.U (fun k => P B ↔ P (fun i => B i ∪ Y (k i) i)))
    (h : Mark s z A m) (sp : RoleSpare s.U A)
    (r : ∀ᶠ i in s.U.f, (A i).Regular) : P A := by
  obtain ⟨C, l, p⟩ := base h
  obtain ⟨y, w, t⟩ := shrink h.white
  choose Y Z b d e using fun n => amend a h sp r l p (w n)
  obtain ⟨c, v⟩ := h.principal a sp p
  obtain ⟨k, _, f, g⟩ := ((sym ⟨h, sp⟩ ⟨b, t⟩).and
    (sym ⟨c.toMark, v⟩ ⟨d, t⟩)).exists_growing
  apply f.mpr
  rw [show (fun i => A i ∪ Y (k i) i) = (fun i => C i ∪ Z (k i) i) from funext (fun _ => e _ _)]
  exact g.mp (plain c v)

end Flue
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
