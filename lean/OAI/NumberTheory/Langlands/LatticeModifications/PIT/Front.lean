module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dew
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CastPrice

/-!
# Annual weather front

A diagonal pollen credential. Countably many annual safety levels
must eventually pass for trials at widths tending to zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Topology Supply

variable {I : Type} {M : Machine I} {D ι : Type}

theorem Sluggish.capture {U : UFrame I} [U.CI]
    {X : I → Type} [∀ i, Nonempty (X i)] {E R : ℕ → (i : I) → X i → Prop}
    {P : ℕ → Prop} (hp : ∀ᶠ n in atTop, P n)
    (good : ∀ k : ℕ → ℕ, Tendsto k atTop atTop → (∀ n, P (k n)) →
      ∀ x : ℕ → (i : I) → X i, (∀ n, ∀ᶠ i in U.f, E (k n) i (x n i)) →
      Sluggish U (fun z => ∀ᶠ i in U.f, R (k (z i)) i (x (z i) i))) :
    ∀ᶠ n in atTop, ∀ᶠ i in U.f, ∀ x, E n i x → R n i x := by
  by_contra h
  have pick (b : ℕ) : ∃ k ≥ b, P k ∧ ∀ᶠ i in U.f, ∃ x, E k i x ∧ ¬ R k i x := by
    by_contra no
    apply h
    filter_upwards [hp,eventually_ge_atTop b] with k p hb
    by_contra bad
    exact no ⟨k,hb,p,(Ultrafilter.eventually_not.mpr bad).mono fun i hi => by
      push Not at hi
      exact hi⟩
  choose k kge kp ke using pick
  choose x hx using fun n => U.eventually_exists.mp (ke n)
  obtain ⟨z,_,g,b⟩ := ((good k (tendsto_atTop_mono kge tendsto_id) kp x
    (fun n => (hx n).mono fun _ => And.left)).and
      (Sluggish.yearly (Eventually.of_forall hx))).exists_growing
  obtain ⟨_,y,_,d⟩ := (g.and b).exists
  exact d y

structure Front (s : Station I) (P : Dew M) where
  clears (j : ℕ) (i : I) {Y : Tokens} : (M.Mask i → EntryCoin M i Y) → Prop
  gust {x : ℕ → Qty} {Y : ℕ → I → Tokens} {m : ℕ → I → Marker}
      {g : ∀ n, Pulse M (Y n)} :
    Tendsto x atTop (𝓝 0) →
    (∀ᶠ n in atTop, Bud s (x n) (Y n) (m n) ∧ P (m n) (Y n) (g n)) →
    ∀ j, ∀ᶠ n in atTop, ∀ᶠ i in s.U.f, clears j i (g n i)

variable {P : Dew M}

def Front.Success [Zero D] (e : Edict M D ι) (f : Front e.st P) :=
  ∀ fee Y (g : Pulse M Y), FreePulse e.st fee Y →
    e.guard.OK e.st.U (Pulse.shot g) →
    (∀ j, ∀ᶠ i in e.st.U.f, f.clears j i (g i)) →
      e.toOrders.Pulses e.st.U fee g

theorem Front.Success.pollinates [AddCommGroup D] {e : Edict M D ι} {f : Front e.st P}
    (h : f.Success e) (b : e.Basic) :
    Pollinates e P := by
  obtain ⟨_,d⟩ := b.stock.has_heading
  let : e.st.U.CI := ⟨_,d.1⟩
  intro _ _ _ _ tx z
  exact (Sluggish.stretch (f.gust tx z)).mono fun _ _ d _ a u => h _ _ _ a u d

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
