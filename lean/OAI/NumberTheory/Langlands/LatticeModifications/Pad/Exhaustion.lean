module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Receipt
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Coverage

/-!
# Shared horizontal saturation

Clipping saturation to ordinary plans.
Net approximation by shared stamps, also for finite joins.

`exhaustion_joint` follows `../Inspector/Coverage`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section
namespace LatticeModifications.Pad

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Filigree Inspector
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable {I : Type}

section

variable {C : I → Type} [∀ i, Lattice (C i)] [∀ i, Ranked (C i)] [∀ i, OrderBot (C i)]

/-- Exhaustion by a shared family.
Can read with the simple net of finite lists of stamps (at top).
It also supports a more general common index e.g. to coordinate several such nets. -/
def Exhausts (U : Filter I) (unit : I → ℝ)
    (k : ∀ i, C i) {α : Type} (b : α → ∀ i, C i) : Prop :=
  ∀ {β : Type} {v : Filter β} (J : β → Finset α),
    (∀ L, ∀ᶠ j in v, L ⊆ J j) →
    Tendsto (fun x => gap (k x.2) ((J x.1).sup fun n => b n x.2) / unit x.2)
      (v.curry U) (𝓝 0) ∧
    Tendsto (fun x => gap ((J x.1).sup fun n => b n x.2) (k x.2) / unit x.2)
      (v.curry U) (𝓝 0)

/-- In particular the directed net of finite lists. -/
lemma Exhausts.net {U : Filter I} {unit : I → ℝ}
    {k : ∀ i, C i} {α : Type} {b : α → ∀ i, C i}
    (e : Exhausts U unit k b) :
    Tendsto (fun x : Finset α × I => rdist (k x.2) (x.1.sup fun n => b n x.2) / unit x.2)
      (atTop.curry U) (𝓝 0) := by
  classical
  obtain ⟨u, v⟩ := e (fun x => x) eventually_ge_atTop
  simpa only [rdist, add_div, zero_add] using u.add v

variable {U : Filter I} {unit : I → ℝ} (pos : ∀ i, 0 < unit i)
include pos

lemma exhausts {k : ∀ i, C i} {α : Type} {b : α → ∀ i, C i}
    (upper : ∀ j, Tendsto (fun i => gap (b j i) (k i) / unit i) U (𝓝 0))
    (dense : ∀ ε : ℝ, 0 < ε → ∃ L : Finset α,
      ∀ᶠ i in U, gap (k i) (L.sup fun j => b j i) ≤ ε * unit i) :
    Exhausts U unit k b := by
  intro β v J high
  refine ⟨tending_to J high pos dense, fun s hs => ?_⟩
  rw [mem_map, mem_curry_iff]
  exact Eventually.of_forall fun x => (tended_by (J x) pos upper) hs

variable {ι : Type} [Fintype ι] {k : ι → ∀ i, C i}
    {α : ι → Type} {b : ∀ j, α j → ∀ i, C i}

/-- Joining finitely many pieces on their own index types. -/
theorem exhaustion_joint (h : ∀ j, Exhausts U unit (k j) (b j)) :
    Tendsto (fun x : (∀ j, Finset (α j)) × I =>
      rdist ((Finset.univ.sup k) x.2)
        ((Finset.univ.sup fun j => (x.1 j).sup (b j)) x.2) / unit x.2)
      (atTop.curry U) (𝓝 0) := by
  classical
  have high (j) (L) : ∀ᶠ x : ∀ j, Finset (α j) in atTop, L ⊆ x j := by
    filter_upwards [eventually_ge_atTop
      (Function.update (fun j => (∅ : Finset (α j))) j L)] with x hx
    simpa using hx j
  simp only [rdist, add_div, Finset.sup_apply]
  rw [← add_zero (0 : ℝ)]
  apply Tendsto.add
  · exact tending_sup _ (fun x => pos x.2) (fun j => (h j _ (high j)).1)
  · exact tending_sup _ (fun x => pos x.2) (fun j => (h j _ (high j)).2)

end

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {B : Backdrop}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H} {y : ℕ → S.QuakeShape}
  {U : UFrame I}
  (T : Theatre h U y) {W : WireSys B.N} (e : W.Emb m.outpost.sys)
  {g : Rise l Unit} (a : District g) (z : ℚ) (A : I → Tokens)
  {M : Type}

abbrev sharedVia (k : EchoScore S I W) : EchoScore S I m.outpost.sys :=
  fun i w => e (k i w)

/-- Through shared choices. -/
structure Panel (k : EchoScore S I W) (c : Coffer g M)
    (b : M × Lift → EchoScore S I W) : Prop where
  earned : T.EchoEarned a z A (sharedVia e k)
  stamps n : T.Waxy z A (c.mint n) (sharedVia e (b n))
  dense : Exhausts U.f (fun i => T.t.unit B.gears (glyph T.d A i))
    (T.atGlyph A k) (fun n => T.atGlyph A (b n))

variable {T e a z A} {k : EchoScore S I W} {c : Coffer g M} {jobs : M × Lift → EchoScore S I W}

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] in
lemma join_here {V : WireSys B.N} (e : W.Emb V)
    {X : B.N} {α : Type} (L : Finset α) (f : α → W.pred X) :
    e (L.sup f) = L.sup fun n => e (f n) := by
  classical
  induction L using Finset.induction_on with
  | empty => exact e.app_bot
  | insert i L h ih => rw [Finset.sup_insert, Finset.sup_insert, e.app_sup, ih]

lemma panel (earn : T.EchoEarned a z A (sharedVia e k))
    (cut : a.Cut c)
    (wax : ∀ n, T.Waxy z A (c.mint n) (sharedVia e (jobs n))) :
    Panel T e a z A k c jobs where
  earned := earn
  stamps := wax
  dense := by
    apply exhausts (fun _ => Terrain.unit_pos ..)
    · intro n
      have u := earn.sated.upper (T.atGlyph A (sharedVia e (jobs n)))
        ⟨_, earn.lit c cut n, wax n⟩
      refine Tendsto.congr (fun i => ?_) u
      exact congrArg (· / _) (e.gap_app ..)
    · intro ε hε
      obtain ⟨L, hL⟩ := earn.dense c cut _ wax _ hε
      refine ⟨L, ?_⟩
      filter_upwards [hL] with i h
      rw [← e.gap_app, join_here]
      exact h

/-- At the appointment, without assuming sharing. -/
lemma exhaustion {k : T.Scores} (earn : T.EchoEarned a z A k) (cut : a.Cut c)
    (jobs : M × Lift → T.Scores)
    (wax : ∀ n, T.Waxy z A (c.mint n) (jobs n)) :
    Exhausts U.f (fun i => T.t.unit B.gears (glyph T.d A i))
      (T.atGlyph A k) (fun n => T.atGlyph A (jobs n)) :=
  (panel (e := .id _) earn cut wax).dense

lemma clipped_sated (earn : T.EchoEarned a z A (sharedVia e k))
    (base : EchoScore S I W)
    (same : ∀ᶠ i in U.f, T.atGlyph A T.plan i = T.atGlyph A (sharedVia e base) i) :
    T.Sated a z A (sharedVia e (k ⊓ base)) where
  upper u hu := by
    have d := Tendsto.add (earn.sated.upper u hu) earn.fits
    rw [zero_add] at d
    refine squeeze_zero'
      (.of_forall fun _ => div_nonneg (gap_nonneg ..) (Terrain.unit_pos ..).le) ?_ d
    filter_upwards [same] with i hi
    rw [← add_div, hi]
    refine div_le_div_of_nonneg_right ?_ (Terrain.unit_pos ..).le
    refine (gap_triangle _ (T.atGlyph A (sharedVia e k) i) _).trans ?_
    apply add_le_add le_rfl
    dsimp only [Theatre.atGlyph, sharedVia, Pi.inf_apply]
    rw [e.app_inf]
    rw [gap, gap, ← inf_assoc, inf_idem]
  least u hu := by
    refine squeeze_zero
      (fun _ => div_nonneg (gap_nonneg ..) (Terrain.unit_pos ..).le) ?_
      (earn.sated.least u hu)
    intro i
    refine div_le_div_of_nonneg_right ?_ (Terrain.unit_pos ..).le
    dsimp only [Theatre.atGlyph, sharedVia, Pi.inf_apply]
    rw [e.app_inf]
    exact gap_mono_left inf_le_left _

end LatticeModifications.Pad
end
end OAI.NumberTheory.Langlands
