module

public import OAI.NumberTheory.Langlands.LatticeModifications.Buyer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Beat
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ordinary
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.DeckStock
import OAI.NumberTheory.Langlands.LatticeModifications.EntryAdjust

/-!
# Cleared pulses yield assays

Escrow is a sparse test; illustrated here by widths on a shifted ray,
normalized yaws `e` dense in a small interval (e.g. dyadic),
at a cofinal set of scales (e.g. powers of two).
Requires the dense test available *at each chosen scale*
(in particular arbitrarily small e); not saying that assays
eventually at **fixed** e suffice.
Berths and tickets for these tests are automatic.

Every clearance gives passing values, at any such assay, in
fact all tickets. Thus Escrow necessary. Later we'll have it
sufficient too on Day when pledged.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

open Filter Supply PIT KH Anther

namespace Dais

section Ray
variable {f : Face} {a : ℚ} {x : Qty} {good : Qty → ℚ → Prop}

lemma live_of_high (hne : f.Nonempty) (rate : 0 < a)
    (supp : f.supports x) {b : ℚ} (hb : 0 < b)
    (high : ∀ i ∈ f, b / a ≤ x i) :
    XP.Live f a x b := by
  have pos (i) (hi : i ∈ f) := (div_pos hb rate).trans_le (high i hi)
  refine ⟨⟨supp, ?_, ?_⟩, hb.le, ?_⟩
  · intro i
    by_cases hi : i ∈ f
    · exact (pos i hi).le
    · exact (supp i hi).ge
  · intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨_, pos i hi⟩
  · obtain ⟨i, hi⟩ := hne
    exact (div_le_iff₀' rate).mp ((high i hi).trans
      (Finset.single_le_sum (fun j hj => (pos j hj).le) hi))

lemma cofinal_resize (hne : f.Nonempty) (rate : 0 < a)
    {a' : ℚ} (h : Cofinal f a' good) :
    Cofinal f a good := by
  intro c c' hc hcc n
  obtain ⟨x, b, high, l, u, w, ok⟩ := h c c' hc hcc (max n (c'/a))
  exact ⟨x, b, fun i hi => le_of_max_le_left (high i hi), l, u,
    live_of_high hne rate w.white.supports (hc.trans_lt l) (fun i hi =>
      (div_le_div_of_nonneg_right u.le rate.le).trans (le_of_max_le_right (high i hi))),
    ok⟩

def HighGrid (f : Face) (grid : ℚ → Qty) : Prop :=
  ∀ n : ℚ, ∀ᶠ A in atTop, f.supports (grid A) ∧ ∀ i ∈ f, n ≤ grid A i

theorem HighGrid.affine {z : Qty} (hz : f.supports z)
    (hx : f.supports x) (pos : ∀ i ∈ f, 0 < x i) :
    HighGrid f (fun A => z + A • x) := by
  intro n
  refine Eventually.and (.of_forall fun A i hi => ?_) ?_
  · simp only [Pi.add_apply, hz i hi, zero_add, Pi.smul_apply, hx i hi, smul_zero]
  · rw [Filter.eventually_all_finset]
    intro i hi
    exact (eventually_ge_atTop ((n - z i) / x i)).mono fun _ h =>
      sub_le_iff_le_add'.mp ((div_le_iff₀ (pos i hi)).mp h)

/-- Widely spaced scale/bin samples suffice, provided they reach
arbitrarily close to zero in normalized yaw without gaps. -/
theorem HighGrid.test {grid : ℚ → Qty} (hg : HighGrid f grid)
    (hne : f.Nonempty) (rate : 0 < a)
    {δ : ℚ} (hδ : 0 < δ)
    (test : ∃ᶠ A in atTop, ∀ l r : ℚ, 0 ≤ l → l < r → r ≤ δ →
      ∃ e ∈ Set.Ioo l r, XP.Live f a (grid A) (A * e) → good (grid A) (A * e)) :
    Cofinal f a good := by
  intro c c' hc hcc n
  obtain ⟨A, asks, yaw, supp, high⟩ :=
    (test.and_eventually ((eventually_ge_atTop (c' / δ)).and (hg (max n (c'/a))))).exists
  have hA := (div_pos (hc.trans_lt hcc) hδ).trans_le yaw
  obtain ⟨e, ⟨he, he'⟩, yes⟩ :=
    asks (c / A) (c' / A) (div_nonneg hc hA.le)
      ((div_lt_div_iff_of_pos_right hA).mpr hcc)
      ((div_le_iff₀' hA).mpr ((div_le_iff₀ hδ).mp yaw))
  have lo := (div_lt_iff₀' hA).mp he
  have up := (lt_div_iff₀' hA).mp he'
  have live := live_of_high hne rate supp (hc.trans_lt lo) (fun i hi =>
    (div_le_div_of_nonneg_right up.le rate.le).trans (le_of_max_le_right (high i hi)))
  exact ⟨_, _, fun i hi => le_of_max_le_left (high i hi), lo, up, live, yes live⟩

lemma cofinal_of_all
    (nonempty : f.Nonempty) (rate : 0 < a)
    (all : ∀ x b, XP.Live f a x b → good x b) :
    Cofinal f a good := by
  let x : Qty := fun i => if i ∈ f then 1 else 0
  have pos : ∀ i ∈ f, 0 < x i := fun _ hi => by simp [x, hi]
  have supp : f.supports x := fun _ hi => ite_eq_right hi
  apply (HighGrid.affine supp supp pos).test nonempty rate zero_lt_one
  exact Frequently.of_forall fun _ _ _ _ lt _ =>
    let ⟨_, hl, hr⟩ := exists_between lt
    ⟨_, ⟨hl, hr⟩, all _ _⟩

end Ray

variable {I : Type} {U : UFrame I} {f g : Face} {x : Qty}

/-- On any ordinary room covering the face we can have a ticket
for any white width (even exact) and batch cutoff. -/
theorem ticket {d : Deck U} (under : d.Under g) (covers : d.Covers f)
    (batch : ℕ) (white : f.White x) :
    ∃ A m, Tier d f batch x A m ∧ ∀ᶠ i in U.f, (A i).width = x := by
  have stock := under.valid.wellStocked covers under.nonempty
  have adj : (hall d f batch).Adjusted := by
    refine ⟨stock, le_rfl, fun _ => id, ?_⟩
    exact PIT.Station.refills_steps stock (.of_forall fun _ _ => id) (fun _ => id)
  obtain ⟨A, m, tier, fix, _⟩ := adj.sample_fixed Usage.empty white
  exact ⟨A, m, tier, fix.2⟩

/-- A room with no extra colors. -/
lemma room (nonempty : f.Nonempty) : ∃ d : Deck mainU, d.Under f ∧ d.Covers f := by
  let := standardLaw
  let c : Card mainU := ⟨mainTempo, f, 0⟩
  refine ⟨{c}, ⟨Deck.valid_singleton c StandardLaw.main_valid,
    Finset.singleton_nonempty _, ?_, ?_⟩, ?_⟩ <;>
    intro a ha <;> rw [Finset.mem_singleton.mp ha]
  exact nonempty

end Dais

namespace Solo.Pulp
open ArithmeticIntersections Arith Wall Moray

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S} {D : Daylight S} {r : Reservoir} {P : Pulp W}
  {g : Rise P.l Unit} {Q : Pantry g} {K : Set S.clock.Color} {f : Face}
  {j : ℕ} {v : S.FanMap}

theorem Clears.escrow (h : P.Clears D r Q K f j v) :
    P.Escrow D Q K f j v := by
  intro ε hε
  obtain ⟨R, ok⟩ := h
  refine Dais.cofinal_of_all ok.ne (Q.rate_pos D K) ?_
  intro x b live
  obtain ⟨d, under, covers⟩ := Dais.room ok.ne
  obtain ⟨A, m, tier, _⟩ := Dais.ticket under covers 3 live.white
  have berth : Berth P.t f f d := ⟨le_rfl, ok.fits, under, covers⟩
  refine ⟨_, _, _, _, _, _, _, berth, ok.paid berth, tier, Eventually.of_forall fun i => ?_⟩
  refine ⟨R b (glyph d A i), ?_⟩
  simpa only [Backdrop.Opals.visit, rdist_self, zero_div]

end Solo.Pulp

end OAI.NumberTheory.Langlands.LatticeModifications
