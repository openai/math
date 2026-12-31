module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lanes
import OAI.NumberTheory.Langlands.LatticeModifications.Sprint
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Punctual
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
# Jogging weather on a plate

A fixed-terrain crossing doesn't need a joint plan. If the
microscopic tests refine, we can retarget from one record to another,
and on the whole palette the fee comparison rate is just
`Jog.settlement` (old gauge / new gauge).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Filter Supply Lander
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  {y y' : ℕ → S.QuakeShape}
  {t : Terrain l y} {u : Terrain l y'}
  {f g : Face} {j : ℕ} {J : S.Jog}

namespace FieldSetup.Jog

def settlement (J : S.Jog) (p : Nat.Primes) : ℝ :=
  match J with
  | .still | .cross .. => 1
  | .cw _ _ i => ((p : ℝ) ^ S.clock.dim (.inl i))⁻¹
  | .ccw _ _ i => (p : ℝ) ^ S.clock.dim (.inl i)

theorem settlement_pos (J : S.Jog) (p : Nat.Primes) : 0 < J.settlement p := by
  have : 0 < (p : ℝ) := by exact_mod_cast p.2.pos
  cases J <;> unfold settlement <;> positivity

private theorem pixel_pos (t : Terrain l y) (c : Col) : 0 < t.sched.pixel c :=
  mul_pos (S.clock.vol_pos _) (Finset.prod_pos (fun i _ => pow_pos (S.clock.speed_pos _ i) _))

private theorem pixel_eq (c : Col) (col : t.colors c = u.colors c) :
    t.sched.pixel c / u.sched.pixel c = 1 := by
  rw [div_eq_one_iff_eq (pixel_pos _ _).ne']
  simp only [Schedule.pixel, col]

private theorem pixel_shift (c : Col) {i : S.Leg}
    (inc : shift p i (t.colors c) (u.colors c)) :
    u.sched.pixel c / t.sched.pixel c = (p : ℝ) ^ S.clock.dim (.inl i) := by
  have : 0 < (p : ℝ) := by exact_mod_cast p.2.pos
  have spd (k : S.clock.Panel) :
      S.clock.speed (u.colors c) k / S.clock.speed (t.colors c) k =
        if k = .inl i then (p : ℝ) else 1 := by
    unfold shift at inc
    simp only [ClockData.speed, ClockData.len, inc, ClockData.onset]
    split
    · rw [Real.exp_sub, Real.exp_log this, inv_div, div_inv_eq_mul,
        div_mul_cancel₀ _ (Real.exp_pos _).ne']
    · rw [sub_zero, div_self (inv_ne_zero (Real.exp_pos _).ne')]
  simp only [Schedule.pixel,
    mul_div_mul_left _ _ (S.clock.vol_pos _).ne',
    ← Finset.prod_div_distrib, ← div_pow, spd, ite_pow, one_pow,
    Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem Runs.pixel (h : J.Runs g t u j) {c : Col} (hc : c ∈ g) (cj : c.1 = j) :
    t.sched.pixel c / u.sched.pixel c = J.settlement p := by
  have col := h.color _ hc cj
  cases J
  · exact pixel_eq c col.2
  · exact pixel_eq c col.2.2
  · rw [← inv_div]
    exact congrArg _ (pixel_shift c col.2.2)
  · exact pixel_shift c col.2.2

end FieldSetup.Jog

namespace Theme

variable {T : Theme I} {A B : T.Patch} {q : Fuel} {d e : Deck U}

private theorem deck_price
    (src : A.Fueled U q (fun _ => t.sched))
    (tgt : B.Fueled U q (fun _ => u.sched))
    (slots : g.slots = {j}) (h : J.Runs g t u j) :
    Rate U g d.kit (A.deckScale d) (B.deckScale d) (J.settlement p) := by
  intro m hm
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hm, src, tgt] with i hi fs ft
  have single := hi.1.1.trans slots
  have token : (m i).token j ∈ (m i).word := by
    rw [Marker.word, single, Finset.image_singleton]; exact Finset.mem_singleton_self _
  have col : (j, (m i).name j) ∈ g := hi.1.2.2.2 _ token _ _ rfl
  symm
  rw [Patch.deckScale, Patch.deckScale, fs, ft,
    q.regulator_unit, q.regulator_unit, q.scale_unit, q.scale_unit,
    mul_div_mul_left _ _ ((q.proxy _).unit_pos _).ne', ← Finset.prod_div_distrib,
    Marker.word, single, Finset.image_singleton, Finset.prod_singleton]
  exact h.pixel col rfl

theorem Patch.OK.augment_on_jog
    {x y : T.Records} (lx : A.OK d x) (ly : B.OK e y)
    (v : e.Valid) (sub : d ⊆ e) (agr : Agree d x y)
    (src : A.Fueled U q (fun _ => t.sched))
    (tgt : B.Fueled U q (fun _ => u.sched))
    (slots : g.slots = {j}) (h : J.Runs g t u j)
    (face : g ⊆ f) (slots' : g.slots = f.slots) :
    Records.Augment U g x f y (J.settlement p) := by
  refine lx.augments ly v face slots' sub agr (J.settlement_pos p) ?_
  have one : Rate U g d.kit (B.deckScale d) (B.deckScale e) 1 :=
    .of_factors (tgt.mono v sub)
  simpa only [mul_one] using (deck_price src tgt slots h).trans one

end Theme

namespace Lander.Plate

variable {d : Deck U} {q : Fuel}

/-- One-term refinement of the unary raw agenda on a fixed palette. -/
def Forecast (P : Plate l E s) (g : Face) (t : Terrain l y) (u : Terrain l y') : Prop :=
  ∀ n, ∃ m,
    ∀ w : Sigils, w.forget.face ⊆ g →
    ∀ b, (P.ask t).agenda w b m → (P.ask u).agenda w b n

theorem Forecast.retarget {x : (s.theme I).Records}
    (forecast : P.Forecast g t u) (under : d.Under g)
    (ok : (P.film.patch (fun _ => t)).OK d x) :
    ∃ x', (P.film.patch (fun _ => u)).OK d x' ∧ Theme.Agree d x x' := by
  let B := P.film.patch (fun _ : I => u)
  refine ⟨B.write d x.plan, Theme.Patch.write_ok ⟨ok.on, ?_⟩, Agenda.Agree.refl _ _⟩
  intro e sub ne
  filter_upwards [ok.checks e sub ne] with i hi
  intro n
  obtain ⟨m, m_ok⟩ := forecast n
  filter_upwards [hi m] with k hk
  intro w hw
  refine m_ok w ?_ _ (hk w hw)
  have hb := Sigils.forget_mono hw
  rw [Tray.sigils, Badges.forget_withZoom] at hb
  exact (Finset.image_subset_image hb).trans ((under.subset sub ne).race_face k)

theorem Warm.crosses_forecast
    (w : P.Warm q)
    (ht : Terrain.Fits g t) (hu : Terrain.Fits g u)
    (slots : g.slots = {j}) (h : J.Runs g t u j)
    (forecast : P.Forecast g t u) :
    P.Crosses U g t u (J.settlement p) := by
  intro c shape valid
  let d : Deck U := {c}
  have ne : g.Nonempty :=
    (Finset.image_nonempty (f := Prod.fst)).mp (show g.slots.Nonempty from
      slots.symm ▸ Finset.singleton_nonempty _)
  have under : d.Under g :=
    ⟨Deck.valid_singleton c valid, Finset.singleton_nonempty _, by simpa [d, shape],
     by simp [d, shape]⟩
  have left := w.hearth (e := fun _ => 1) (ht.const U).season (.of_forall fun _ => le_rfl)
  have right := w.hearth (e := fun _ => 1) (hu.const U).season (.of_forall fun _ => le_rfl)
  have ok := Theme.Patch.ok_button under.valid
    (left.can under fun _ _ => (ht.const U).seasonIn _)
  obtain ⟨_, ok', agr⟩ := forecast.retarget under ok
  exact ⟨_, _, ok, ok', ok.augment_on_jog ok' under.valid le_rfl agr
    left.fueled right.fueled slots h le_rfl rfl⟩

/-- Microscopic refinement even on crossing palettes. -/
def ClearSkies (P : Plate l E s) : Prop :=
  ∀ {y y' g j J} {t : Terrain l y} {u : Terrain l y'},
    Terrain.Fits g t → Terrain.Fits g u →
    g.slots = {j} → (J : S.Jog).Runs g t u j →
    P.Forecast g t u

theorem ClearSkies.crosses (clear : P.ClearSkies)
    (w : P.Warm q)
    (ht : Terrain.Fits g t) (hu : Terrain.Fits g u)
    (slots : g.slots = {j}) (h : J.Runs g t u j) :
    P.Crosses U g t u (J.settlement p) :=
  w.crosses_forecast ht hu slots h (clear ht hu slots h)

end Lander.Plate
end OAI.NumberTheory.Langlands.LatticeModifications
