module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Healthy
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.PriceAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Project
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Safe

/-! Projection supplies one-station improvements, hence excitation. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

namespace Farm

variable (f : Farm P U)

abbrev Engine (B : I → ℝ) :=
  Projector f.s f.geo P.sig.good P.weight (P.d : ℝ)⁻¹ f.bound B

abbrev Output (y : f.State) :=
  ∀ i, (f i).g.F.board.Flag ((y i).A.prod (f i).wire)

abbrev Ported (y : f.State) (H) (a : ℝ) (z : f.Output y) :=
  f.s.Transfer (g := f.geo) P.sig.good P.weight (P.d : ℝ)⁻¹ f.bound H
    (fun i => (y i).pulse a) (fun i => (y i).y) z

namespace Healthy

open Analysis.Langlands

variable {f} (u : f.Healthy)
include u

lemma engine [Projection] : ∃ B, f.Engine B :=
  Projection.get _ _ _ _ _ _
    (u.ok.mono fun _ h => h.sound) u.budget P.valid.cofin (u.ok.mono fun _ h => h.good)
    P.valid.pnt P.weight_le u.bound_pos f.moderate_bound

variable [PriceAPI]
variable {B : I → ℝ}

lemma seed (e : f.Engine B) : ∃ y, f.Account B (fun _ => 0) y := by
  obtain ⟨x, hx, h⟩ := e.seed (fun i => (f i).initial)
    (u.soft_safe (u.ok.mono fun _ hi => hi.safe_initial))
  refine ⟨fun i => (f i).start (x i), ?_⟩
  filter_upwards [u.ok, hx, f.tiny_le h 2] with i hi ha hy using hi.book_zero ha hy

variable {n : I → ℕ} {y : f.State} {H : I → Box} {a : ℝ} {z : f.Output y}

lemma audit_step (t : f.Ported y H a z) (h : f.Account B n y)
    (ha : 0 ≤ a)
    (hi : ∀ᶠ i in U.f, goal a + 3/(f i).H ≤ (y i).hi (H i) a) :
    ∀ᶠ i in U.f, (f i).Ledger (n i + 1) ((y i).next (z i)).q (dist (z i) 0) := by
  have e := t.pairing (fun i => (f i).dark (keeps (y i).p))
    (u.tame_safe (u.ok.mono fun _ hi => hi.safe_dark ..))
  filter_upwards [u.ok, h, hi, f.cost_le e 1, f.cost_le t.norm 24] with i g r hi hu hv
  rw [pow_one] at hu
  exact g.update (y i) r.ledger ha (z i) hi hu hv

/-- Propagate pre-plain costs via the core transfer estimate with affine payment. -/
lemma prices_step (t : f.Ported y H a z) (hb : f.s.High H) (ha : 0 ≤ a)
    {L} (hl : f.s.Low L) {j : I → ℕ} (hj : ∀ᶠ i in U.f, j i = 1 ∨ j i = 2)
    {s : I → ℝ} (hs : ∀ᶠ i in U.f, 0 ≤ s i ∧ s i + P.Δ a ≤ (f i).H ^ 21) :
    ∀ᶠ i in U.f,
      let d := s i + P.Δ a
      ((y i).next (z i)).lo (L i) (j i) (s i)
        ≤ (y i).lo (L i) (j i) d + (f i).tailFee d + (f i).chunk a d * (P.d : ℝ)⁻¹
          + 1/(f i).H ^ 24 := by
  have δ := P.Δ_pos a
  let d i := s i + P.Δ a
  have hd := hs.mono fun i h => show 0 ≤ d i from add_nonneg h.1 δ.le
  let D i := (f i).showGas ((f i).cooled (j i) (d i))
  let D' i := (f i).showGas ((f i).cooled (j i) (s i))
  let F i := (f i).test (y i).p
  let F' i := (f i).test (keeps (y i).p)
  let c i := (f i).tailFee (d i) - P.Δ a
  let k i := (f i).chunk a (d i)
  let v i := ((f i).g.low (y i).y (L i)).cost (D i) (F i)
  let v' i := ((f i).g.low (z i) (L i)).cost (D' i) (F' i)
  have hD : f.s.Tame D := by
    apply u.tame_safe
    filter_upwards [u.ok, hs, hd] with i h g l
    exact h.safe_cooled (by rw [abs_of_nonneg l]; exact g.2) _
  have hD' : f.s.Soft f.bound D' := by
    apply u.soft_safe
    filter_upwards [u.ok, hs] with i h g
    exact h.safe_cooled (by rw [abs_of_nonneg g.1]; linarith only [δ, g.2]) _
  have hc : Moderate f.s.M (U.cls c) := by
    apply moderate_one.of_abs_le
    rw [abs_one]
    ultra [u.ok, hd] with i h l
    rw [abs_le]
    unfold c
    constructor <;> linarith only [δ, P.Δ_le ha, h.tailFee_le l, (f i).tailFee_nn l]
  have hk : Moderate f.s.M (U.cls k) := by
    apply (limited_ofNat 2).moderate.of_le
    · ultra with i; exact (f i).chunk_nn ..
    ultra [u.ok, hd] with i h l
    exact h.chunk_le ha l
  have g : f.s.CostLE (U.cls v') (U.cls v + U.cls c + U.cls k * U.std ((P.d : ℝ)⁻¹)) := by
    refine t.cost D D' F F' (U.cls c) (U.cls k) hl hD hD'
      (u.test_uniform _) (u.test_uniform _) hc hk ?_
    intro w hw
    apply Frame.CostLE.of_le
    unfold Frame.Matches at hw
    unfold Frame.High at hb
    unfold Frame.Low at hl
    ultra [u.ok, hw, hl, hb, f.lim_log.eventually (eventually_ge_atTop a), hs, hj]
      with i h w l b t s j
    exact h.cross_step (y i) l b w ha t s.1 j
  rw [show U.cls v + U.cls c + U.cls k * U.std ((P.d : ℝ)⁻¹) =
    U.cls (fun i => v i + c i + k i * (P.d : ℝ)⁻¹) by ultra with i; rfl] at g
  filter_upwards [u.ok, f.cost_le g 24] with i h l
  dsimp only
  rw [h.lo_eq, h.lo_eq, h.plain_step (j i) (s i) (P.Δ a)]
  change v' i + _ ≤ v i + _ + _ + k i * _ + _
  unfold c d at l
  linarith only [l]

lemma low_step (t : f.Ported y H a z) (h : f.Account B n y)
    (hb : f.s.High H) (ha : 0 ≤ a) :
    ∀ᶠ i in U.f, ∀ L, (f i).Low L → ∀ j : ℕ, j = 1 ∨ j = 2 → ∀ s : ℝ, 0 ≤ s →
      s + ↑(n i + 1 : ℕ) ≤ (f i).H ^ 21 →
      ((y i).next (z i)).lo L j s ≤ (f i).reserve s := by
  have : Nonempty Box := ⟨H u.ok.exists.choose⟩
  by_contra bad
  have bad' := Ultrafilter.eventually_not.mpr bad
  push Not at bad'
  obtain ⟨L, hL⟩ := U.eventually_exists.mp bad'
  have hl : f.s.Low L := hL.mono fun _ hi => hi.1
  obtain ⟨j, hj⟩ := U.eventually_exists.mp (hL.mono fun _ hi => hi.2)
  obtain ⟨s, hs⟩ := U.eventually_exists.mp (hj.mono fun _ hi => hi.2)
  have cap := hs.mono fun i hi =>
    show s i + P.Δ a + (n i:ℝ) ≤ (f i).H ^ 21 from by
      have p := hi.2.1
      push_cast at p
      linarith only [p, P.Δ_le ha]
  have endpt := cap.mono fun _ hi => le_trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _)) hi
  have g := u.prices_step t hb ha hl (hj.mono fun _ hi => hi.1)
    ((hs.mono fun _ hi => hi.1).and endpt)
  have tiny := f.lim_β.eventually (ge_mem_nhds (half_pos (P.Δ_pos a)))
  suffices e : ∀ᶠ _i in U.f, False from e.exists.choose_spec
  filter_upwards [u.ok, h, hl, hj, hs, cap, endpt, g, tiny] with i hi h l j' s' c e g β
  have old := h.low l _ j'.1 _ (add_nonneg s'.1 (P.Δ_pos a).le) c
  apply s'.2.2.not_ge
  refine g.trans (le_trans ?_ (hi.reserve_step s'.1 e (by linarith only [β])))
  gcongr

lemma driven (e : f.Engine B) : f.Driven B := by
  refine ⟨e.moderate, u.seed e, ?_⟩
  intro n y h H hb a ha hi
  obtain ⟨z, hz, t⟩ := e.pulse _ (h.radius e.moderate) h.active hb (u.pulse_safe y ha)
  change f.Ported y H a z at t
  refine ⟨fun i => (y i).next (z i), ?_⟩
  filter_upwards [u.audit_step t h ha hi, hz, u.low_step t h hb ha] with i r z low
  refine ⟨r, ?_, low _⟩
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
  exact z

end Healthy
end Farm

/-- Pulse excitation from passive prices and pressure projection. -/
public theorem excitation [Habitat] [PriceAPI] [Projection] : Excitation where
  get h := by
    have u := Habitat.healthy h
    obtain ⟨_, e⟩ := u.engine
    exact (u.driven e).exists_pulsed u

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
