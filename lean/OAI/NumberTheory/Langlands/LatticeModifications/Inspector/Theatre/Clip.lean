module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Encore
import OAI.NumberTheory.Langlands.LatticeModifications.KH.WaxEra
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-!
# Plan clipping for loose tests

License for shared bare-plan clipping of a horizontal point
stamp on a loose assay. Follows `Horoscope`;
the test credentials include a receipt on the actual width,
not at a fixed width.

Also uniqueness in normalized rank at common inputs.
For use in comparing two issuances through the same donor.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section

namespace LatticeModifications.Inspector

open KH Supply PIT Emission Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Filigree
open scoped _root_.Topology Ac
set_option autoImplicit false
attribute [local instance] Podium.minusQ

variable [GenericKit.{0}] [VelocityKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {b : Foundry B S} {s : b.Shop}
  {m : Actual B p} {l : S.Scope p} {H : Fleet B.rates p}
  {h : m.Warranty s l H} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {T : Theatre h U y} {W : WireSys B.N} {g : Rise l Unit}
  {x : Qty} {A : I → Tokens} {n : I → Marker} {q r z : ℚ}

namespace Theatre

abbrev EpochNear (T : Theatre h U y) (A : I → Tokens) (k k' : EchoScore S I W) :=
  ∀ᶠ j in U.f, Tendsto (T.space A k k') (T.d.epoch.inn j).f (𝓝 0)

omit [Serre.Available] [QLinear B.N] in
lemma EpochNear.near {k k' : EchoScore S I W} (p : T.EpochNear A k k') :
    T.Near A k k' := tendsto_epoch T.d.epoch p

variable (d : T.Medal x A n)

include d

omit [Serre.Available] in
open Terrain in
private lemma active :
    ∀ᶠ i in U.f, d.setup.stay.Mood (A i).width A i T.t := by
  -- varying tests as in KH.Mood / KH.BumpProof
  have fits : Terrain.Fits T.f T.t := d.setup.final.mono d.setup.sub
  let v := d.setup.stay
  filter_upwards [d.receipts, d.white, v.ok.checks _ (by rfl) v.under.nonempty,
    T.d.epoch.eventually_iff.mp d.allowed.valid] with i r w q good
  have cl : Climate (v.inner i) v.g v.T T.t := by
    obtain ⟨_, y, c⟩ := fits.singleton.limit
      (U := T.d.epoch.inn i) (T := T.venue) (.of_forall fun _ => Set.mem_singleton _)
    rwa [Set.mem_singleton_iff.mp y] at c
  refine ⟨r, w, fits, cl, (pass_iff _ (cl.valid r.on) _).mp ?_⟩
  intro k
  filter_upwards [q k, r.paid, good] with n pass paid ok
  have sub : (A i).pay.withZoom (v.zoom n) ⊆ (v.d.tray n).sigils := by
    rw [Stay.zoom, ← paid]
    exact Badges.withZoom_mono ((v.valid.tray_names n).base_sub ok)
  apply pass _ sub
  obtain ⟨_, e⟩ := v.unary
  rw [Ordinary.Single, Badges.forget_withZoom, r.slots w, e, Finset.card_singleton]

omit [Serre.Available] in
/-- The tested glyph belongs to the tray, over the very palette in use;
e.g. to apply a sharing criterion for bare plans. -/
lemma Medal.readable :
    ∀ᶠ i in U.f, glyph T.d A i ⊆ (T.d.tray i).sigils ∧
      (glyph T.d A i).forget.face ⊆ T.f := by
  filter_upwards [d.allowed.valid, d.allowed.fits, d.plain, d.white] with i v fits pl wh
  refine ⟨Badges.withZoom_mono ((d.setup.stay.valid.tray_names i).base_sub v), ?_⟩
  change (((T.d.tray i).base (A i)).withZoom _).forget.face ⊆ _
  rw [Badges.forget_withZoom, pl.base]
  exact pl.face fits wh.supports

variable (rate : q ∈ Set.Ioo 0 r)
    (live : XP.Live T.f q x z) {u : Sprig g}
    (earn : Engagement (o := m.outpost) T.d T.t T.f T.j r z (glyph T.d A) u)

include rate live earn

private lemma shifting :
    ∀ᶠ i in U.f, d.setup.stay.Shift (u.fleck T.venue T.j) (A i).width z A i T.t := by
  filter_upwards [earn.wages, active d, d.tickets live rate.1 rate.2] with i wage mood ticket
  have emp := wage _ _ ticket
  let δ := stayDose (o := m.outpost) T.d T.t i (A i).pay d.setup.stay.zoom
  have : δ.U.CI := emp.ci
  obtain ⟨_, first⟩ := emp.first
  obtain ⟨_, p, settles⟩ := emp.settles
  exact ⟨mood, mood.slots.symm.trans emp.slots, first.cased emp.native, settles.redeemable p⟩

lemma Medal.clip {k : T.Scores} (wax : T.Waxy z A u k) :
    T.Waxy z A u (k ⊓ T.plan) := by
  filter_upwards [shifting d rate live earn, wax] with i h wi
  exact (h.wax_iff (k ⊓ T.plan)).mpr
    (h.takes.redeems_inf ((h.wax_iff k).mp wi) h.strong)

variable {e : W.Emb m.outpost.sys} {base : EchoScore S I W}

lemma Medal.clip_share
    (same : ∀ᶠ i in U.f,
      T.plan i (glyph T.d A i) = e.app (base i (glyph T.d A i)))
    {k : EchoScore S I W}
    (wax : T.Waxy z A u (fun i w => e.app (k i w))) :
    T.Waxy z A u (fun i w => e.app ((k ⊓ base) i w)) := by
  have wx := d.clip rate live earn wax
  filter_upwards [wx, T.d.epoch.eventually_iff.mp same] with i wi eq
  intro N
  filter_upwards [wi N, eq] with j hj same
  dsimp only [atGlyph, Pi.inf_apply]
  rw [e.app_inf, ← same]
  exact hj

/-- Pointwise comparison via an engaged appointment. -/
lemma Medal.wax_epoch {k k' : T.Scores}
    (wax : T.Waxy z A u k) (wax' : T.Waxy z A u k') :
    T.EpochNear A k k' := by
  filter_upwards [shifting d rate live earn, wax, wax'] with i h wi wi'
  unfold space
  simp only [rdist, add_div]
  rw [← add_zero (0 : ℝ)]
  exact (h.wins k wi k' ((h.wax_iff _).mp wi').2).add (h.wins k' wi' k ((h.wax_iff _).mp wi).2)

variable {j k : EchoScore S I W}

omit d rate live earn [Serre.Available] [QLinear B.N] in
private lemma space_hear (e : W.Emb m.outpost.sys) :
    T.space A (hear e j) (hear e k) = T.space A j k := by
  funext i
  simp only [space, rdist, atGlyph, hear, e.gap_app]

lemma Medal.compare_stamp (wax : T.Waxy z A u (hear e j))
    (wax' : T.Waxy z A u (hear e k)) : T.EpochNear A j k := by
  simpa only [EpochNear, space_hear] using d.wax_epoch rate live earn wax wax'

omit rate live earn [Serre.Available]

/-- Ordinary prize evidence at typical epochs of a word test.
The predicate does not assume particular appointments. -/
def Prized (t : Terrain l y) (d : Deck U) (A : I → Tokens)
    (k : EchoScore S I m.outpost.sys) : Prop :=
  ∀ᶠ i in U.f, Terrain.Prize m.outpost (fun _ => t) t (d.epoch.inn i) (enlarger d)
    (A i).pay (fun j => k j _)

lemma Medal.prized : Prized T.t T.d A T.plan := by
  filter_upwards [active d] with i h
  exact h.earns

open Terrain in
/-- Plan comparison. Given two appointments here with medals on a word test,
the second one's plan qualifies by `Medal.prized`. -/
lemma Medal.plan_epoch {k : T.Scores} (p : Prized T.t T.d A k) :
    T.EpochNear A T.plan k := by
  filter_upwards [active d, p] with i h pi
  obtain ⟨_, s⟩ := d.setup.stay.unary
  have paid := h.lunch.paid (by rw [h.slots, s, Finset.card_singleton])
  refine (h.earns.tendsto_rdist pi paid.lower (.of_forall (Terrain.cap ..).unit_pos)).congr' ?_
  filter_upwards [h.lot] with j hj
  change glyph T.d A j = _ at hj
  dsimp only [space, atGlyph]
  rw [prize_unit, hj]
  rfl


omit d
variable {a : District g}

section
omit [QLinear B.N]

/-- Comparing shared cuts via a common extension. -/
lemma compare_K (sj : T.Sated a z A (hear e j)) (sk : T.Sated a z A (hear e k)) :
    T.Near A j k := by
  unfold Near
  rw [← space_hear e]
  exact sj.unique sk

lemma replace_K (p : T.Near A j k) (sk : T.Sated a z A (hear e k)) :
    T.Sated a z A (hear e j) := by
  unfold Near at p
  rw [← space_hear e] at p
  constructor
  · intro u hu
    have v := Tendsto.add (sk.upper u hu) p
    rw [zero_add] at v
    refine squeeze_zero
      (fun _ => div_nonneg (gap_nonneg ..) (Terrain.unit_pos ..).le) (fun i => ?_) v
    unfold space
    rw [← add_div]
    exact div_le_div_of_nonneg_right ((gap_triangle ..).trans (add_le_add le_rfl
      (le_add_of_nonneg_left (gap_nonneg ..)))) (Terrain.unit_pos ..).le
  · intro u hu
    have v := p.add (sk.least u hu)
    rw [zero_add] at v
    refine squeeze_zero
      (fun _ => div_nonneg (gap_nonneg ..) (Terrain.unit_pos ..).le) (fun i => ?_) v
    unfold space
    rw [← add_div]
    exact div_le_div_of_nonneg_right ((gap_triangle ..).trans (add_le_add
      (le_add_of_nonneg_right (gap_nonneg ..)) le_rfl)) (Terrain.unit_pos ..).le

end

abbrev Mirrors (T : Theatre h U y) (e : W.Emb m.outpost.sys) (A : I → Tokens)
    (P : T.Scores) (v : EchoScore S I W) :=
  ∀ᶠ i in U.f, T.atGlyph A P i = T.atGlyph A (hear e v) i

include d

lemma Medal.compare_plan (same : T.Mirrors e A T.plan j)
    {P : T.Scores} (p : Prized T.t T.d A P) (same' : T.Mirrors e A P k) :
    T.EpochNear A j k := by
  filter_upwards [d.plan_epoch p, T.d.epoch.eventually_iff.mp same,
    T.d.epoch.eventually_iff.mp same'] with i u v v'
  rw [← space_hear e]
  refine u.congr' ?_
  filter_upwards [v, v'] with n h h'
  rw [space, space, h, h']

end Theatre
end LatticeModifications.Inspector
end
end OAI.NumberTheory.Langlands
