module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio.Chute
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.PhysicalVenue

/-!
# Booths and supply
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.ArithmeticGeometry.Langlands OAI.NumberTheory.Langlands Digit _root_.Filter EN Real

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio

open Pricing Play Store Transport

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {I : Type} [Fintype I]

/-- Presentation lemma required. -/
def Flow (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
    (S : Study (F p)) (O : Set (BLine (F p))) (U : F p → DShell p D),
    GenOn S O U → IsOpen O → O ⊆ S.region →
    (∃ k, 0 ≤ k ∧ ∀ z, BLine.pt z ∈ O → BetweenOn 0 k (U z) (-logP p) 0) →
    (∀ z, BLine.pt z ∈ O → IsShell (U z)) →
    (∀ z w, BLine.pt z ∈ O → BLine.pt w ∈ O →
      (physical p D).cost (U z) = (physical p D).cost (U w)) →
      MovesOn S O U

def shelf (g : Grid p) : Shelf where
  price := g.price
  strict := g.strict
  pos := g.pos
  rational := g.rat
  small _ hx := (g.cover hx).imp fun _ h => h.1.le
  large x := by
    obtain ⟨_, _, h⟩ := g.cover (show 0 < max x 1 by positivity)
    exact ⟨_, (le_max_left ..).trans h⟩

def tagTrack (c : I → Shade) (a : ℝ) : Track I n :=
  fun i _ _ => a * sign (c i)

namespace Vendor

variable {V : Venue p} {A : Type} [Finite A] [Nonempty A] {b M : ℕ}
variable (m : Player p V.geo) (w : Wire p I b A)
variable {H : Hall p}
variable (c : I → Shade) (B : Gp p → Dress p I)
variable (d : Dial p (b * M)) (W : Bank p (b * M) I)
variable (e : Wire p I (b * M) (Fin M → A))

def sale : Booth p (St V.geo (Fin M → A)) where
  passive j z := push e (m.play (W j z))
  gram := d.gram b c
  plate g x r y := m.pads w (B g) (d.plate b c x r y)
  wallet := d.T.wallet d.t.D d.g

variable [PeriodAPI] {c B d W}

lemma grading (he : m.Aligns w e) (h : Chute H c B d W)
    (j : ℤ) {J : Type} [Fintype J] (g : J → Gp p) (z : J → F p)
    (k : ∀ i, H.root (g i) (z i)) :
    ∃ u, Toward ((sale m w c B d W e).start j z) u ∧
      Toward u ((sale m w c B d W e).finish (d.g.price j * d.σ) g) := by
  let L : Option J → Track I (b * M)
    | none => 0
    | some _ => line d c j
  let D : Option J → Dress p I
    | none => .refl _ _
    | some i => B (g i)
  convert m.grades w he D L (by
    rintro (_ | i)
    · exact Good.zero
    · exact line_good ..) using 4
  · funext i
    cases i with
    | none => simp [Booth.start, L, m.run_zero]
    | some i =>
      change push e (m.play (W j (z i))) = _
      rw [h.root j (k i), target, m.relabel _ (line_good d c j).reg.shell]
      rfl
  · funext i
    cases i with
    | none => simp [Booth.finish, L, m.pads_zero]
    | some i =>
      simp [Booth.finish, sale, L, D, Dial.plate, line]

lemma admits (flow : Flow p) (recognize : V.Recognizes m.model) (op : IsOpen H.ch.dom)
    (h : Chute H c B d W) (j) :
    ∀ x ∈ H.ch.dom, V.admits x ((sale m w c B d W e).passive j) := by
  refine recognize (ALab.ofFinite (Vec p (b * M) I)) e _ op (W j) ?_
  intro S O ho sub region reg
  obtain ⟨k, pos, bd⟩ := h.window j
  exact flow S O (W j) (h.gen j S O ⟨ho, sub, region, reg⟩) ho region
    ⟨k, pos, fun _ h => bd _ (sub h)⟩ (fun _ a => h.shell j (sub a))
    (fun _ _ a b => h.length j (sub a) (sub b))

lemma valid (he : m.Aligns w e) (h : Chute H c B d W) (hw : m.w = d.w)
    (hc : (∑ i, sign (c i) ^ 2) = 2 * d.T.q)
    (raw : Gp p → ℝ → St V.geo (Fin M → A))
    (marker : ∀ g r, 0 ≤ r → m.pads w (B g) (tagTrack c (r / d.R)) = raw g r)
    {S : Finset (QpBar p)}
    (bundle : ∀ g g' : Gp p, (∀ x ∈ S, g x = g' x) → (B g).act b = (B g').act b)
    {η cost D : ℝ} (hD : 4 * d.t.D ≤ D)
    (near : (d.gram b c).eval 1 1 (-1) ≤ η ^ 2)
    (budget : ∀ j, d.T.wallet d.t.D d.g j ∈ Set.Icc 0 cost) :
    (sale m w c B d W e).Valid H.ch H.c H.low H.high D (shelf d.g) d.σ raw S
      (Dial.limit I d.T.q (b * M)) η cost := by
  refine ⟨?_, ?_, ?_, ?_, ?_, d.rr b c hc, near, d.pp b c, d.yy b c,
          grading m w e he h, ?_, ?_, ?_, budget⟩
  · intro g
    simp [sale, Dial.plate, m.pads_zero]
  · intro g g' x
    exact m.pads_together w (B g) (B g') (d.tiled b c x 0 le_rfl)
      (by simpa [Dial.plate] using (d.base_together (I:=I) b x))
  · intro g a r y a' r' y' hy hy'
    exact (m.dist_pads w (B g) (d.tiled b c a r hy) (d.tiled b c a' r' hy')).trans
      (by rw [hw, d.plate_sub, ←d.eval]; rfl)
  · intro g r hr
    rw [←marker g r hr]
    refine congrArg (m.pads w (B g)) ?_
    simp only [Dial.plate, zero_smul, zero_add, add_zero]
    funext i j u
    simp [Dial.hot, tagTrack]
    ring
  · intro g g' k
    funext a r y
    exact m.pads_congr w _ _ (bundle _ _ k) _
  · intro j z hz
    simp only [sale]
    have s := (Good.zero (p:=p) (I:=I) (n:=b * M)).reg.shell
    rw [sheet_zero] at s
    rw [←push_zero _ e, dist_push, ←m.std, m.dSq (h.shell j hz) s, hw]
    exact h.cap j hz
  · intro j z w hz hw k
    simp only [sale]
    rw [h.agree j hz hw k]
  · intro j z hz k
    simp only [sale]
    rw [dist_push, m.dSq (h.shell j hz) (h.shell _ hz), hw]
    exact h.discount j b hz (Deep.mono k (min_le_min hD le_rfl))

end Vendor

variable {ι : Type} [Fintype ι] {dim : ι → ℕ}
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
open LinearAlgebra.Langlands.MatrixTape LinearAlgebra.Langlands.MatrixTape

/-- Correct identification with the requested marker lines. -/
structure Wired (f : Frame p dim L) (c : I → Shade) (B : Gp p → Dress p I)
    (q : ℝ) : Prop where
  signs : (∑ i, sign (c i) ^ 2) = 2 * q
  bundle (b) : ∃ S : Finset (QpBar p), ∀ g g' : Gp p, (∀ x ∈ S, g x = g' x) →
    (B g).act b = (B g').act b
  marker (V : Venue p) (m : Player p V.geo) (u : Post dim L) (hu : Isometry u)
      (b M : ℕ) (hb : 0 < b) (hM : 0 < M) :
    ∃ w : Wire p I b (Shape dim → Word L b), ∀ g r, 0 ≤ r →
      m.pads w (B g) (tagTrack c (r / rawDen p (b * M) m.w q)) = f.raw V u b M g r

open Topology

private lemma fine_grid (p : ℕ) [Fact p.Prime] (C : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ C * (8 * δ) ≤ η ^ 2 ∧
      ∃ g : Grid p, 1 - 1 / g.r ^ 4 ≤ δ := by
  have k : ∀ᶠ δ in 𝓝 (0:ℝ), δ < 1 ∧ C * (8 * δ) < η ^ 2 :=
    (gt_mem_nhds zero_lt_one).and
      (((tendsto_id.const_mul 8).const_mul C).eventually (gt_mem_nhds (by simp; positivity)))
  obtain ⟨δ, δ0, δ1, kδ⟩ := ((eventually_mem_nhdsWithin.and
    (k.filter_mono nhdsWithin_le_nhds)) :
      ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ∈ Set.Ioi 0 ∧ _).exists
  refine ⟨δ, δ0, δ1.le, kδ.le, ?_⟩
  have k : ∀ᶠ r : ℝ in 𝓝[>] 1, 1 - 1 / r ^ 4 < δ := by
    have h : ContinuousAt (fun r : ℝ => 1 - 1 / r ^ 4) 1 := by fun_prop (disch:=norm_num)
    exact h.continuousWithinAt.eventually (gt_mem_nhds (by simpa using (δ0 : 0 < δ)))
  obtain ⟨r, r0, h⟩ := (eventually_mem_nhdsWithin.and k).exists
  obtain ⟨g, rfl⟩ := make_grid p (by exact_mod_cast (Fact.out:p.Prime).one_lt) r0
  exact ⟨g, h.le⟩

private lemma small_ratio {b : ℕ} (hb : 0 < b) (x : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ M : ℕ in atTop, x / ((b * M:ℕ):ℝ) ≤ δ := by
  simp only [Nat.cast_mul]
  exact (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))).eventually (ge_mem_nhds hδ)

/-- From normalized-angle displays, the price estimate. -/
theorem Supplied.works [PeriodAPI] (flow : Flow p) {f : Frame p dim L}
    {c : I → Shade} {B : Gp p → Dress p I} {T : Tariff}
    (sup : Supplied c B T) (w : Wired f c B T.q) :
    Works Venue.Physical f T.k T.sharp := by
  obtain ⟨cut, low, D, s⟩ := sup
  refine ⟨cut, low, fun b hb => ?_⟩
  obtain ⟨S, bundle⟩ := w.bundle b
  refine ⟨S, fun ε η hε hη => ?_⟩
  obtain ⟨δ, δ0, δ1, near, g, mesh⟩ := fine_grid p (Fintype.card I / (2 * T.q)) hη
  obtain ⟨a, clear⟩ := g.clears
  obtain ⟨d, hd⟩ := exists_nat_gt (max (max 1 D) (max (b / δ) ((3 * T.E / (2 * T.q * log p)) / ε)))
  obtain ⟨⟨d1, dD⟩, db, de⟩ := (show ((1:ℝ) ≤ d ∧ D ≤ d) ∧ _ from
    by simpa only [max_le_iff] using hd.le)
  have dp : 0 < d := by exact_mod_cast zero_lt_one.trans_le d1
  let t (i : g.Piece) : Taper := ⟨a, _, d1.trans (g.depth_le d i), g.depth_rat d i⟩
  have td (i) : (d:ℝ) ≤ (t i).D := g.depth_le _ _
  obtain ⟨depth, hdepth⟩ := (Set.finite_range (fun i => 4 * (t i).D)).bddAbove
  filter_upwards [eventually_gt_atTop 0, eventually_all.mpr
    (fun i => small_ratio hb (t i).band δ0)] with M hM small
  obtain ⟨high, hi⟩ := (eventually_all.mpr (fun i =>
    s (b * M) g (t i) clear (dD.trans (td i)))).exists
  refine ⟨shelf g, Dial.limit I T.q (b * M), high, depth, ?_⟩
  rintro ch good u hu V ⟨m₀, rate, mok, recog⟩ σ hσ
  let m : Player p V.geo := ⟨m₀, rate, mok⟩
  have := m.valid.pos
  have := logP_pos p
  have := T.pos
  obtain ⟨i, k, kRat⟩ := g.calibrate dp (show
    0 < logP p * rawDen p (b * M) m.w T.q / σ by unfold rawDen; positivity)
  let d₀ : Dial p (b * M) := ⟨g, t i, T, m.w, σ, k, clear, m.valid.pos, hσ, by positivity, kRat⟩
  obtain ⟨wire, marker⟩ := w.marker V m u hu b M hb hM
  obtain ⟨W, hW⟩ := Display.chute (d:=d₀) (hi i ch good)
  obtain ⟨e, he⟩ := m.aligns wire M
  have deep : (b:ℝ) / d₀.t.D ≤ δ :=
    (div_le_iff₀ d₀.t.dp).mpr ((div_le_iff₀' δ0).mp (db.trans (td i)))
  exact ⟨Vendor.sale m wire c B d₀ W e,
    Vendor.valid m wire e he hW rfl w.signs _ marker bundle
      (hdepth (Set.mem_range_self i)) ((d₀.close c δ0 δ1 mesh deep hb (small i)).trans near)
      (T.budget _ g d₀.t.dp hε (de.trans (td i))),
    Vendor.admits m wire e flow recog good.isOpen hW⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio
