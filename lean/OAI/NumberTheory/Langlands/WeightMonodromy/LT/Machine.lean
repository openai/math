module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Detector
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Tracks
public import OAI.NumberTheory.Langlands.WeightMonodromy.Vertical.Spread
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Field
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Calibration
import OAI.NumberTheory.Langlands.Panel.PanelRelabel

/-!
# The detector

Promotes frame support, tile crossings and vertical scenes to the
finite detection rule, by calibrating and playing.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT

open ArithmeticGeometry.Langlands

open _root_.Filter Real Panel Word Vertical

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {G : Type} [Group G] [TopologicalSpace G]

variable (c : Codec E K)

section Absolute

variable (R : Rows G K) (φ : G) (k : ℕ) (ε δ : ℝ)

private def Works (t : Clock) : Prop :=
  ∃ p : ℕ, ∀ {C D : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    [Abel D] [Measured D] [LengthComplete D] {X : C}
    (P : Panel (Marked R φ t.n p) C D), P.Sparse → P.rate = t.rate K →
  ∀ {H : ℝ} {j : ℕ}, 0 ≤ H → H + t.M*t.b < t.n * log c.base →
    Diagram c R φ X k t.n j t.eta ε δ t.L H →
    Seen c (minpoly K (R.act φ)) t.n j (t.M*t.b) (H+t.M*t.b)

variable [BookAPI] [EvalAPI] [CopyAPI]

private theorem works {F T} (frame : FrameRule c R k F) (hT : 0 ≤ T) (cross : Tile.Cross.{0} T)
    (he : 0 < ε) (gap : Play.ThinGap R φ δ ε) :
    ∀ᶠ t in future, Works c R φ k ε δ t := by
  obtain ⟨U, d, -, alt⟩ := collision_or_replay c R φ
  filter_upwards [Clock.ready c R frame he hT cross, Clock.M_limit.eventually (eventually_ge_atTop U),
    Clock.bits (K := K) d he, (Clock.repair_fee (K := K) U).small he]
    with t ok large bits fee
  refine ⟨t.b-d, ?_⟩
  intro C D _ _ _ _ _ _ X P sp rate H j hH less diagram
  have down := mul_le_mul_of_nonneg_right large (Nat.cast_nonneg t.b)
  rcases alt j t.b t.n t.bn bits.1 t.L H t.pos hH ((add_le_add le_rfl down).trans_lt less)
    with seen|⟨⟨replay⟩⟩
  · exact fun i => (seen i).mono down (add_le_add le_rfl down)
  · let s : Play c R φ _ k t.n j t.eta ε δ t.L H t.b (t.b-d) _ t.n P := {
      toDiagram := diagram
      sparse := sp
      ready := ok _ rate sp.left
      repair := rate.symm ▸ fee
      short := Nat.sub_le ..
      data := rate.symm ▸ bits.2
      replay := replay }
    exact (s.impossible gap).elim

end Absolute

variable {F : Type} [Field F] [NumberField F] (R : Rows (AbsGal F) K) (v : FinPlace F)
  (δ : ℝ)

private def Result (t : Clock) : Prop :=
  ∀ y, Warm c (scan R) t.M t.n t.b y t.L →
    let fits (H : ℝ) := H + t.M*t.b < t.n * log c.base
    let seen (H : ℝ) j := Seen c (minpoly K (R.act v.aFrob)) t.n j (t.M*t.b) (H+t.M*t.b)
    (fits t.L → ∀ j ≤ lag R v.aFrob, seen t.L j) ∧
    ∀ z w H, Season c (scan R) z w t.L H (δ * (2*w)) →
      t.M ≤ w → y+w ≤ z → z+w ≤ t.n → 0 ≤ H → fits H →
      ∃ j : ℕ, |y+j*log v.q-z| ≤ w ∧ seen H j

private theorem result [BookAPI] [EvalAPI] [CopyAPI]
    (frames : ∀ k, ∃ f, FrameRule c R k f)
    (pad : SparsePadding.{0}) {T} (hT : 0 ≤ T) (cross : Tile.Cross.{0} T)
    (rich : (board R v).RichSpread)
    (hδ : 0 ≤ δ) (sharp : δ * Fintype.card R.ι < 1) :
    ∀ᶠ t in future, Result c R v δ t := by
  obtain ⟨k, basis⟩ := R.col_frame_basis
  obtain ⟨f, frame⟩ := frames k
  obtain ⟨ε, he, gap⟩ := Play.exists_thin (φ := v.aFrob) (δ := δ) (R := R)
    ((mul_comm _ _).trans_lt sharp)
  obtain ⟨d, hd, supply⟩ := rich (k+1)
  obtain ⟨D, late⟩ := supply ε he
  filter_upwards [works c R v.aFrob k ε δ frame hT cross he gap,
    Clock.tiny, Clock.next.eventually late, Clock.M_limit.eventually (eventually_ge_atTop D),
    Clock.window_fee d he,
    Clock.M_limit.eventually (eventually_ge_atTop (lag R v.aFrob * log v.q + d))]
    with t ok small supply lateD fee wide y warm
  obtain ⟨p, hp⟩ := ok
  let Ω := Marked R v.aFrob t.n p
  let := Fintype.ofFinite Ω
  obtain ⟨s, rate, spread⟩ := supply (Ω × Book.Pad Ω) _ (t.rate_pos (K := K))
  have sp := s.panel.sparse_left pad
  let V : Venue c R v k t.n d t.eta ε y t.L s.X :=
    ⟨s.scene, s.single, basis, hd, small, t.eta_pos, t.eta_le, warm.tee hd wide fee⟩
  refine ⟨fun lt j hj => hp _ sp rate t.pos lt (V.fixed hδ j hj).some, ?_⟩
  intro z w H season hw hz hn hH lt
  have le : δ ≤ 1 := (le_mul_of_one_le_right hδ
    (by exact_mod_cast Fintype.card_pos (α := R.ι))).trans sharp.le
  obtain ⟨j, stride, ⟨diagram⟩⟩ := V.moving spread hδ le (lateD.trans hw) hz hn season
  exact ⟨j, stride, hp _ sp rate hH lt diagram⟩

private theorem extract (ok : ∀ᶠ t in future, Result c R v δ t) :
    ∃ M, Rule c (scan R) (minpoly K (R.act v.aFrob)) (log v.q) δ M := by
  obtain ⟨M, one, all⟩ := ((eventually_ge_atTop 1).and (eventually_comap.mp ok)).exists
  exact ⟨M, {
    safe := one
    fixed := by
      intro n b y L w lt
      let t : Clock := ⟨M, one, n, b, w.depth, w.large, L, w.pos, w.cheap⟩
      exact (all t rfl y w).1 lt
    moving := by
      intro n b y L w z h H season hw hz hn hH lt
      let t : Clock := ⟨M, one, n, b, w.depth, w.large, L, w.pos, w.cheap⟩
      exact (all t rfl y w).2 z h H season hw hz hn hH lt
  }⟩

/-- All row frames satisfy the quantitative support rule. -/
@[expose] def Frames : Prop :=
  ∀ {E K : Type} [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {G : Type} [Group G] [TopologicalSpace G]
    (c : Codec E K) (R : Rows G K) (k : ℕ),
    ∃ f, FrameRule c R k f

theorem detector_of [BookAPI] [EvalAPI] [CopyAPI] (frames : Frames)
    (pad : SparsePadding.{0}) (cross : ∃ T, 0 ≤ T ∧ Tile.Cross.{0} T)
    (spread : SpreadAPI) : Detector := by
  rintro F E K _ _ _ _ _ _ _ c R v reg δ hδ sharp
  have fit : Fit R {v} :=
    ⟨Set.finite_singleton _, Set.singleton_nonempty _, reg.finite,
      fun w eq i hi => reg.good i (by
        obtain rfl := Set.mem_singleton_iff.mp eq
        exact Subtype.ext hi)⟩
  obtain ⟨_, hT, cross⟩ := cross
  exact extract c R v δ (result _ _ _ _ (frames c R) pad hT cross (spread.rich fit) hδ sharp)

end OAI.NumberTheory.Langlands.WeightMonodromy.LT
