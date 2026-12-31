module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stem.Sweep
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Rotation
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Plumb
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Whir
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Rosy
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Firm.Gravity

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stem

/-! ## Readout -/

public section

open AG Space Wall Shape _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d}
  (p : Stem H)

open Bill Ground
local notation "T" => H.step d
local notation "g" => GD.Pixel.inc T ≫ Y.special.base
local notation "W" => S.Wing O.level

lemma key_last :
    p.key d T ≫ R.pick Sum.inl =
      ((p.source T ≫ ofPoint p.mast) ≫ squall _) ≫ R.meadowFlat W := by
  apply hom_ext
  intro A x
  rw [comp_app, comp_app, meadowFlat_app]
  exact Prod.ext rfl (funext fun i => p.w_eval _ i)

lemma reed_last :
    (p.source T ≫ ofPoint p.mast) ≫ reedY _ =
      (p.wide T ≫ (g)) ≫ wing p.center := by
  have data' : _ = p.enter ≫ _ := p.data.symm
  rw [reedY, Category.assoc, ← Category.assoc (ofPoint _), data',
    Category.assoc p.enter, ← Category.assoc, p.access_path]
  simp only [Category.assoc, ← data_sp]

variable
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  [ChartDimAPI R.k] [ECyAPI R.k]
  [FlatAPI R.k] [FlatCyclesAPI R.k] [CarrierAPI R.k]
  [ChowModelAPI R.k] [ChowPointAPI R.k] [LocalDegreeAPI R.k] [Basis R.toGround]
  [TotalChowAPI R.k] [EulerOnAPI R.k] [WhirAPI S]

lemma readout (hy : Y.Firm d) (h : p.Wick) (hH : H.Proper (S.overhead O.level))
    (w : S.Whir (g))
    (z : ECy s.space (S.overhead O.level + d))
    (u : (T).space R.home) (hu : (T).inc.app u = p.root.pt) :
    S.wingNumber (g) (hH.harvest z) u = (p.vase hy h).budget (p.pane z) := by
  let x : p.span T R.home := ⟨(u,p.z),hu⟩
  let f := p.source T ≫ ofPoint p.mast
  have e : spot x ≫ f ≫ squall _ = R.meadowZero _ := by
    rw [spot_comp]
    change spot (p.squalls.app p.site) = _
    rw [p.squalls_start]
    exact hom_ext fun _ _ => funext fun _ => map_zero (core.map _ _).hom
  have ec : (g).app ((p.wide T).app x) = p.center := by
    change Y.special.base.app ((T).inc.app u) = _
    rw [hu]
    exact p.root.low.symm
  have v := p.wide_chart T hy
  have := ChartChowAPI.good v.domain
  have hk := p.sweep hy h hH z (spot x) rfl
  have k := knot_pick hk _ (kept_last W d)
  rw [p.key_last] at k
  have r := (knot_exchange _ f _ e _ _).mp
    ⟨k.1.of_comp, (R.degree_flat _ k.1.of_comp _).trans k.2⟩
  dsimp only [f] at r
  rw [p.reed_last] at r
  have ww := (S.whirLaw _).chart w v (hH.harvest z) x
  rw [ec] at ww
  exact ww.trans r.2

end

/-! ## Light -/

public section

open AG Space Wall Shape _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel} {d : ℕ} {H : Hasse s d}
  (p : Stem H)
  [ChartDimAPI R.k] [Clearance R.toGround] [MeadowQP R.toGround]

open Bill Ground

lemma rosy_cost (hy : Y.Firm d) (sel : Y.Selects s) (h : p.Wick)
    (u : (H.step d).space R.home) (hu : (H.step d).inc.app u = p.root.pt)
    (P : Bulb.Relay p.raw) (w : P.Works) :
    0 < P.cost := by
  let x : p.span s R.home := ⟨((GD.Pixel.narrow (H.sub d)).app u,p.z),hu⟩
  have v := p.wide_chart s hy
  have c := s.space_charted hy.sp
  have := v.charted.quasiSober
  obtain ⟨a,m,l⟩ := pt_exists_isMin (bpt (spot x))
  apply rosy P (p.vase hy h) w (ptMap (p.low s) a)
  · have e := ptMap_mono (p.low s) l
    rw [← bpt_comp] at e
    exact e
  · change _ ≤ dimCl (ptMap (p.low s) a)
    rw [dimCl_of_closedEmbedding (p.low_closed s hy).pt,
      ← v.charted.dimCl_etale c v.etale a,
      hy.whole_pure sel _ ((v.charted.min_etale c v.etale a).mpr m)]
    rw [Bulb.J, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    exact le_rfl
  · apply (p.pane_sel hy (ptMap (p.low s) a)).mpr
    rw [← ptMap_comp, ← (p.span_sq s).w, ptMap_comp]
    exact s.mem _

omit [ChartDimAPI R.k] [Clearance R.toGround] [MeadowQP R.toGround] in
lemma lit (h : p.Wick) (P : Bulb.Relay p.raw) (w : P.Works) :
    ∃ l : Lantern H, l.root = p.root ∧ l.credit = P.cost / (P.q : ℝ)^d := by
  refine ⟨⟨p,P,w,?_⟩,rfl,rfl⟩
  exact h.isolated

variable
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k]
  [ECyAPI R.k]
  [FlatAPI R.k] [FlatCyclesAPI R.k] [CarrierAPI R.k]
  [ChowModelAPI R.k] [ChowPointAPI R.k] [LocalDegreeAPI R.k] [Basis R.toGround]
  [TotalChowAPI R.k] [EulerOnAPI R.k] [WhirAPI S]
  [Slick R.k] [AngleLaw R] [WingIsolation R] [RoomLaw R] [Bulb.API R.toGround]

lemma lights [Finite σ] (hy : Y.Firm d) (sel : Y.Selects s)
    (hH : H.Proper (S.overhead O.level)) (still : StillCenter s)
    (wh : S.Whir ((H.step d).inc ≫ Y.special.base)) :
    Lights hH := by
  let := Fintype.ofFinite σ
  intro x u hu
  have m : point x.pt ⊥ ∈ (H.step d).set := by
    rw [← hu, ← ptMap_point]
    exact (H.step d).mem _
  obtain ⟨p,rfl,h⟩ := wick hy hH still x m
  obtain ⟨P,w,hw⟩ := Bulb.API.relay (p.vase hy h)
  obtain ⟨l,r,fee⟩ := p.lit h P w
  have pos := p.rosy_cost hy sel h u hu P w
  have qp : 0 < P.q := pow_pos (Fact.out (p := Nat.Prime R.p)).pos _
  refine ⟨l,r,by rw [fee]; positivity,fun z hz => ?_⟩
  rw [fee, p.readout hy h hH wh z u hu]
  obtain ⟨a,ha⟩ := p.lands hy h hz
  rw [div_eq_iff (by positivity), mul_comm]
  have eq := hw _ _ ha
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at eq
  exact_mod_cast eq

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Stem
