module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.FieldTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LimitTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.MaskLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.CostBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LowerSemicontinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDepthIntegrability
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.TemperatureLimit
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.EstimateTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Packing
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ChordRegularity
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropCross
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.MatrixTransfer


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT ThetaGates GateCosts SurfaceMetric LocalCusp SurfaceEnergy Filter
open scoped Alphabet NNReal ENNReal UpperHalfPlane MatrixGroups

section
variable [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  [F.Admit Bool] (l : Level) [Alphabet l.S] [Alphabet l.A] (n : ℕ)

variable {F l n} {R : LevelThreeModel} {r : Roof R.p} {b : Frame} {H J : ℝ}

omit [F.Admit Bool] [Alphabet l.S] [Alphabet l.A] in
private lemma chart_control [ThermalInput.Bottoms] [Grids] : ChartControl F l n where
  turn b b' γ D hb := by
    obtain ⟨a⟩ := Grids.carry l _ _ _ hb
    let M : l.A ≃+ l.A :=
      { LPerm _ γ with
        map_add' := fun x y => Matrix.mulVec_add (LZ _ γ) x y }
    let h := ThermalInput.Bottoms.laws F n l.F l.A Bool D.coe_nonneg
    refine ⟨a, h.transport _ a.e (fun x => red l.N (a.t x)) M ?_⟩
    intros
    rw [a.pixel,a.wire,add_comm]
    rfl

private lemma steadied (s : Start F l n r b H J) (lamp : FocusLaws F l n) :
    (∀ D z w, dist (sail s D z) (sail s D w) ≤ dist (s.ψ D z) (s.ψ D w)) ∧
    Steady (sail s) := by
  let g (D : ℝ≥0) :=
    focus F l n b ∘ (direction F l n D).flow (duration D) ∘
      (fun x => x ⊠ F.blank n l.A D)
  have hl (D) : LipschitzWith 1 (g D) := .of_dist_le_mul fun x y => by
    simp only [g, Function.comp_apply, (lamp.isometry b).dist_eq, NNReal.coe_one, one_mul]
    exact ((direction F l n D).dist_flow_le ..).trans_eq (dist_pack_right ..)
  have con D z w : dist (sail s D z) (sail s D w) ≤ dist (s.ψ D z) (s.ψ D w) := by
    simpa using! (hl D).dist_le_mul (s.ψ D z) (s.ψ D w)
  refine ⟨con, ?_⟩
  change Steady (fun D => g D ∘ s.ψ D)
  constructor
  · intro D
    exact (s.steady.holds D).thenLocal (hl D).locallyLipschitz
  · intro c z hz
    obtain ⟨U,hU,L,a,ha,h⟩ := s.steady.charts c z hz
    refine ⟨U,hU,L,a,ha,fun D => ?_⟩
    simpa using! (hl D).holderWith.comp_holderOnWith (h D)
  · obtain ⟨L,h⟩ := s.steady.oscillation
    exact ⟨L,fun D z w => (con D z w).trans (h ..)⟩
  · intro m hm
    let := m.replaceTopology hm
    intro ht
    obtain ⟨L,a,ha,h⟩ := s.steady.bound m hm ht
    refine ⟨L,a,ha,fun D => ?_⟩
    simpa using (hl D).holderWith.comp (h D)

private lemma sail_laws [Coupon] [F.MatchedTemperature] [FieldRecovery.Arch.{1,1}] [CoverTransportLaws]
    (s : Start F l n r b H J) (lamp : FocusLaws F l n) : CoverFieldLaws s where
  contraction := (steadied s lamp).1
  steady := (steadied s lamp).2
  setup D := by
    have h := s.steady.holds D
    have hb : Hold (board s D) :=
      h.thenLocal (isometry_pack_right (F.blank n l.A D)).lipschitzWith.locallyLipschitz
    have d := CoverTransportLaws.slide _ hb (direction F l n D) (duration D)
    refine ⟨FieldRecovery.Arch.post h (fun _ x => x ⊠ F.blank n l.A D) (.const _)
      (fun _ => isometry_pack_right _) (fun _ => StateCross.wMap_right PreservesInterpolation.wMap_pack _),
      d, (FieldRecovery.Arch.post d.hold (fun _ => focus F l n b) (.const _)
      (fun _ => lamp.isometry b) (fun _ => lamp.w b)).trans_le d.bound⟩
  sheets γ τ₀ hc τ ht b' hb D w g hg := by
    subst τ
    obtain ⟨g₀,hg₀,-⟩ := Coupon.gates b w τ₀
    dsimp only
    have key := (Coupon.flat F n l).routed b b' w w γ hb τ₀ g₀ g hg₀ hg 0 D
    rw [← s.core D τ₀ hc w g₀ hg₀] at key
    refine ⟨key,?_⟩
    simp only [sail, Function.comp_apply]
    rw [lamp.route γ b b', ← key]
    congr 1
    rw [← Ray.flow_map _ (isometry_run _)]
    rw [board, run_par, run_id]
    rfl

omit [F.Admit Bool] [Alphabet l.S] [Alphabet l.A] in
private lemma freewheel (D : ℝ≥0) :
    loopKnot F n Bool D (0 : l.F → l.A) = bar l F n 0 D := by
  have h : GateCosts.offset Bool (0 : l.F → l.A) =
      (Equiv.refl l.F).prodCongr (Equiv.refl _) := by
    apply Equiv.ext
    rintro ⟨x,a,j⟩
    simp [GateCosts.offset]
  rw [loopKnot,h,map_reader]
  rfl

/-- For anchor control we need no chart approximation or large k. -/
private lemma bounded [Coupon] [F.MatchedTemperature] [ThermalInput.Bottoms] (s : Start F l n r b H J)
    (law : CoverFieldLaws s) (lamp : FocusLaws F l n)
    (hc : ∃ τ, inCore H τ) :
    ∃ C, ∀ D z, dist (sail s D z) (basePage F l n D) ≤ C := by
  obtain ⟨τ,hτ⟩ := hc
  obtain ⟨g,hg,-⟩ := Coupon.gates b l.half τ
  obtain ⟨T,ht⟩ : ∃ T, ∀ D, dist (s.ψ D (view r τ)) (bar l F n 0 D) ≤ T := by
    obtain ⟨C,-,h⟩ := (modest_readers (F := F) (n := n) 1).compact
      (show IsCompact ({g,1}) by simp)
    have hm D : bar l F n 0 D ∈ readers F n l.F l.Wire 1 :=
      ⟨-D,0,1,by simp,by simp,by simp,rfl⟩
    refine ⟨_,fun D => le_trans ?_ (h g (by simp) 1 (by simp) _ (hm D))⟩
    rw [travel_one, ← s.core D τ hτ _ _ hg]
  obtain ⟨L,hL⟩ := law.steady.oscillation
  refine ⟨L + (T + _),fun D z => (dist_triangle _ (sail s D (view r τ)) _).trans <|
    add_le_add (hL ..) <| (dist_triangle ..).trans (add_le_add ?_ (lamp.knot_bound b D 0).le)⟩
  have k := (ThermalInput.Bottoms.laws F n l.F l.A Bool D.coe_nonneg).knot 0 (.refl _) 0
  simp only [sail, Function.comp_apply, board]
  rw [← lamp.unpack, ← k, (lamp.isometry b).dist_eq, freewheel]
  refine ((direction F l n D).dist_flow_le _ _ _).trans ?_
  rw [dist_pack_right]
  exact ht D

variable {a : Frame} {τ : ℍ} {β : Plane ℝ} {k Z : ℝ}

private lemma motion [ThermalInput.Bottoms] [CenterMap.{1,1}] [QuantumKnots]
    (lamp : FocusLaws F l n) (guide : ChartControl F l n)
    (γ : SL(2,ℤ)) (hb : refract γ b = a)
    (D : ℝ≥0) (v : Voyage τ β k Z (l.starts a τ)) :
    focus F l n a ((inFrame F l n b a γ D).flow (duration D)
      (ThetaGates.center (loops F n D v) ⊠ F.blank n l.A D)) =
      ThetaGates.center (pages F n D v) := by
  obtain ⟨d,he⟩ := guide.turn b a γ D hb
  let q ζ f := red l.N (v.knot ζ f)
  obtain ⟨_,_,_,h,he₁,_,he₂,_⟩ :=
    (ThermalInput.Bottoms.laws F n l.F l.A Bool D.coe_nonneg).boundary
      (fun x => -red l.N (d.t (d.e.symm x))) (LPerm _ γ) q
      (.inl (QuantumKnots.well F n D v))
  rw [he₁] at he₂
  unfold loops
  rw [he, duration, he₂, CenterMap.map (lamp.w a) h]
  congr 1
  funext ζ
  exact lamp.unpack a D (q ζ)

private lemma sail_near [ThermalInput.Bottoms] [CenterMap.{1,1}] [QuantumKnots]
    (lamp : FocusLaws F l n) (guide : ChartControl F l n)
    (s : Start F l n r b H J) (law : CoverFieldLaws s)
    (γ : SL(2,ℤ)) {τ₀ : ℍ} (hτ : inCore H τ₀)
    (ht : γ • τ₀ = τ) (ha : refract γ b = a)
    {v : Voyage τ β k Z (l.starts a τ)}
    {C} (D) (cv : Seat F n v C D) :
    dist (turn F l n (LPerm _ γ) (sail s D (view r τ₀))) (ThetaGates.center (pages F n D v)) ≤
      F.unit n * C := by
  obtain ⟨w,g,hg,d⟩ := cv
  rw [(law.sheets γ _ hτ _ ht _ ha D w g hg).2, ← motion lamp guide γ ha D v,
    (lamp.isometry a).dist_eq]
  refine (Ray.dist_flow_le ..).trans ?_
  rw [dist_pack_right,dist_comm]
  exact d

open scoped Topology in
private lemma dock [Coupon] [F.MatchedTemperature] [ThermalInput.Bottoms] [FieldRecovery.Cloud.{0,1}] [FieldRecovery.Stock] [Hoist] [DigitLimitLaws]
    (s : Start F l n r b H J) (law : CoverFieldLaws s) (lamp : FocusLaws F l n)
    (hc : ∃ τ, inCore H τ) :
    ∃ d : Dock s, ∀ {w} {x}, Tendsto x F.u (𝓝 w) →
      F.Paint n (fun j => sail s (depth F j) (x j)) (d.field w) := by
  let := FieldRecovery.reference r.cap.X
  have ht := FieldRecovery.tame r.cap.X
  have := Hoist.cap_conn r.cap
  obtain ⟨C,α,ha,h⟩ := law.steady.bound _ rfl ht
  have bnd := bounded s law lamp hc
  obtain ⟨M,hm⟩ := bnd
  have near z j :
      dist (sail s (depth F j) z) (((carton F l).obj n).o j) ≤
        M + F.unit n * √(2 * width Bool) :=
    (dist_triangle ..).trans (add_le_add (hm _ _) (lamp.offset _).le)
  have cost D hd := (law.setup D).2.2.trans ((law.setup D).1.trans_le (s.budget D hd))
  obtain ⟨g,hg,hcost,lim⟩ := paint_field F (carton F l) n lamp.pilot.choose ha
    (fun j => h (depth F j)) _ (near (view r UpperHalfPlane.I))
    (((DigitLimitLaws.infinity F).eventually (eventually_gt_atTop 0)).mono fun _ => cost _)
  exact ⟨⟨g,ht.hold_iff.mpr ⟨_,α,ha,hg⟩,⟨M,hm⟩,fun _ => lim tendsto_const_nhds,hcost⟩,lim⟩

private lemma falls_through (kills : ∃ w : l.Half, CuspControl r b w) :
    r.ψ.ker ≤ (tiller F l R).ker := by
  rintro δ hd
  let γ := R.gamma.symm δ
  have : γ ∈ R.kernel r := (show R.gamma γ ∈ r.ψ.ker by simpa [γ] using hd)
  obtain ⟨w,h⟩ := kills
  have hperm : l.faceChange b b γ = 1 := (h γ this).1
  have hlabel : (LPerm _ γ.val : Equiv.Perm l.S) = 1 := by
    refine Equiv.ext fun x => ?_
    have e := DFunLike.congr_fun hperm (l.unpack b (x,false))
    simp [Level.faceChange] at e
    exact e
  change transport F l (LPerm _ γ.val) = 1
  rw [hlabel,map_one]

variable (hc : Coast R.g R.p)

private lemma disembark (s : Start F l n r b H J) (d : Dock s)
    (hp : TransportedCoverField hc r (tiller F l R)) :
    ∃ q : Landing hc s, q.dock = d ∧
      (∀ z, dist (q.dock.field z) (q.f z) < 1) ∧
      cost q.f ≤ cost q.dock.field + ENNReal.ofReal (1/F.k) := by
  have pos := one_div_pos.mpr F.k_pos
  obtain ⟨f,hf,hn,budget⟩ := hp.close _ d.hold (1/2) (1/F.k) (by norm_num) pos
  have near z := (hn z).trans_lt (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨⟨d,f,hf,fun z => (near z).le,?_,hp,hp.lifts.some⟩,rfl,near,budget⟩
  exact budget.trans (add_le_add le_rfl <| ENNReal.ofReal_le_ofReal <|
    le_mul_of_one_le_left pos.le (by exact_mod_cast Nat.card_pos))

private lemma landing [CoverTransportLaws]
    (s : Start F l n r b H J) (d : Dock s) (wire : IsometricDigitMaps F l)
    (kills : ∃ w : l.Half, CuspControl r b w) :
    Nonempty (Landing hc s) := by
  have hp := CoverTransportLaws.pylon hc r (tiller F l R) (fun _ => wire.wet _)
    (falls_through kills)
  exact ⟨(disembark hc s d hp).choose⟩

variable {hc}

private lemma allowance {s : Start F l n r b H J}
    (p : Landing hc s) (hJ : 0 ≤ J) :
    (Expo.shore R.g hc).cash (psi p) ≤ J + 1/F.k := by
  obtain ⟨-,-,cf,-,-,c⟩ := p.pylon.split p.loaf _ p.regular
  have h := cf.trans (p.budget.trans (add_le_add_left p.dock.budget _))
  rw [c] at h
  have hk : 0 ≤ gross r (1/F.k) :=
    mul_nonneg (by positivity) (one_div_nonneg.mpr F.k_pos.le)
  have hp : (1:ℝ) ≤ Nat.card (deck r.b) := by exact_mod_cast Nat.card_pos
  refine (mul_le_mul_iff_right₀ (zero_lt_one.trans_le hp)).mp ?_
  rw [mul_add]
  have hg : 0 ≤ gross r J := mul_nonneg (by positivity) hJ
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hg hk)).mp
  rwa [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_add hg hk]

private lemma rubber [Triad] [Grids]
    {s : Start F l n r b H J} (p : Landing hc s) (y : box F l) (C : ℝ)
    (hd : ∀ (γ : SL(2,ℤ)) τ₀, inCore H τ₀ → γ • τ₀ = τ → refract γ b = a →
      dist (transport F l (LPerm _ γ) (p.dock.field (view r τ₀))) y ≤ C)
    (γ : SL(2,ℤ)) (τ₀ : ℍ) (hτ : inCore H τ₀)
    (ht : γ • τ₀ = τ) (ha : refract γ b = a) :
    dist (transport F l (LPerm _ γ) (psi p τ₀)) y ≤ C + 1 := by
  let t := (transport F l).comp (LPerm _)
  change dist (t γ (psi p τ₀)) y ≤ C + 1
  rw [← ((t γ)⁻¹).dist_eq, ← IsometryEquiv.mul_apply, inv_mul_cancel]
  refine p.pylon.rubber p.loaf _ _ _ p.nearby τ₀ _ _ (fun g => ?_)
  obtain ⟨δ,rfl⟩ := R.gamma.surjective g
  rw [R.gamma_apply]
  change dist _ (t (R.gamma.symm (R.gamma δ)) ((t γ)⁻¹ y)) ≤ C
  rw [MulEquiv.symm_apply_apply, ← (t (γ * δ.val⁻¹)).dist_eq, ← IsometryEquiv.mul_apply,
    ← map_mul, inv_mul_cancel_right, ← IsometryEquiv.mul_apply, mul_inv_cancel]
  refine hd _ _ ((Triad.core_smul ..).mpr hτ) (by simpa [mul_smul] using ht) ?_
  rw [map_mul, Equiv.Perm.mul_apply, Grids.refract_level _ (Subgroup.inv_mem _ δ.property)]
  exact ha

private lemma landed {s : Start F l n r b H J}
    (p : Landing hc s) (hJ : 0 ≤ J) : DescendedField p where
  regular := (p.pylon.split p.loaf _ p.regular).2.1
  tame := (p.pylon.split p.loaf _ p.regular).2.2.2.2.1
  budget := allowance p hJ

private lemma leeway [DigitLimitLaws] [ThermalInput.Bottoms] [CenterMap.{1,1}] [QuantumKnots] [Triad] [Grids]
    {s : Start F l n r b H J} (lamp : FocusLaws F l n)
    (records : ∀ {τ β k Z} {x} (v : Voyage τ β k Z (l.starts x τ)), Interchange F n v)
    (law : CoverFieldLaws s)
    (p : Landing hc s) : CoreTransportError p where
  error γ τ₀ hτ τ ht a ha _ _ _ v C := by
    refine ⟨sail_near lamp chart_control s law γ hτ ht ha,fun cv => ?_⟩
    have HD (δ : SL(2,ℤ)) (z : ℍ) (hz : inCore H z) (ht' : δ • z = τ) (ha' : refract δ b = a) :
        dist (transport F l (LPerm _ δ) (p.dock.field (view r z))) (shelf F v) ≤ C := by
      refine le_of_tendsto
        ((lamp.roll (p.dock.painted (view r z)) _).dist (records v).painted) ?_
      filter_upwards [(DigitLimitLaws.infinity F).eventually (eventually_gt_atTop 0)] with j hj
      exact (div_le_iff₀' (F.unit_pos n)).mpr (sail_near lamp chart_control s law δ hz ht' ha' _ (cv _ hj))
    exact ⟨HD γ _ hτ ht ha, rubber p _ _ HD γ τ₀ hτ ht ha⟩

private lemma exchange [CenterMap.{1,1}] [TemperatureLimits.{0}] [Postmark]
    (wire : IsometricDigitMaps F l) (lamp : FocusLaws F l n)
    (v : Voyage τ β k Z (l.starts a τ)) : Interchange F n v := by
  have eq : shelf F v = ThetaGates.center (shelve F l ∘ slips F.A v) :=
    CenterMap.map wire.w (Postmark.lower v F.A).1
  refine ⟨fun D => TemperatureLimits.simple v.partition (fun d => litPage F l n D (l.read a d)),
    TemperatureLimits.simple v.partition (fun d => shelve F l (F.A.read (l.read a d) 1)),eq,?_⟩
  rw [eq]
  exact (TemperatureLimits.basin F v.partition).paint (fun d => lamp.lit (l.read a d))

end

public theorem Wash.of_prerequisites [Coupon] [ThermalInput.Bottoms] [FieldRecovery.Cloud.{0,1}]
    [FieldRecovery.Stock] [Hoist] [DigitLimitLaws] [FieldRecovery.Arch.{1,1}] [CoverTransportLaws] : Wash := by
  intro _ _ F _ _ _ _ l _ _ _ n _ _ _ _ _ s d coast x w ht
  obtain ⟨_,lamp⟩ := DigitLimitLaws.supplies F l
  obtain ⟨d',lim⟩ := dock s (sail_laws s (lamp n)) (lamp n) coast
  rw [ThermalInput.Paint.unique (d.painted w) (d'.painted w)]
  exact lim ht

variable [Coupon] [Grids] [ThermalInput.Bottoms] [DigitLimitLaws] [Postmark] [CoverTransportLaws]
  [FieldRecovery.Stock] [FieldRecovery.Arch.{1,1}] [FieldRecovery.Cloud.{0,1}] [Hoist] [Triad]
  [CenterMap.{1,1}] [TemperatureLimits.{0}] [QuantumKnots]

private lemma flotilla [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    [F.Admit Bool] [F.MatchedTemperature] (l : Level)
    [Alphabet l.S] [Alphabet l.A] [Alphabet l.F] (n : ℕ) : FieldTransportData F l n := by
  obtain ⟨wire,g⟩ := DigitLimitLaws.supplies F l
  have h := g n
  refine ⟨wire,h,chart_control,fun _ => exchange wire h _,fun s => sail_laws s h,?_,
    fun p => landed p,fun p => disembark _ _ p.dock p.pylon,
    fun p => leeway h (fun _ => exchange wire h _) (sail_laws _ h) p⟩
  intro R hc r b H J s coast kills hJ
  have law := sail_laws s h
  obtain ⟨d,-⟩ := dock s law h coast
  obtain ⟨p⟩ := landing hc s d wire kills
  exact ⟨p,landed p hJ⟩

public theorem CuspTransport.of_prerequisites [Heat.Harbor] : CuspTransport where
  reef := Triad.reef
  coast R := Heat.Harbor.coast R.fleet R.fits
  alphabets l h := by
    obtain ⟨-,i,j,h,k⟩ := h
    obtain ⟨f,a⟩ := DigitLimitLaws.digitize l i j h k
    exact ⟨Postmark.alphabet l i j h k,f,a,inferInstance⟩
  bit := DigitLimitLaws.bit
  sailings := flotilla
  supply := by
    obtain ⟨C,hC,g⟩ := Coupon.weld
    refine ⟨C,hC,fun H hH => ?_⟩
    obtain ⟨C',hC',port⟩ := g H
    refine ⟨C',hC',?_⟩
    intro _ _ F _ _ _ _ l _ _ _ n hl
    have law := flotilla F l n
    refine ⟨law,fun R hc b w => ⟨Coupon.deep R _ _,fun r hr => ?_⟩⟩
    obtain ⟨base,-,j,-,hj⟩ := hl
    obtain ⟨ψ,steady,core,budget⟩ := port F n R r l ⟨_,j,base,hj.symm⟩ b w hr
    have bill D : cost (ψ D) ≤ ENNReal.ofReal
        (F.unit n ^ 2 * gross r (C / F.k + C' / F.k ^ 2)) := by
      unfold gross
      rw [← mul_assoc]
      exact budget D
    let s : Start F l n r b H (C / F.k + C' / F.k ^ 2) :=
      ⟨ψ,steady,core,fun D _ => bill D⟩
    have hk := F.k_pos
    have hi : inCore H UpperHalfPlane.I :=
      (Triad.core_high (by simp) _).mpr (by simpa)
    obtain ⟨p,hp⟩ := law.land hc s ⟨_,hi⟩ ⟨w,hr⟩ (by positivity)
    exact ⟨s,p,bill 0,hp⟩
  rates K hK B hB hβ := by
    obtain ⟨C,hC,g⟩ := QuantumKnots.approx K hK B hB hβ
    refine ⟨C,hC,g.mono fun k hk l => (hk l).mono ?_⟩
    intro Z h τ hτ β hb a v _ _ F _ _ _ n eq D
    obtain ⟨gate,ok,-⟩ := Coupon.gates a l.half τ
    exact ⟨_,gate,ok,h τ hτ β hb a _ v F eq n D D.coe_nonneg gate ok⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Lamp
