module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tensor
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.RankTwoTransport
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.LevelFourCurve
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CayleyMonodromy
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CalibrationDomains
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Pricing
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ChangeSlot
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Displacement
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Adapters
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.LabelBlocks
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Realify
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Address
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.DefectBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Slope
import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.IntervalRestriction

/-!
# Rank-two transport

Following *Arithmetic estimates* Lemma G.10 / §H5; using T⁴. The two sectors are kept
in the chosen order by the homogeneous construction, not by
claiming symmetry of the price under transposition. For either
`side`, put that sector in the first block (main). Both directions
of agreement transport use the **same** disk.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RankTwoMonodromy

open Vec Matrix SurfaceMetric LimitStates HodgeBounds HodgeBounds.ShearCalibration Filter OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped MatrixGroups UpperHalfPlane ComplexConjugate Alphabet

abbrev I := Unit × Bool
abbrev Q := Bool × Bool
abbrev J := I ⊕ I

/-- Reordering sending the wire `side` to the first block. -/
def halves (side : Bool) : Q ≃ J :=
  let fst : Q ≃ J := (((Equiv.refl _).prodCongr (Equiv.punitProd Bool).symm).trans
      (Equiv.boolProdEquivSum _))
  cond side (fst.trans (Equiv.sumComm ..)) fst

def blocks (side : Bool) (m : Matrix Q Q ℤ) : Matrix J J ℤ :=
  .reindex (halves side) (halves side) m

lemma off_diagonal {m : Matrix Q Q ℤ} {n : ℤ} (hn : n = 4 ∨ n = -4)
    (hm : m.map Int.cast = labelRot (ModularGroup.T ^ n : SL(2, ℤ)))
    (side : Bool) :
    (blocks side m).toBlocks₁₂.det = 4 ∧
    (blocks side m).toBlocks₂₁.det = 4 := by
  suffices h : ∀ a b : Bool, a ≠ b →
      (m.submatrix (fun i : I => (a,i.2)) (fun j : I => (b,j.2))).det = 4 by
    cases side
    exact ⟨h false true (by decide), h true false (by decide)⟩
    exact ⟨h true false (by decide), h false true (by decide)⟩
  intro a b ne
  apply (Int.castRingHom ℝ).injective_int
  rw [RingHom.map_det]
  change ((m.map Int.cast).submatrix _ _).det = _
  rw [hm]
  let g : SL(2, ℝ) := (ModularGroup.T ^ n : SL(2, ℤ))
  have val : g.val = !![1, (n : ℝ); 0, 1] := by
    change (ModularGroup.T ^ n).val.map Int.cast = _
    rw [ModularGroup.coe_T_zpow]
    ext i j; fin_cases i <;> fin_cases j <;> simp

  let z := twoByTwo (conj (rotA g)) (-conj (rotB g)) (-rotB g) (rotA g)
  change (realify (.of (fun _ _ : Unit => z a b))).det = _
  rw [realify_det, Matrix.det_unique]
  have normz : ‖z a b‖ = ‖rotB g‖ := by
    cases a <;> cases b
    · exact (ne rfl).elim
    · exact (norm_neg _).trans (RCLike.norm_conj _)
    · exact norm_neg _
    · exact (ne rfl).elim
  rw [of_apply, normz, Complex.sq_norm, Complex.normSq_apply, rotB, val]
  rcases hn with rfl|rfl <;> norm_num

section Single

variable [Digit]

abbrev X (K : Region) := Labels (K.all I)
abbrev Main (K : Region) : X K ≃ (I → Word K) × Unit :=
  (Equiv.prodPUnit _).symm
/-- Put a minus sign in the external coordinates, matching Ray's sign convention. -/
abbrev External (K : Region) : X K ≃ (I → Word K) :=
  Equiv.neg _

lemma made (K : Region) {hot : Bool} {m : Matrix J J ℤ} {π : Equiv.Perm (X K × X K)}
    (hp : ∀ p, π p =
      (K.all J).divide (K.op m ((K.all J).divide.symm p)))
    (d : m.toBlocks₁₂.det = 4 ∧ m.toBlocks₂₁.det = 4) :
    HodgeBounds.AnnularComparison.Made hot K (Main K) (External K) π 4 := by
  have e (x y : X K) := (hp (x,y)).trans (K.divide_op m x y)
  cases hot
  · refine ⟨m.toBlocks₂₁, by rw [d.2]; decide, by rw [d.2]; decide, fun x x' y _ => ?_⟩
    change -(π (x,y)).2 - -(π (x',y)).2 = -K.op m.toBlocks₂₁ (x-x')
    simp only [e, map_sub]
    abel
  · refine ⟨m.toBlocks₁₂, by rw [d.1]; decide, by rw [d.1]; decide, fun x y y' => ?_⟩
    change (π (x,y)).1 - (π (x,y')).1 = -K.op m.toBlocks₁₂ (-y - -y')
    simp only [e, map_sub, map_neg]
    abel

lemma reindex_pair [StateSpace.TensorFacts] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
    (x y : ComplexState A t Unit) (side : Bool) :
    (pair x y).reindex (halves side) = (pick x y side).tensor (pick x y (!side)) := by
  have h : (pair x y).reindex (halves false) = x.tensor y := by
    unfold pair StateSpace.cfamily StateSpace.cpile StateSpace.creindex
    rw [StateSpace.reindex_reindex, StateSpace.reindex_reindex, StateSpace.pile_pair _ _ (fun _ => rfl) (fun _ => rfl)]
    rfl
  cases side
  · exact h
  · change (pair x y).reindex ((halves false).trans (Equiv.sumComm ..)) = y.tensor x
    rw [← StateSpace.reindex_reindex, h, StateSpace.tensor_comm]

variable [Arena.Facts] [ArenaPricing] [Expo.FinitePricing] [CoverDepthLaw]
variable {A : Arena} [A.Spry] {t : Therm}
variable {k D δ : ℝ}

lemma change_labels
    {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
    {U : TopologicalSpace.Opens ℂ} {p : ℍ → U}
    {ρ : deck p →* Equiv.Perm X} {f : ℍ → A X} (h : Oval t k D δ p ρ f)
    (e : X ≃+ Y) :
    Oval t k D δ p (e.toEquiv.permCongrHom.toMonoidHom.comp ρ) (run e.toEquiv ∘ f) := by
  refine h.map (isometry_run _) (PreservesInterpolation.wMap_run _) ?_ (fun z => (h.caps z).run e) ?_
  · intro γ z
    rw [h.eqv]
    refine Arena.Hush.run_conjugate rfl (fun x => ?_)
    change e (ρ γ x) = e (ρ γ (e.symm (e x)))
    rw [e.symm_apply_apply]
  · intro γ x y
    change e (ρ γ (e.symm (x+y))) = e (ρ γ (e.symm x)) + e (ρ γ (e.symm y))
    rw [map_add, h.sum, map_add]

abbrev shore (x : ComplexState A t Unit) (K : Region) : A (X K) :=
  x.restrict (K.all _)

variable [A.FlagInterpolation] [A.Fold] [Meter] [Mission]
variable [StateSpace.TensorFacts] [StateSpace.CoreLaw] [StateCosts]

lemma launch
    (s : LevelFourModel) (four : Helm.Four)
    {g} (hg : Fits .hyp s.p g) (hc : Coast g s.p)
    {P} (hP : Matches P) (side : Bool)
    {x y : ComplexState A t Unit} (hx : x.Maxwell) (hy : y.Maxwell)
    {b : ℝ} (hspeed : OrbitBound (pair x y) b)
    (hlip : 10 * b ≤ Real.exp (D*k))
    (cost : g.area.real Set.univ * P.H x y / 4 ≤ δ * (Real.log k / k))
    (K : Region) :
    ∃ (ρ : deck s.p →* Equiv.Perm (X K × X K)) (f : ℍ → A (X K × X K)),
      Oval t k D δ s.p ρ f ∧
      f UpperHalfPlane.I = shore (pick x y side) K ⊠ shore (pick x y (!side)) K ∧
      ∀ γ : deck s.p, ∀ n : ℤ, n = 4 ∨ n = -4 →
        (s.d γ).val = ModularGroup.T ^ n →
        ∀ hot, HodgeBounds.AnnularComparison.Made hot K (Main K) (External K) (ρ γ) 4 := by
  have su := Meter.formulas.suCap_of hspeed
  obtain ⟨L,hL⟩ := four.labels
  have hmono := IsIntegralRep.of_hom (L.comp s.d.toMonoidHom)
  obtain ⟨field,pr⟩ :=
    (Mission.fees s.fleet hg hP).pair_fee ⟨hx,hy,⟨_,su⟩⟩ _ hmono
      (fun γ => ⟨↑(s.d γ).val, s.action γ, hL _⟩)
  have lip := Mission.facts.pair_bound (Mission.facts.bound hx hy su)

  let F := fun z => ((pairDisk x y z).reindex (halves side)).restrict (K.all _)
  obtain ⟨two,e⟩ := field.reindex hc (halves side)
  obtain ⟨one,le⟩ := two.restrict hc K
  have oval : Oval t k D δ s.p (two.mono.labels K) F := by
    refine ⟨s.finite, by rw [s.ncard]; decide, s.fleet, ?_, one.eqv,
      fun _ => StateSpace.caps_restrict .., ?_, le.trans ((e.trans pr).trans_le cost)⟩
    · simp only [StateCosts.labels]
      exact fun _ => map_add _
    · apply ((StateSpace.lipschitz_restrict _).comp
        ((StateSpace.isometry_reindex _).lipschitzWith.comp lip)).weaken
      simpa only [one_mul] using Real.toNNReal_le_toNNReal hlip
  let split := (K.all J).divide
  refine ⟨_,_, change_labels oval split, ?_, ?_⟩
  · change run split.toEquiv (((pairDisk x y UpperHalfPlane.I).reindex (halves side)).restrict (K.all _)) = _
    rw [Mission.facts.pair_I, reindex_pair, StateSpace.restrict_tensor, DigitBand.stitch]
    exact Arena.Hush.undo' split.toEquiv _
  intro γ n hn he hot
  apply made K (m := blocks side (L (s.d γ)))
  · intro p
    change split (two.mono.labels K γ (split.symm p)) = _
    rw [StateCosts.labels]
    rfl
  · exact off_diagonal hn (by rw [hL, he]) side

end Single

section

variable [OriginalSpaceLaws] [Digit] {α : Type} (Z : ThermalSequence α) {t : Therm}

def Near (K : α → Region) (a : ℝ) (x : ComplexBandFamily Z.B t Unit) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in Z.U,
    dist (shore (x i) (K i)) ((Z.B.arena i).anchor _ a) ≤ ε * √(Real.log (Z.K.height i))

-- Combining LimitStates.Slope and DigitWindows.Tame; cf. DigitWindows.Compile small_dist.
lemma eq_iff [FullBand.Core] (K : α → Region)
    [Z.B.Narrow (fun i => X (K i))]
    (a : ℝ) {x : ComplexBandFamily Z.B t Unit} (hx : x.Good) :
    x.obj.onBand K = Obj.anchor _ _ a ↔ Near Z K a x := by
  rw [← Obj.sq_eq_zero_iff_of_mass_le (Z.B.mass_eq _).le]
  unfold FullBand.onBand
  rw [← (hx.shows.restrict _).sq_eq (Raw.shows_anchor ..)]
  exact DigitWindows.small_sq_iff Z.trace (fun _ => dist_nonneg)

variable [Arena.Facts] [ArenaPricing] [Expo.FinitePricing] [CoverDepthLaw] [Meter] [Mission]
  [StateSpace.TensorFacts] [StateSpace.CoreLaw] [StateCosts] [Keel] [Hull] [Rudder]

lemma pay
    (rankTwoEstimate : RankTwoEstimate) (four : Helm.Four) {P} (hP : Matches P)
    {x y : ComplexBandFamily Z.B t Unit} (hx : x.Maxwell) (hy : y.Maxwell)
    {b : ℝ} (hspeed : (x.asPair y).Speed Z.K b)
    (low : P.LowCost Z.K x y)
    (K : α → Region) [hK : Z.B.Narrow (fun i => X (K i))]
    (hot side : Bool) :
    Near Z K (across t hot) (fun i => pick (x i) (y i) (!side)) →
    Near Z K (across t hot) (fun i => pick (x i) (y i) side) := by
  intro h ε he
  obtain ⟨C,w⟩ := hK.bounded
  obtain ⟨D,hD⟩ := exists_gt (max C b)
  obtain ⟨s⟩ := Rudder.model
  obtain ⟨γ,e⟩ := s.parabolic
  obtain ⟨g,hg⟩ := Keel.gown s.fleet.toModel
  -- cf. SurfaceEnergy.Planet.Heat.Anchored and HodgeBounds.Kettle
  have hc : Coast g s.p := ⟨Hull.model_reg s.fleet.toModel, s.fleet.hol, Or.inr ⟨_,s.fleet,hg⟩⟩
  obtain ⟨δ,hd,l⟩ := rankTwoEstimate s.finite (by rw [s.ncard]; decide) s.fleet γ UpperHalfPlane.I I t 4 D ε he

  unfold PairGauge.LowCost at low
  have cost := low.const_mul (g.area.real Set.univ / 4)
  rw [mul_zero] at cost
  filter_upwards [Z.K.grows.eventually l, hx, hy, hspeed, cost.eventually_le_const hd, w, h δ hd,
    (Z.K.grows_exp (sub_pos.mpr (max_lt_iff.mp hD).2)).eventually_ge_atTop 10]
    with i dem mx my speed lowi narrow ni grows
  rw [sub_mul, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)] at grows
  have small : g.area.real Set.univ * P.H (x i) (y i) / 4 ≤
      δ * (Real.log (Z.K.height i) / Z.K.height i) := by
    rw [← div_le_iff₀ (div_pos (Z.trace.log_pos i) (Z.trace.pos i))]
    convert lowi using 1
    rw [div_eq_mul_inv, inv_div]
    ring
  -- as in HodgeBounds.RankEstimate
  have : (Z.B.arena i).Spry := inferInstanceAs (Z.fuel i).A.Spry
  obtain ⟨ρ,f,o,center,off⟩ := launch s four hg hc hP side mx my speed grows small (K i)

  refine dem (thermal Z i) ?_ f ρ o.sum o.eqv o.caps o.lip o.price (K i) _ _ hot
    (off γ 4 (.inl rfl) e hot) ?_ (StateSpace.caps_restrict ..) (StateSpace.caps_restrict ..) center ni
  · rw [Z.trace.weight, inv_mul_le_iff₀ (Z.trace.log_pos i), mul_comm _ C] at narrow
    exact narrow.trans (mul_le_mul_of_nonneg_right (max_lt_iff.mp hD).1.le (Z.trace.log_pos i).le)
  · rw [← map_inv]
    exact off _ (-4) (.inr rfl) (by rw [map_inv, Subgroup.coe_inv, e, _root_.zpow_neg]; rfl) hot

end

public theorem GridTransport.of_prerequisites
    [FullBand.Core] [ArenaPricing] [Expo.FinitePricing] [CoverDepthLaw] [Meter] [Mission]
    [StateSpace.TensorFacts] [StateSpace.CoreLaw] [StateCosts] [Keel] [Hull] [Rudder]
    (rankTwoEstimate : RankTwoEstimate) (four : Helm.Four) : GridTransport := by
  intro _ _ _ α Z P hP t x y hx hy speed low K narrow a ha
  have : Z.B.Narrow (fun i => X (K i)) :=
    inferInstanceAs (Z.B.Narrow (fun i => I → Word (K i)))
  rw [eq_iff Z K a hx, eq_iff Z K a hy]
  obtain ⟨hot,rfl⟩ : ∃ hot, a = across t hot :=
    ha.elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  obtain ⟨b,hb⟩ := speed
  have both := pay Z rankTwoEstimate four hP hx.maxwell hy.maxwell hb low K hot
  exact ⟨both true, both false⟩

public theorem Transport.of_prerequisites [FullBand.Core] (grid : GridTransport) : Transport := by
  intro _ _ α Z P hP t x y hx hy speed low K k a ha
  let c := Raw.shows_anchor Z.B (fun i => X (K i)) a
  refine ⟨(hx.shows.restrict _).live, (hy.shows.restrict _).live, c.live,
    ((hx.shows.restrict _).eq_iff c).symm.trans
      ((grid Z hP hx hy speed low K ?_ a ha).trans ((hy.shows.restrict _).eq_iff c))⟩
  obtain ⟨d,k⟩ := k
  refine ⟨Real.log Digit.val * d, ?_⟩
  filter_upwards [k] with i len
  rw [Z.trace.weight, inv_mul_le_iff₀ (Z.trace.log_pos i)]
  rw [Word, DigitRing.width_eq, mul_comm (Real.log (Z.K.height i)), mul_assoc]
  rw [mul_comm (Real.log Digit.val)]
  exact mul_le_mul_of_nonneg_right len Digit.log_base_pos.le

public theorem RankTwoTransport.of_prerequisites [OriginalSpaceLaws] [Meter] (h : Transport) :
    RankTwoTransport := ⟨inferInstance, Meter.canonical, h⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.RankTwoMonodromy
