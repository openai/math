module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.CuspCost
import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.LabelCoordinates
import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PriceLifting
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Geodesic
import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Tactic
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT
open ThetaGates GateCosts
open Filter
open scoped NNReal

variable {l : ThetaGates.Level}

private lemma figures (m : Comb l) : Positions m := by
  have formula (u : m.Message) (x) :
      digit (m.addr u) x = ∑ i : Fin m.j, ((u (x,i)).val : ℝ) * m.b ^ i.val := by
    have key (n : ℕ) [NeZero n] (a : Fin n) : ((ZMod.finEquiv n) a).val = a.val := by
      cases n
      · exact Fin.elim0 a
      · rfl
    change (((ZMod.finEquiv l.M) (Fin.cast m.mesh
      (finFunctionFinEquiv (fun i => u (x,i))))).val : ℝ) = _
    rw [key, Fin.val_cast, finFunctionFinEquiv_apply]
    push_cast; rfl
  have one : (1 : ℝ) < m.b := by rcases m.hb with h|h <;> rw [h] <;> norm_num
  have sq (i : m.Pos) : m.wt i = (m.b : ℝ)^i.2.val / (l.M : ℝ) := by
    rw [Comb.wt, Comb.depth, pow_sub₀ _ (ne_of_gt (one.trans' zero_lt_one)), ← div_eq_mul_inv, inv_div,
      ← Nat.cast_pow _ m.j, m.mesh]
    exact i.2.isLt.le
  refine ⟨formula, ?_, fun i => by unfold Comb.wt; positivity, ?_⟩
  · intro r i u v h z
    refine (r.lip _ _ z).trans ?_
    have hd : ‖digit (m.addr u) - digit (m.addr v)‖ ≤ 5 * (m.b : ℝ) ^ i.2.val := by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro x
      rw [Pi.sub_apply, Real.norm_eq_abs, formula, formula, ← Finset.sum_sub_distrib,
        Fintype.sum_eq_single i.2]
      · rw [← sub_mul, abs_mul, abs_of_pos (show (0 : ℝ) < (m.b : ℝ) ^ i.2.val by positivity)]
        gcongr
        have lim (i : Fin m.b) : (i.val : ℝ) ∈ Set.Icc 0 5 :=
          ⟨by positivity, by exact_mod_cast i.isLt.le.trans (show m.b ≤ 5 by have := m.hb; omega)⟩
        rw [abs_sub_le_iff]
        exact ⟨(sub_le_self _ (lim _).1).trans (lim _).2, (sub_le_self _ (lim _).1).trans (lim _).2⟩
      · intro j hj
        rw [h (x,j) (fun he => hj (congrArg Prod.snd he)), sub_self]
    rw [sq, show (500 : ℝ) = 100 * 5 by norm_num, mul_assoc, ← mul_div_assoc 5]
    gcongr
  · simp_rw [sq]
    have sm : (∑ i : Fin m.j, (m.b : ℝ)^i.val / (l.M : ℝ)) ≤ 1 := by
      rw [← Finset.sum_div, div_le_one (Nat.cast_pos.mpr (NeZero.pos l.M)), Fin.sum_univ_eq_sum_range,
        geom_sum_eq one.ne', div_le_iff₀ (by linarith)]
      rw [← Nat.cast_pow, m.mesh]
      have : (1:ℝ) ≤ m.b - 1 := by rcases m.hb with h|h <;> rw [h] <;> norm_num
      exact (sub_le_self _ zero_le_one).trans (le_mul_of_one_le_right (by positivity) this)
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum fun _ (_ : _ ∈ Finset.univ (α := Bool)) => sm).trans (by simp)

-- Like CentroidCosts.Flips bus_of_offset using tendsto_sq.
private lemma steady_bus {X : Type*} [MetricSpace X]
    (r : Ray X) (x y : X) (c : ℝ)
    (h : ∀ t, dist x (r t)^2 - dist y (r t)^2 = c) :
    r.bus x = r.bus y := by
  have lim : Tendsto (fun t : ℝ≥0 => 2 * (t : ℝ)) atTop atTop :=
    (NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop (by norm_num)
  rw [← sub_eq_zero]
  refine tendsto_nhds_unique ((r.tendsto_sq x).sub (r.tendsto_sq y))
    (((tendsto_const_nhds (x := c)).div_atTop lim).congr fun t => ?_)
  rw [← h t]
  ring

-- Cf. D.Reading entropy_refines_lip.
private lemma increment {X : Type*} [MetricSpace X] [Space X]
    (r s : Ray X) (x y : X) (d : ℝ)
    (h : ∀ t, dist (s t) (r t) ≤ (t : ℝ) * d) :
    |(r.bus x - r.bus y) - (s.bus x - s.bus y)| ≤ dist x y * d := by
  refine le_of_tendsto (((r.tendsto_sq x).sub (r.tendsto_sq y)).sub
    ((s.tendsto_sq x).sub (s.tendsto_sq y))).abs ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← sub_div, ← sub_div, ← sub_div]
  have hpos : 0 < 2 * (t : ℝ) := by positivity
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  convert mul_le_mul_of_nonneg_left ((abs_cross_le x y (s t) (r t)).trans
    (mul_le_mul_of_nonneg_left (h t) dist_nonneg)) (show (0 : ℝ) ≤ 2 by norm_num) using 1
  · rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
    congr 1
    unfold cross
    ring
  ring

variable [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] (n : ℕ)
local notation "S" X:max => Dome F.C F.Bin (F.page n X)

section Display

variable {X Y Z : Type} [Fintype X] [DecidableEq X] [Nonempty X]
  [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Z] [DecidableEq Z] [Nonempty Z]

omit [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] in
public lemma display_wave_snd (e : X × Y ≃ Z) (a : S X) (b : S Y) (p : Y → ℂ) :
    run (ride F n (ComplexGL.wave fun z => p (e.symm z).2)) (F.display n e a b) =
      F.display n e a (run (ride F n (ComplexGL.wave p)) b) := by
  have eq :
      ComplexGL.wave (fun z => p (e.symm z).2) =
        ComplexGL.wire e ((1 : ComplexGL X).kronecker (ComplexGL.wave p)) := by
    rw [← ComplexGL.wave_zero, ComplexGL.wave_kron, ComplexGL.wire_wave]
    simp [Function.comp_def]
  unfold ThermalInput.display
  rw [eq, ride_wire, ride_kron, ride_one]
  have inv : F.mapG n e.symm = invG (F.mapG n e) := by
    hatch!
    intro i x
    rfl
  rw [inv]
  rw [run_seq, run_inv, run_seq, run_seq, run_inv, run_seq, run_par, run_id]

end Display

variable (m : Comb l) (D : ℝ≥0)

section Peel

omit [InterpolationSystem] [Digit]

variable {m} {s : Finset m.Pos} {i : m.Pos}

-- Pop one hot digit
private def pop (hi : i ∉ s) :
    m.Hot (insert i s) ≃ Fin m.b × m.Hot s := by
  let j : {k // k ∈ insert i s} := ⟨i, Finset.mem_insert_self ..⟩
  let f : {k // k ≠ j} ≃ {k // k ∈ s} :=
    (Equiv.subtypeSubtypeEquivSubtypeExists _ _).trans
      (Equiv.subtypeEquivRight fun k => by
        simp only [j, ne_eq, Subtype.mk.injEq, exists_prop, Finset.mem_insert]
        aesop)
  exact (Equiv.funSplitAt j (Fin m.b)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr f (Equiv.refl _)))

private abbrev Off (m : Comb l) (s : Finset m.Pos) (i : m.Pos) :=
  (m.Hot s × m.Cold (insert i s))

private def popDeal (hi : i ∉ s) (e : Equiv.Perm l.F) :
    Fin m.b × Off m s i ≃ l.F :=
  (Equiv.prodAssoc ..).symm.trans <|
    (Equiv.prodCongr (pop hi).symm (Equiv.refl _)).trans (m.deal e _)

/-- Include the Wire as part of the residual piece. -/
private def socket (hi : i ∉ s) (e : Equiv.Perm l.F) :
    Fin m.b × (Off m s i × l.Wire) ≃ l.GridCoordinate :=
  (Equiv.prodAssoc ..).symm.trans (Equiv.prodCongr (popDeal hi e) (Equiv.refl _))

private lemma residual (hi : i ∉ s) (e : Equiv.Perm l.F) (x : l.F) :
    (popDeal hi e).symm x =
      (m.addr.symm (e.symm x) i,
        (fun j => m.addr.symm (e.symm x) j.val),
        fun j => m.addr.symm (e.symm x) j.val) := rfl

private lemma off_agree (hi : i ∉ s) (e : Equiv.Perm l.F) (x y : l.F)
    (h : ((popDeal hi e).symm x).2 = ((popDeal hi e).symm y).2)
    (j : m.Pos) (hj : j ≠ i) :
    m.addr.symm (e.symm x) j = m.addr.symm (e.symm y) j := by
  rw [residual, residual] at h
  by_cases a : j ∈ s
  · exact congrFun (congrArg Prod.fst h) ⟨j,a⟩
  · exact congrFun (congrArg Prod.snd h) ⟨j, by simp [hj,a]⟩

private lemma wipe_off (hi : i ∉ s) (e : Equiv.Perm l.F) (x y : l.F)
    (h : ((popDeal hi e).symm x).2 = ((popDeal hi e).symm y).2) :
    m.wipe e i x = m.wipe e i y := by
  unfold Comb.wipe
  congr 2
  funext j
  by_cases hj : j = i
  · subst j; simp
  simp only [Function.update_of_ne hj, off_agree hi e x y h j hj]

end Peel

-- uses CentroidCosts.display_congr to isolate one digit (plus
-- purely structural state circuit manipulations)
private lemma splitPieces (e : Equiv.Perm l.F) {s : Finset m.Pos} {i}
    (hi : i ∉ s) :
    ∃ a, pieces F n m D e s =
          F.display n (socket hi e) (F.flask n _ (-D) 0) a ∧
        pieces F n m D e (insert i s) =
          F.display n (socket hi e) (F.flask n _ (-D) 1) a := by
  refine ⟨run (F.zipG n _ _) (run (F.zipG n _ _)
    (F.flask n _ (-D) 1 ⊠ F.flask n _ (-D) 0) ⊠ quantumWire F n _ 1), ?_, ?_⟩
  · let d : m.Hot s × (Fin m.b × m.Cold (insert i s)) ≃ l.F :=
      ((Equiv.prodAssoc ..).symm.trans <|
        (Equiv.prodCongr (Equiv.prodComm ..) (Equiv.refl _)).trans
          (Equiv.prodAssoc ..)).trans (popDeal hi e)
    rw [pieces, F.display_congr n _ d (Equiv.refl _) (fun _ => rfl) le_rfl
      (by simp) zero_le_one,
      ← F.zip_flask n (Fin m.b) (m.Cold (insert i s))]
    unfold ThermalInput.display
    change run _ _ = run _ _
    state_circuit
    hatch!
    intros; rfl
  · rw [pieces, ← F.map_flask n (pop hi).symm, ← F.zip_flask n (Fin m.b) (m.Hot s)]
    unfold ThermalInput.display
    state_circuit
    hatch!
    intros; rfl

private lemma splice_bar (e : Equiv.Perm l.F) {s : Finset m.Pos} {i}
    (hi : i ∉ s) :
    bar l F n 1 D = F.display n (socket hi e) (F.flask n _ (-D) 1)
      (reader F n _ _ (-D) 1 1) := by
  unfold bar reader ThermalInput.display
  rw [← F.map_flask n (popDeal hi e), ← F.zip_flask n (Fin m.b) (Off m s i)]
  state_circuit
  hatch!
  intros; rfl

private lemma ends (e : Equiv.Perm l.F) :
    pieces F n m D e ∅ = bar l F n 0 D ∧
    pieces F n m D e Finset.univ = bar l F n 1 D := by
  have k (X : Type) [Finite X] [Nonempty X] [Subsingleton X] :
      F.flask n X (-D) 0 = F.flask n X (-D) 1 := by
    have hn : -(D : ℝ) ≤ 0 := by simp
    have h := F.dist_flask_sq n X hn (hn.trans zero_le_one)
    simpa [width_subsingleton] using h
  unfold pieces ThermalInput.display bar reader
  have : IsEmpty {i // i ∈ (∅ : Finset m.Pos)} := ⟨by rintro ⟨i, h⟩; simp at h⟩
  have : IsEmpty {i // i ∉ (Finset.univ : Finset m.Pos)} := ⟨by rintro ⟨i, h⟩; simp at h⟩
  constructor
  · rw [← k (m.Hot ∅), F.zip_flask, F.map_flask]
  · rw [k (m.Cold _), F.zip_flask, F.map_flask]

private lemma shade (p : l.GridCoordinate → ℝ) :
    Shields (bar l F n 1 D) (layer F n p) :=
  Tuned.shield (a := bar l F n 1 D) (reader_tuned (by linarith [D.coe_nonneg]) le_rfl)
    (fun _ f z => p (f,z))

private lemma screw_zero (r : l.Rates) : screw F n r D 0 = bar l F n 1 D := by
  unfold screw plunge
  simp only [Complex.ofReal_zero, zero_mul]
  change run (ride F n (ComplexGL.wave 0)) _ = _
  rw [ComplexGL.wave_zero, ride_one, run_id]

omit [InterpolationSystem] [Digit] [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] in
public lemma s2 : √(2 ^ n) ≤ 2 * (F.unit n / F.k) := by
  have hn := F.unit_pos n
  have hk := F.k_pos
  rw [← mul_div_assoc, le_div_iff₀ hk]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, F.unit_sq]
  nlinarith [show (0 : ℝ) ≤ 2^n * F.k^2 by positivity]

variable [F.MatchedTemperature]

private lemma up (f : l.GridCoordinate → ℝ) (bd : ∀ z, |f z| ≤ 100) :
    ∃ line : Line (S l.GridCoordinate), (∀ t, line t = plunge F n f D t) ∧
      line.speed ≤ 200 * (F.unit n / F.k) := by
  refine ⟨⟨_, √(2 ^ n) * sd f, fun a b => ?_⟩, fun t => rfl, ?_⟩
  · rw [Real.dist_eq, abs_sub_comm]
    exact layer_line ThermalInput.MatchedTemperature.charge f _ (shade F n D _) a b
  · change √(2 ^ n) * sd f ≤ _
    refine le_trans ( mul_le_mul (s2 F n) (sd_le f bd) (sd_nonneg _)
      ((s2 F n).trans' (by positivity))) ?_
    exact le_of_eq (by ring)

omit [F.MatchedTemperature] in
private lemma factor (r : l.Rates) {s : Finset m.Pos} {i}
    (hi : i ∉ s) (t : ℝ) :
    ∃ b : S (Off m s i × l.Wire),
      F.display n (socket hi r.e) (F.flask n (Fin m.b) (-D) 1) b =
        plunge F n (costate' m r i) D t := by
  let e := socket hi r.e
  let p (v) := (t : ℂ) * costate' m r i (e (0,v))
  classical
  refine ⟨run (ride F n (ComplexGL.wave p)) (reader F n _ _ (-D) 1 1), ?_⟩
  rw [← display_wave_snd, ← splice_bar, plunge]
  have key : (fun z => p ((socket hi r.e).symm z).2) =
      fun z => (t : ℂ) * costate' m r i z := by
    funext z
    let a := popDeal hi r.e
    let y := a (0, (a.symm z.1).2)
    have h : (a.symm y).2 = (a.symm z.1).2 := by unfold y; rw [a.symm_apply_apply]
    change (t : ℂ) * (r.r (m.wipe _ _ y) z.2 : ℂ) = _
    rw [wipe_off hi _ y z.1 h]
    rfl
  rw [key]

private lemma nearby (r : l.Rates) (i : m.Pos) (t : ℝ) (ht : 0 ≤ t) :
    dist (plunge F n (costate' m r i) D t) (screw F n r D t) ≤
      t * (F.unit n / F.k * 1000 * m.wt i) := by
  let g (z) := t * costate' m r i z
  let p (z) := t * costate r z
  have lay := layer_plane ThermalInput.MatchedTemperature.charge g p _ (shade F n D _)
  unfold g p at lay
  simp only [Complex.ofReal_mul] at lay
  rw [screw, plunge, plunge, lay]
  have bd (z : l.GridCoordinate) : |(g-p) z| ≤ t * (500 * m.wt i) := by
    simp only [g,p,Pi.sub_apply, ← mul_sub, abs_mul, abs_of_nonneg ht]
    apply mul_le_mul_of_nonneg_left _ ht
    unfold costate' costate Comb.wipe
    let y := m.addr.symm (r.e.symm z.1)
    have c := (figures m).2.1 r i (Function.update y i 0) y
      (fun j h => Function.update_of_ne h _ _) z.2
    simpa [y] using c
  refine le_trans (mul_le_mul (s2 F n) (sd_le _ bd) (sd_nonneg _)
    ((s2 F n).trans' (by positivity))) ?_
  exact le_of_eq (by ring)

private lemma drill (r : l.Rates) (axis : Line (S l.GridCoordinate))
    (eqn : ∀ t, axis t = screw F n r D t) (i : m.Pos) :
    PhasePathEstimate F n m r D axis i := by
  unfold PhasePathEstimate
  intro c
  obtain ⟨shadow, eqs, _⟩ := up F n D (costate' m r i) (fun z => r.bound _ _)
  have bd (t : ℝ) (h : 0 ≤ t) : dist (shadow t) (axis t) ≤ t * c := by
    rw [eqs, eqn]
    exact nearby F n m D r i t h
  refine ⟨shadow, eqs, bd, fun x y => increment _ _ _ _ _ (fun t => bd t t.coe_nonneg), ?_⟩
  have hu := F.unit_pos n
  intro s
  by_cases hi : i ∈ s
  · rw [Finset.insert_eq_of_mem hi, dist_self]
    exact ⟨by positivity, rfl⟩
  let gap := dist (F.flask n (Fin m.b) (-D) 0) (F.flask n (Fin m.b) (-D) 1)
  obtain ⟨a, da, da'⟩ := splitPieces F n m D r.e hi
  rw [da, da']
  have dg : gap ≤ F.unit n * 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    have hn : -(D : ℝ) ≤ 0 := by simp
    unfold gap
    rw [F.dist_flask_sq _ _ hn (hn.trans zero_le_one), mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simp [width]
    refine (Real.log_le_sub_one_of_pos ?_).trans ?_
    · exact Nat.cast_pos.mpr (NeZero.pos m.b)
    · rcases m.hb with h|h <;> rw [h] <;> norm_num
  constructor
  · rw [ThermalInput.display, ThermalInput.display, dist_run, dist_run, dist_pack_right]
    exact dg
  apply steady_bus _ _ _ (gap^2)
  intro t
  obtain ⟨b,h⟩ := factor F n m D r hi t
  rw [Line.pos_apply, eqs, ← h, ThermalInput.display, ThermalInput.display, ThermalInput.display,
    dist_run, dist_run, sq_pack, dist_run, dist_run, sq_pack, dist_self]
  unfold gap
  ring

private lemma step (r : l.Rates) (axis : Line (S l.GridCoordinate))
    (eqn : ∀ t, axis t = screw F n r D t)
    (s : Finset m.Pos) (i : m.Pos) :
    |axis.pos.bus (pieces F n m D r.e s) -
     axis.pos.bus (pieces F n m D r.e (insert i s))| ≤
      (F.unit n ^ 2 / F.k) * 2000 * m.wt i := by
  have hp := (figures m).2.2.1 i
  have hk := F.k_pos
  have hu := F.unit_pos n
  obtain ⟨shadow, _, _, lip, fixed⟩ := drill F n m D r axis eqn i
  have d := lip (pieces F n m D r.e s) (pieces F n m D r.e (insert i s))
  rw [(fixed s).2, sub_self, sub_zero] at d
  exact d.trans ((mul_le_mul_of_nonneg_right (fixed s).1 (by positivity)).trans
    (le_of_eq (by ring)))

omit [F.MatchedTemperature] in
public lemma bar_gap : dist (bar l F n 0 D) (bar l F n 1 D) ^ 2 = F.unit n ^ 2 * width l.F := by
  have hn : -(D : ℝ) ≤ 0 := by simp
  rw [bar, bar, reader, reader, dist_run, dist_pack_right,
    F.dist_flask_sq _ _ hn (hn.trans zero_le_one)]
  ring

private lemma bill : PhaseCostBound F n m := by
  intro r D
  obtain ⟨line, eqn, low⟩ := up F n D (costate r) (fun _ => r.bound _ _)
  obtain ⟨both, both'⟩ := ends F n m D r.e
  refine ⟨both, both', line, eqn, (eqn _).trans (screw_zero ..), low, ?_, drill F n m D r line eqn,
    step F n m D r line eqn, ?_⟩
  · rw [bar_gap]
    congr 1
    simp [width, Level.F, Plane, Real.log_pow]
  let v s := line.pos.bus (pieces F n m D r.e s)
  let c := (F.unit n ^ 2 / F.k) * 2000
  have key (s) : |v ∅ - v s| ≤ c * ∑ i ∈ s, m.wt i := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      rw [Finset.sum_insert h, add_comm, mul_add]
      exact (abs_sub_le _ (v s) _).trans (add_le_add ih (step F n m D r line eqn s i))
  rw [← both, ← both']
  refine (key _).trans ((mul_le_mul_of_nonneg_left (figures m).2.2.2
    (by have := F.k_pos; unfold c; positivity)).trans ?_)
  exact le_of_eq (by unfold c; ring)

omit [InterpolationSystem] [Digit] in
public theorem CuspPhaseLaws.of_prerequisites [InterpolationSystem] : CuspPhaseLaws where
  wet := inferInstance
  positions := figures
  cents := by intros _ _ f _ _ _ n _ m; exact bill f n m

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp
