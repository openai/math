module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Packets.Fixed
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.FrameOrder
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.TypicalMarks
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Binary
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.HeightBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.PrescribedPoints


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

open ReturnBounds Matrix

attribute [local instance] binary

public theorem ResidueLabelExistence.of_prerequisites (g : HodgeBounds.PuiseuxBounds.DipFacts) : ResidueLabelExistence where
  exists_residueLabel ρ m h b := by
    obtain ⟨r,rfl,hc⟩ := h
    let f := (MarkedSystems.ArithmeticSystem.toDigitRing m).comp r
    let lc := local_mod r hc m
    let i := (imageActionEquiv f lc).symm 1
    let label := fun j => (imageActionEquiv f lc j).val * b
    have inj : Function.Injective label :=
      fun _ _ e => (imageActionEquiv f lc).injective (Subtype.ext (mul_right_cancel e))
    refine ⟨⟨badge f lc, i, ⟨label,inj⟩, fun p j => ?_⟩, ?_⟩
    · exact mul_assoc (f p) _ b
    · change label i = b
      simp [label,i]
  bound {Z I _ _ _ m} u :=
    (Nat.card_le_card_of_injective _ u.label.injective).trans (g.card I m)

private theorem nonempty_by_mass (E : IntermediateField ℚ ℂ) (P : Set (E →+* ℂ))
    (h : 0 < embMass E P) : P.Nonempty := by
  by_contra! e
  simp [e, embMass] at h

public theorem PacketSupply.of_prerequisites (d : Dispatch) : PacketSupply where
  all s _ C c tag returns := by
    let Q i := c.packet s.port.disk (C.sectionAt s.port (tag i))
    have had i : c.δ ≤ embMass c.D (Q i) :=
      d.sent _ _ c returns _
    constructor
    · intro p full i
      rw [Packets.mass, full i, d.mass]
      exact had i
    intro E _ le
    let P i := {w : E →+* ℂ | w.comp (IntermediateField.inclusion le).toRingHom ∈ Q i}
    have nonempty i : (P i).Nonempty :=
      nonempty_by_mass _ _ (c.pos.trans_le ((d.mass le (Q i)).symm ▸ had i))
    choose z mem hz using fun i (w : P i) => w.prop.2
    exact ⟨{
      E := E
      le := le
      P := P
      nonempty := nonempty
      z := fun i w => ⟨z i w,mem i w⟩
      arrives := hz
    },rfl,fun i => rfl⟩

public theorem Tune.depth_le {ε k : ℝ} (he : 0 ≤ ε) (hk : 1 ≤ k) (q : ℕ) :
    ((2 ^ (depth ε k * q^2) : ℕ) : ℝ) ≤ k ^ (ε * (q : ℝ)^2) := by
  -- cf. LocalEstimates.SamplingBound.Blizzard level
  rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul, ← Nat.cast_pow,
    Real.rpow_mul (zero_le_one.trans hk), Real.rpow_natCast]
  apply pow_le_pow_left₀ (by positivity)
  rw [← Real.rpow_natCast]
  have h2 : (1:ℝ) < 2 := by norm_num
  refine (Real.rpow_le_rpow_of_exponent_le h2.le (Nat.floor_le
    (mul_nonneg he (Real.logb_nonneg h2 hk)))).trans_eq ?_
  rw [mul_comm ε, Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) h2.ne' (zero_lt_one.trans_le hk)]

public theorem MovingCost.of_prerequisites
    (m : ResidueLabelExistence) (d : Dispatch) (supply : PacketSupply) : MovingCost where
  estimate he hk t returns full _ _ _ α₀ cheap i := by
    have δ := (supply.all _ t.C _ _ returns).1 _ full i
    have deg := (Nat.cast_le (α := ℝ)).mpr (m.bound t.u) |>.trans (Tune.depth_le he hk _)
    rw [← (d.slopes t.C).degree] at deg
    refine ((div_le_iff₀' t.c.pos).mp cheap).trans (mul_le_mul δ ?_ ?_ (t.c.pos.le.trans δ))
    · rw [Real.rpow_add (zero_lt_one.trans_le hk), mul_comm (_ ^ α₀)]
      exact mul_le_mul_of_nonneg_right deg (by positivity)
    · positivity

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

end

/-!
# Fixed packets

Proofs for the constant sheet and packet-level backing.
Credits as Tune throughout; especially ReturnBounds (Through, Net, Retiming),
MarkedSystems.Around, ArithmeticOrbits (Quiet, Ticket).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits

namespace Tune

open Filter MarkedSystems ReturnBounds Module Function

variable {H Z : Hall} {s : Slip H}

private lemma pts (h : Spot Z) : Subsingleton Z.Pt := by
  refine ⟨fun x y => Sol.ext ?_⟩
  intro v
  obtain ⟨w,rfl⟩ := h v
  rw [x.commutes,y.commutes]

private lemma marks (h : Spot Z) : Subsingleton Z.Mark := by
  have := pts h
  exact ⟨fun x y => congrFun (Z.covering.eq_of_comp_eq continuous_id continuous_const
    (Subsingleton.elim _ _) y rfl) x⟩

private lemma desk {K : IntermediateField ℚ ℂ} [Algebra.IsAlgebraic ℚ K]
    (D : Desk K) : Spot D := by
  intro x
  apply scalar_of_integral
  exact (isIntegral_algHom_iff D.val.toRatAlgHom D.inj).mp
    (Algebra.IsAlgebraic.isAlgebraic _).isIntegral

private def rationals (h : Spot Z) : Z.E ≃ₐ[ℚ] Z.A :=
  AlgEquiv.ofBijective ((algebraMap Z.E Z.A).toRatAlgHom) ⟨(algebraMap Z.E Z.A).injective,h⟩

private lemma baseField (h : Spot Z) : IsField Z.A :=
  (rationals h).symm.toMulEquiv.isField (Field.toIsField _)

variable {T : Type} [CommRing T]

private lemma extField [Algebra Z.A T] [Module.Finite Z.A T] [IsDomain T]
    (h : Spot Z) : IsField T :=
  isField_of_isIntegral_of_isField' (baseField h)

private lemma closedFacts [Algebra Z.A T] [Module.Finite Z.A T] [IsDomain T]
    (h : Spot Z) (c : Catch Z T) :
    Bijective c.point ∧ finrank ℚ c.D = finrank ℚ Z.E * finrank Z.A T := by
  let := (baseField h).toField
  let := (extField (T := T) h).toField
  let := Algebra.compHom T (algebraMap ℚ Z.A)
  have e : Bijective c.point := ⟨c.point.injective,c.onto⟩
  refine ⟨e,?_⟩
  rw [(rationals h).toLinearEquiv.finrank_eq, finrank_mul_finrank]
  exact (AlgEquiv.ofBijective c.point.toRatAlgHom e).symm.toLinearEquiv.finrank_eq

-- cf. ReturnBounds.Net transfer.
private lemma normal [Algebra Z.A T] [Module.Finite Z.A T] [IsDomain T] (h : Spot Z) :
    (∃ c : Catch Z T, Normal c) ∧
    ∀ x : Sol Z.a.toRingHom T, ∃ c : Catch Z T, Normal c ∧
      c.D.val.toRingHom.comp c.point = x.toRingHom := by
  let := (baseField h).toField
  let := (extField (T := T) h).toField
  let := Algebra.compHom T (algebraMap Z.E Z.A)
  let := Algebra.compHom T (algebraMap ℚ Z.A)
  have : FiniteDimensional ℚ Z.A := (rationals h).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ T := .trans ℚ Z.A T
  have go (j : T →ₐ[Z.E] ℂ) : ∃ c : Catch Z T, Normal c ∧
      c.D.val.toRingHom.comp c.point = j.toRingHom := by
    let D := j.fieldRange.restrictScalars ℚ
    let e := j.equivFieldRange
    let e' : T ≃ₐ[ℚ] D := e.restrictScalars ℚ
    have : FiniteDimensional ℚ D := e'.toLinearEquiv.finiteDimensional
    have one : (1:ℝ) ≤ finrank ℚ D := by
      exact_mod_cast (finrank_pos : 0 < finrank ℚ D)
    exact ⟨{
      D := D
      point := e'.toAlgHom.toRingHom
      onto := e'.surjective
      le := fun w hw => j.fieldRange.algebraMap_mem ⟨w,hw⟩
      constant := e.commutes
      δ := 1 / (finrank ℚ D : ℝ)
      pos := one_div_pos.mpr (zero_lt_one.trans_le one)
      le_one := (div_le_one (zero_lt_one.trans_le one)).mpr one
    },rfl,rfl⟩
  have : FiniteDimensional Z.E T := .of_restrictScalars_finite ℚ Z.E T
  obtain ⟨c,hc,-⟩ := go IsAlgClosed.lift
  refine ⟨⟨c,hc⟩, fun x => go ⟨x.toRingHom,fun v => ?_⟩⟩
  exact (x.commutes (algebraMap Z.E Z.A v)).trans (Z.a.commutes v)

variable [Algebra s.Z.A T] [Module.Finite s.Z.A T] [IsDomain T]

private lemma inPacket (h : Fixed s) (c : Catch s.Z T)
    (v : (s.σ → ℂ) → T →+* ℂ)
    (hv : ∀ z ∈ s.port.disk, ∀ a,
      v z (algebraMap s.Z.A T a) = s.Z.loc (s.port.mark z) a) :
    (c.packet s.port.disk v).Nonempty := by
  let z := s.port.center
  have mem := Metric.mem_ball_self (x := z) s.port.pos
  let e := RingEquiv.ofBijective c.point (closedFacts h.point c).1
  refine ⟨(v z).comp e.symm, fun r => ?_, z, mem, RingHom.ext (fun t => ?_)⟩
  · rw [← c.constant]
    change v z (e.symm (e _)) = _
    rw [e.symm_apply_apply, hv z mem, Sol.commutes]
    rfl
  · exact congrArg (v z) (e.symm_apply_apply t)

private lemma arrives (h : Fixed s) (c : Catch s.Z T) : Arrives s c where
  iso := (closedFacts h.point c).1
  degree := (closedFacts h.point c).2
  ht g := by
    unfold Catch.ht
    apply congrArg
    funext i
    have eval (a) : (c.point (algebraMap s.Z.A T a) : ℂ) = s.Z.a a := by
      obtain ⟨w,rfl⟩ := h.point a
      rw [c.constant, s.Z.a.commutes]; rfl
    exact (eval _).trans (DFunLike.congr_fun h.pointed.anchored (g i))
  returns n v _ hv := by
    have : NumberField c.D := {}
    rw [n]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast ((Set.ncard_pos).mpr (inPacket h c v hv))

private lemma closes (h : Fixed s) : Closing (fun _ => s) := by
  have := marks h.point
  intro V mem
  refine Eventually.of_forall fun _ z _ => ?_
  have e : s.mark z = H.zero :=
    (congrArg s.pass.lift (Subsingleton.elim _ _)).trans h.pointed
  exact e.symm ▸ mem_of_mem_nhds mem

private lemma records (d : Dispatch) (h : Fixed s)
    {M : Dart s.Z} (C : EtaleActionCover M) (c : Catch s.Z C.T) : Recorded s C c := by
  have := (d.slopes C).domain
  have := marks h.point
  have key (i : M.I) :
      let P := c.packet s.port.disk (C.sectionAt s.port i)
      P.ncard = 1 ∧ P = {w | w.comp c.point = (C.fiber s.Z.zero i).toRingHom} := by
    intro P
    have ne : P.Nonempty := inPacket h c _ fun z _ a => (C.fiber (s.port.mark z) i).commutes a
    obtain ⟨w,mem⟩ := ne
    have eq (v) (hv : v ∈ P) :
        v.comp c.point = (C.fiber s.Z.zero i).toRingHom := by
      obtain ⟨z,-,r⟩ := hv.2
      rw [r,EtaleActionCover.sectionAt,Subsingleton.elim (s.port.mark z) s.Z.zero]
    have back (v : c.D →+* ℂ)
        (hv : v.comp c.point = (C.fiber s.Z.zero i).toRingHom) : v = w :=
      DFunLike.coe_injective (c.onto.injective_comp_right (
        congrArg DFunLike.coe (hv.trans (eq w mem).symm)))
    exact ⟨Set.ncard_eq_one.mpr ⟨w,Set.Subset.antisymm
        (fun v hv => back v (eq v hv)) (Set.singleton_subset_iff.mpr mem)⟩,
      Set.ext (fun v => ⟨eq v, fun hv => (back v hv).symm ▸ mem⟩)⟩
  refine ⟨key, ?_⟩
  intro _ _ p full i
  rw [Packets.mass, full i, d.mass, embMass, (key _).1,
    (arrives h c).degree, (d.slopes C).degree, Nat.cast_mul, Nat.cast_one]

private abbrev toll (s : Slip H) := (finrank ℚ s.Z.E : ℝ)

private lemma definingFieldDegree_pos (s : Slip H) : 0 < toll s := by
  exact_mod_cast (finrank_pos : 0 < finrank ℚ s.Z.E)

variable {τ : Type} [Fintype τ]

-- cf. ReturnBounds.Retiming Stage.little_log_k
private lemma budget (s : Slip H) (b : ℝ) {α : ℝ} (pos : 0 < α) :
    ∀ᶠ k in (atTop : Filter ℝ), (b + Real.log k) * toll s ≤ k ^ α := by
  have : Grows atTop (fun k : ℝ => k) := ⟨tendsto_id⟩
  have l : Quiet atTop (fun k : ℝ => k) Real.log := by
    intro δ h
    filter_upwards [(isLittleO_log_rpow_atTop h).bound zero_lt_one,
      eventually_ge_atTop 0] with k r hk
    rwa [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hk δ)] at r
  filter_upwards [((Quiet.const b).add l |>.mul (Quiet.const (toll s))) α pos]
    with k r using le_trans (le_abs_self _) r

private lemma bids (h : Fixed s) (g : τ → H.A) :
    (∃ L, s.port.Offers s.pass g (CoarseCost L)) ∧
    ∀ α, 0 < α → ∀ᶠ k in atTop, s.port.Offers s.pass g (FineCost k α) := by
  constructor
  · refine ⟨max (1 + Arith.affineHeight (H.a ∘ g)) (toll s),?_⟩
    intro T _ _ _ _ _
    obtain ⟨c,n⟩ := (normal (T := T) h.point).1
    have a := arrives h c
    refine ⟨c,a.returns n, ?_, ?_⟩
    · rw [a.ht]
      exact le_max_left ..
    · rw [n,one_div_one_div,a.degree,Nat.cast_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  · intro α pos
    filter_upwards [budget s (1 + Arith.affineHeight (H.a ∘ g)) pos] with k hk
    intro T _ _ _ _ _
    obtain ⟨c,n⟩ := (normal (T := T) h.point).1
    have a := arrives h c
    refine ⟨c,a.returns n,?_⟩
    rw [FineCost,n,one_div,div_inv_eq_mul,a.degree,Nat.cast_mul,a.ht,← mul_assoc,mul_comm]
    exact mul_le_mul_of_nonneg_left hk (by positivity)

private lemma funded (h : Fixed s) {k : ℕ → ℝ} (grow : Tendsto k atTop atTop) :
    SlowCostSequence (fun _ => s) k ∧ ∀ α, 0 < α → Fine (fun _ => s) k α := by
  obtain ⟨F,hF⟩ := Algebra.FiniteType.out (R := H.E) (A := H.A)
  let g : F → H.A := Subtype.val
  have gen : Algebra.adjoin H.E (Set.range g) = ⊤ := by rwa [Subtype.range_val]
  have : Grows atTop k := ⟨grow⟩
  constructor
  · obtain ⟨L,hL⟩ := (bids h g).1
    exact ⟨grow, closes h, _, inferInstance, g, gen, fun _ => L, Quiet.const L,
      Eventually.of_forall fun _ => hL⟩
  · intro α pos
    exact ⟨grow, closes h, _, half_lt_self pos, _, inferInstance, g, gen,
      grow.eventually ((bids h g).2 _ (half_pos pos))⟩

private lemma constantPointData (d : Dispatch) (m : ResidueLabelExistence) (h : Fixed s) :
    ConstantPointData s where
  mark z := by
    have := marks h.point
    exact (congrArg s.pass.lift (Subsingleton.elim _ _)).trans h.pointed
  closes := closes h
  closed _ _ _ _ _ := ⟨(normal h.point).1,(normal h.point).2,arrives h⟩
  records := records d h
  bound t f i := by
    rw [(records d h t.C t.c).mass _ f]
    exact one_div_le_one_div_of_le (mul_pos (definingFieldDegree_pos _) (by exact_mod_cast Nat.card_pos))
      (mul_le_mul_of_nonneg_left (by exact_mod_cast m.bound t.u) (definingFieldDegree_pos _).le)
  cost {I _ _ _ _} g {ε α} he lt := by
    filter_upwards [budget s (1 + Arith.affineHeight (H.a ∘ g)) (sub_pos.mpr lt),
      eventually_ge_atTop 1] with k bk hk
    intro _ _ t f i
    have := (d.slopes t.C).domain
    rw [(records d h t.C t.c).mass _ f, one_div, ← div_eq_inv_mul, (arrives h t.c).ht]
    have count : 0 < (Nat.card t.u.M.I : ℝ) := by exact_mod_cast Nat.card_pos
    have kp : 0 < k := zero_lt_one.trans_le hk
    rw [le_div_iff₀ (mul_pos (definingFieldDegree_pos _) count), ← mul_assoc]
    have depth := ((Nat.cast_le (α := ℝ)).mpr (m.bound t.u)).trans (depth_le he hk _)
    refine (mul_le_mul bk depth count.le (by positivity)).trans_eq ?_
    rw [← Real.rpow_add kp, sub_add_cancel]

public theorem FixedPackets.of_prerequisites (d : Dispatch) (m : ResidueLabelExistence) :
    FixedPackets where
  point h := ⟨pts h,marks h⟩
  life := constantPointData d m
  spread {H Z} _ mem := by
    let ψ := (algebraMap Z.E Z.A).comp (H.a.toRingHom.codRestrict Z.E mem)
    have eq : Z.a.toRingHom.comp ψ = H.a.toRingHom := RingHom.ext fun x => Z.a.commutes ⟨_,mem x⟩
    obtain ⟨g,-,p⟩ := hom_of_point H.a Z.a ψ eq
    obtain ⟨f,-,h⟩ := Hom.Anchored.exists_pointed p
    exact ⟨f,h⟩
  nf E _ := by
    -- Hall as in MarkedSystems.Around
    exact ⟨{
      E := E
      A := E
      smooth := {}
      geometric F _ _ := (Algebra.TensorProduct.lid E F).injective.isDomain _
      a := ⟨algebraMap E ℂ, fun _ => rfl⟩
    }, surjective_id, rfl⟩

public theorem ChoosingPackets.of_prerequisites (m : ResidueLabelExistence) (p : PacketSupply)
    (c : MovingCost) (f : FixedPackets) : ChoosingPackets :=
  ⟨m,p,c,f⟩

end Tune

public theorem Steady.of_prerequisites : Steady where
  desk := Tune.desk
  still p f h _ grow := Tune.funded (s := spot f) ⟨p,h⟩ grow

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
