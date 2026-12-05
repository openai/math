module

public import OAI.Yamabe.Degree.Families
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.LocallyConstant.Basic
import OAI.Yamabe.Gauge.OrbitSpace
import OAI.Yamabe.Gauge.Conjugation
import OAI.Yamabe.Fredholm.ContractibleBase

namespace OAI

/-!
# Equivariant equations, linearizations and orientations

The index and determinant orientation theory for pairs applies pointwise
to the linearizations of equivariant equations. We also study global
equations and the orientability obstruction given by the action of the
component group.
-/

set_option autoImplicit false

public section
noncomputable section

open Set Filter
open scoped Topology ContDiff
namespace Yamabe.Degree
open Yamabe.Gauge Yamabe.Manifolds

variable {G X Y : Type}
  [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [CompleteSpace X] [CompleteSpace Y]

variable {a : AffineAction G X} {b : SmoothRepresentation G Y} {x : X} {i : ℤ}
variable {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q]

/-! ## Topology of isolated solution sets -/

section
variable {f : X → Y} {K K' : Set X}

omit [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
theorem IsolatedLocus.isClosed (h : IsolatedLocus a f K) (ha : a.Regular) : IsClosed K := by
  have := ha.metrizableSpace
  exact isolatedLocus_closed_T2 h

omit [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
theorem IsolatedLocus.inter (h : IsolatedLocus a f K) (h' : IsolatedLocus a f K')
    (ha : a.Regular) :
    IsolatedLocus a f (K ∩ K') := by
  have := ha.metrizableSpace
  exact isolatedLocus_inter_T2 h h'

omit [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y] in
theorem IsolatedLocus.diff (h : IsolatedLocus a f K) (h' : IsolatedLocus a f K')
    (ha : a.Regular) :
    IsolatedLocus a f (K \ K') := by
  have := ha.metrizableSpace
  exact isolatedLocus_diff_T2 h h'

end

/-! ## Equivariance and the linearization -/

section
variable {f : X → Y} {K : Set X} {o : OrientationField a f}

omit [CompleteSpace X] [CompleteSpace Y] in
theorem Equivariant.vel (h : Equivariant a b f) (hf : DifferentiableAt ℝ f x) :
    (fderiv ℝ f x).comp (a.velocity x) = b.d (f x) := by
  have hd : HasFDerivAt f (fderiv ℝ f x) (a.act (Lie.exp G 0) x) := by
    rw [Lie.exp_zero, a.one_act]; exact hf.hasFDerivAt
  exact (hd.comp 0 (a.hasFDerivAt_velocity x)).unique
    ((b.hasFDerivAt_d (f x)).congr_of_eventuallyEq (Eventually.of_forall fun _ => h _ _))

omit [CompleteSpace X] [CompleteSpace Y] in
theorem Equivariant.compact (h : Equivariant a b f) (hb : b.CompactDerivative) (x : X) :
    IsCompactOperator ((fderiv ℝ f x).comp (a.velocity x)) := by
  by_cases hd : DifferentiableAt ℝ f x
  · rw [h.vel hd]; exact hb _
  · rw [fderiv_zero_of_not_differentiableAt hd, ContinuousLinearMap.zero_comp]
    exact isCompactOperator_zero

omit [CompleteSpace X] [CompleteSpace Y] in
theorem Equivariant.derivative_comp_velocity (h : Equivariant a b f) (hx : f x = 0) :
    (fderiv ℝ f x).comp (a.velocity x) = 0 := by
  by_cases hd : DifferentiableAt ℝ f x
  · rw [h.vel hd, hx, b.d_zero]
  · rw [fderiv_zero_of_not_differentiableAt hd, ContinuousLinearMap.zero_comp]

omit [CompleteSpace X] [CompleteSpace Y] in
theorem Equivariant.free (h : Equivariant a b f) (_ha : a.Regular)
    (hg : (linearization a f x).IsFredholm)
    (hx : f x = 0) (hx' : a.Free x) : (linearization a f x).Free :=
  ⟨hg, fun ξ => DFunLike.congr_fun (h.derivative_comp_velocity hx) ξ, hx'.injective_velocity⟩

omit [CompleteSpace X] [CompleteSpace Y] in
theorem OrientedEquation.linearization_free (h : OrientedEquation a b f K o) (hx : x ∈ K) :
    (linearization a f x).Free :=
  h.equiv.free h.aGood (h.soundAt hx).fredholm (h.zero x hx) (h.free x hx)

omit [CompleteSpace X] in
private theorem velocity_ad (a : AffineAction G X) (g : G) (x : X) :
    (a.velocity (a.act g x)).comp (Lie.Ad G g).toContinuousLinearMap =
      (a.lin g).toContinuousLinearMap.comp (a.velocity x) := by
  have hl : HasFDerivAt (fun ξ => a.act (Lie.exp G ξ) (a.act g x))
      (a.velocity (a.act g x)) (Lie.Ad G g 0) := by
    rw [map_zero]; exact a.hasFDerivAt_velocity _
  have hr := (a.hasFDerivAt_act g _).comp 0 (a.hasFDerivAt_velocity x)
  apply (hl.comp 0 (Lie.Ad G g).hasFDerivAt).unique
  apply hr.congr_of_eventuallyEq
  refine Eventually.of_forall fun ξ => ?_
  dsimp only [Function.comp_apply]
  rw [Lie.exp_Ad, ← a.mul_act, inv_mul_cancel_right, a.mul_act]

omit [CompleteSpace Y] [CompleteSpace X] in
theorem Equivariant.iso (h : Equivariant a b f) (g : G) (x : X) :
    OperatorPair.Iso (linearization a f x) (linearization a f (a.act g x)) (a.lin g) (b.lin g) (Lie.Ad G g) := by
  refine ⟨fun u => DFunLike.congr_fun (velocity_ad a g x) u, fun v => ?_⟩
  have he : fderiv ℝ ((fun z => f (z + a.shift g)) ∘ a.lin g) x =
      fderiv ℝ ((b.lin g) ∘ f) x :=
    congrArg (fun F : X → Y => fderiv ℝ F x) (funext (h g))
  rw [(a.lin g).comp_right_fderiv, fderiv_comp_add_right, (b.lin g).comp_fderiv] at he
  exact DFunLike.congr_fun he v

end

omit [CompleteSpace X] [CompleteSpace Y] in
theorem continuousAt_linearization (a : AffineAction G X) {f : X → Y}
    (hf : ContDiffAt ℝ ∞ f x) : ContinuousAt (linearization a f) x :=
  OperatorPair.tendsto_iff.mpr ⟨a.continuous_velocity.continuousAt, hf.continuousAt_fderiv (by simp)⟩

omit [CompleteSpace X] [CompleteSpace Y] in
theorem SmoothFamilyAt.continuousAt_linearization {f : P → X → Y} {p : P}
    (hf : SmoothFamilyAt f p x) (a : AffineAction G X) :
    ContinuousAt (fun z => linearization a (f z.1) z.2) (p,x) :=
  OperatorPair.tendsto_iff.mpr ⟨(a.continuous_velocity.comp continuous_snd).continuousAt, hf.2.2⟩

/-! ## Fredholm index -/

section
variable {f : X → Y}

theorem FredholmEquation.perturb {g : X → Y} (hf : FredholmEquation a b f i)
    (he : Equivariant a b g) (hs : ContDiff ℝ ∞ g)
    (hc : ∀ x, IsCompactOperator (fderiv ℝ g x - fderiv ℝ f x)) :
    FredholmEquation a b g i := by
  have hn (x : X) : (linearization a f x).AgreeModuloCompact (linearization a g x) :=
    (show (linearization a g x).AgreeModuloCompact (linearization a f x) from
      ⟨hf.aGood.compact_velocity_sub x x, hc x⟩).symm
  exact ⟨hf.aGood, hf.bGood, he, hs, fun x => (hn x).fredholm (hf.fredholm x),
    fun x => ((hn x).index_eq (hf.fredholm x)).symm.trans (hf.index x)⟩

theorem FredholmEquation.iff_at (ha : a.Regular) (hb : b.CompactDerivative)
    (he : Equivariant a b f) (hs : ContDiff ℝ ∞ f)
    (hc : ∀ y, IsCompactOperator (fderiv ℝ f y - fderiv ℝ f x)) :
    FredholmEquation a b f i ↔ (linearization a f x).IsFredholm ∧ (linearization a f x).index = i := by
  have hn (y : X) : (linearization a f x).AgreeModuloCompact (linearization a f y) :=
    (show (linearization a f y).AgreeModuloCompact (linearization a f x) from ⟨ha.compact_velocity_sub y x, hc y⟩).symm
  exact ⟨fun h => ⟨h.fredholm x, h.index x⟩,
    fun h => ⟨ha, hb, he, hs, fun y => (hn y).fredholm h.1,
      fun y => ((hn y).index_eq h.1).symm.trans h.2⟩⟩

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem continuous_linearization (a : AffineAction G X) (hs : ContDiff ℝ ∞ f) :
    Continuous (linearization a f) :=
  continuous_iff_continuousAt.mpr fun _ => continuousAt_linearization a hs.contDiffAt

theorem exists_global (ha : a.Regular) (hb : b.CompactDerivative)
    (he : Equivariant a b f) (hs : ContDiff ℝ ∞ f) (hg : ∀ x, (linearization a f x).IsFredholm) :
    ∃ i, FredholmEquation a b f i :=
  ⟨_, ha, hb, he, hs, hg, fun x => OperatorPair.index_constant (continuous_linearization a hs) hg x 0⟩

end

section
variable {f : P → X → Y}

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem continuous_joint_linearization (a : AffineAction G X)
    (hc : ∀ p x, SmoothFamilyAt f p x) :
    Continuous (fun z : P × X => linearization a (f z.1) z.2) :=
  continuous_iff_continuousAt.mpr fun z => (hc z.1 z.2).continuousAt_linearization a

theorem family_global [PreconnectedSpace P] (hf : ∀ p, ∃ j, FredholmEquation a b (f p) j)
    (hc : ∀ p x, SmoothFamilyAt f p x) (p q : P) :
    FredholmEquation a b (f p) i ↔ FredholmEquation a b (f q) i := by
  have hg (z : P × X) : (linearization a (f z.1) z.2).IsFredholm := (hf _).choose_spec.fredholm _
  have step (r s : P) (hr : FredholmEquation a b (f r) i) : FredholmEquation a b (f s) i :=
    { (hf s).choose_spec with index := fun x =>
        (OperatorPair.index_constant (continuous_joint_linearization a hc) hg (s,x) (r,x)).trans (hr.index x) }
  exact ⟨step p q, step q p⟩

end

open Yamabe.Fredholm

/-! ## Signs and counts -/

section
variable {f : X → Y} {K : Set X} {o : OrientationField a f}

omit [CompleteSpace X] [CompleteSpace Y] in
theorem abs_weight (a : AffineAction G X) (f : X → Y) (o : OrientationField a f) (x : X) :
    |weight a f o x| = 1 := by
  rw [weight, ← Int.natCast_natAbs, Int.units_natAbs, Int.natCast_one]

theorem OrientedEquation.weight_eq (h : OrientedEquation a b f K o) (hr : RegularZero f K)
    (hx : x ∈ K) {y : X} (hy : a.orbitProjection y = a.orbitProjection x) :
    weight a f o y = weight a f o x := by
  obtain ⟨g, rfl⟩ := a.q_eq_q.mp hy.symm
  have hs := h.soundAt hx
  have he := hs.respects g
  unfold InvariantOrientation at he
  unfold weight
  rw [← he, (h.equiv.iso g x).crossSign_isoTransport (h.linearization_free hx) hs.index (hr x hx)]

theorem OrientedEquation.signedCount_eq (h : OrientedEquation a b f K o) (hr : RegularZero f K)
    {s : Set X} (hs : Set.BijOn a.orbitProjection s (a.orbitProjection '' K)) :
    signedCount a f K o = ∑ᶠ x ∈ s, weight a f o x := by
  symm
  refine finsum_mem_eq_of_bijOn a.orbitProjection hs (fun y hy => ?_)
  exact (h.weight_eq hr ((isolatedLocus_q_image h.toIsolatedLocus).mp (hs.mapsTo hy))
    (Quotient.out_eq (a.orbitProjection y))).symm

omit [CompleteSpace X] [CompleteSpace Y] in
theorem weight_smul (s : ℤˣ) (x : X) :
    weight a f (s • o) x = (s : ℤ) * weight a f o x := by
  rw [weight, Pi.smul_apply, SignEquiv.map_smul]
  rfl

omit [CompleteSpace X] [CompleteSpace Y] in
theorem InvariantOrientation.smul {g : G} (h : InvariantOrientation a b f o x g) (s : ℤˣ) :
    InvariantOrientation a b f (s • o) x g := by
  unfold InvariantOrientation at *
  rw [Pi.smul_apply, Pi.smul_apply, SignEquiv.map_smul, h]

theorem FredholmDataAt.smul (h : FredholmDataAt a b f o i x) (s : ℤˣ) :
    FredholmDataAt a b f (s • o) i x :=
  ⟨h.sm, h.fredholm, h.index, fun g => (h.respects g).smul s, h.plim.smul OperatorPair.coherent s⟩

theorem OrientedEquation.smul (h : OrientedEquation a b f K o) (s : ℤˣ) :
    OrientedEquation a b f K (s • o) :=
  ⟨h.toIsolatedLocus, h.aGood, h.bGood, h.equiv, fun y hy =>
    (h.sound y hy).mono fun _ hz => hz.smul s⟩

end

section
variable {f : P → X → Y} {K : P → Set X} {o : ∀ p, OrientationField a (f p)} {p : P}

theorem FamilyDataAt.smul (h : FamilyDataAt a b f o i p x) (s : ℤˣ) :
    FamilyDataAt a b f (s • o) i p x :=
  ⟨h.familyC, h.fredholm, h.index, fun g => (h.respects g).smul s, h.plim.smul OperatorPair.coherent s⟩

theorem OrientedFamilyAt.smul (h : OrientedFamilyAt a b f K o p) (s : ℤˣ) :
    OrientedFamilyAt a b f K (s • o) p :=
  ⟨h.toIsolatedFamilyAt, h.aGood, h.bGood, h.equiv, fun y hy =>
    (h.sound y hy).mono fun _ hz => hz.smul s⟩

end

/-! ## Action on orientations -/

private theorem other_sign {A : Type*} [Torsor ℤˣ A] {u v : A} (h : u ≠ v) :
    u = (-1 : ℤˣ) • v := by
  have he := (sdiv_smul u v).symm
  rcases Int.units_eq_one_or (u /ₛ v) with h1 | h1
  · rw [h1, one_smul] at he; contradiction
  rwa [h1] at he

private theorem compare_signs {A : Type*} [Torsor ℤˣ A] (u v w : A) :
    u = w ↔ (u = v ↔ v = w) := by
  constructor
  · rintro rfl; exact eq_comm
  intro h
  by_cases e : u = v
  · exact e.trans (h.mp e)
  · exact (other_sign e).trans (other_sign (Ne.symm (h.not.mp e))).symm

section
variable {f : X → Y}

theorem invariantOrientation_one (hx : (linearization a f x).IsFredholm)
    (b : SmoothRepresentation G Y)
    (o : OrientationField a f) : InvariantOrientation a b f o x 1 := by
  unfold InvariantOrientation
  rw [a.one_act, map_one, map_one, map_one]
  exact hx.isoTransport_refl _

theorem Equivariant.invariantOrientation_mul (he : Equivariant a b f)
    (hx : (linearization a f x).IsFredholm) (o : OrientationField a f) (h g : G) :
    InvariantOrientation a b f o x (h * g) ↔
      (InvariantOrientation a b f o x g ↔ InvariantOrientation a b f o (a.act g x) h) := by
  unfold InvariantOrientation
  rw [a.mul_act, map_mul, map_mul, map_mul]
  let M (y : X) (k : G) :=
    (linearization a f y).isoTransport (linearization a f (a.act k y)) (a.lin k) (b.lin k) (Lie.Ad G k)
  have heq := (he.iso g x).isoTransport_trans (he.iso h (a.act g x)) hx (o x)
  have aux {u v : (linearization a f (a.act h (a.act g x))).Orientation} (e : u = v) {w} :
      u = w ↔ v = w := by rw [e]
  refine ((aux heq).trans (compare_signs _ (M _ h (o (a.act g x))) _)).trans ?_
  exact iff_congr ((M _ h).apply_injective) Iff.rfl

omit [LieGroup G] in
private theorem continuous_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : G →G (E ≃L[ℝ] E)) : Continuous (fun g => (p g).toContinuousLinearMap) :=
  (SmoothRepresentation.smooth_lin ⟨p⟩).continuous

theorem pairOrientationLimit_act {ι : Type*} {l : Filter ι}
    {F : ι → X → Y} {xs : ι → X} {g : G} {gs : ι → G}
    {o : (linearization a f x).Orientation} {os : ∀ j, (linearization a (F j) (xs j)).Orientation}
    (ho : PairOrientationLimit l (fun j => linearization a (F j) (xs j)) os (linearization a f x) o)
    (he : Equivariant a b f) (hes : ∀ᶠ j in l, Equivariant a b (F j))
    (hg : Tendsto gs l (𝓝 g)) :
    PairOrientationLimit l (fun j => linearization a (F j) (a.act (gs j) (xs j)))
      (fun j => (linearization a (F j) (xs j)).isoTransport _ (a.lin (gs j)) (b.lin (gs j))
        (Lie.Ad G (gs j)) (os j))
      (linearization a f (a.act g x))
      ((linearization a f x).isoTransport _ (a.lin g) (b.lin g) (Lie.Ad G g) o) :=
  PairOrientationLimit.imap ho (he.iso g x) (hes.mono fun _ he' => he'.iso _ _)
    (((continuous_clm a.lin).tendsto g).comp hg)
    (((continuous_clm b.lin).tendsto g).comp hg)
    (((continuous_clm (Lie.Ad G)).tendsto g).comp hg)

end

/-! ## Fredholm orientations

Pull back the orientation sign system to configuration space.
Since the latter is contractible, a section exists, unique up to sign.
For the comparison under a fixed gauge element, the sign is locally
constant, hence constant.
-/

section
variable {f : X → Y} {o o' : OrientationField a f} {g : G}

theorem FredholmEquation.exists_orient (hf : FredholmEquation a b f i) :
    ∃ o, ContinuousOrientation a f o :=
  OperatorPair.coherent.exists_cont (continuous_linearization a hf.sm) hf.fredholm

theorem FredholmEquation.exists_orient_eq (hf : FredholmEquation a b f i)
    (x : X) (u : (linearization a f x).Orientation) :
    ∃ o, ContinuousOrientation a f o ∧ o x = u :=
  OperatorPair.coherent.lift_contract (continuous_linearization a hf.sm) hf.fredholm x u

theorem ContinuousOrientation.smul (ho : ContinuousOrientation a f o) (s : ℤˣ) :
    ContinuousOrientation a f (s • o) :=
  fun x => (ho x).smul OperatorPair.coherent s

omit [CompleteSpace X] [CompleteSpace Y] in
theorem ContinuousOrientation.eq (ho : ContinuousOrientation a f o)
    (ho' : ContinuousOrientation a f o') (h : o x = o' x) : o = o' :=
  SignBundle.ContinuousSection.eq ho ho' h

theorem ContinuousOrientation.uniq (ho : ContinuousOrientation a f o)
    (ho' : ContinuousOrientation a f o') : ∃ s : ℤˣ, o' = s • o :=
  ⟨o' 0 /ₛ o 0, ho'.eq (ho.smul _) (sdiv_smul _ _).symm⟩

theorem FredholmEquation.positive_iff (hf : FredholmEquation a b f i)
    (ho : ContinuousOrientation a f o)
    (x : X) : PreservesOrientation a b f g ↔ InvariantOrientation a b f o x g := by
  refine ⟨fun h => h o ho x, fun h => ?_⟩
  have hl : IsLocallyConstant (fun y => InvariantOrientation a b f o y g) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun y => ?_
    have h₁ := pairOrientationLimit_act (ho y) hf.equiv (Eventually.of_forall fun _ => hf.equiv)
      (tendsto_const_nhds (x := g))
    have h₂ := (ho (a.act g y)).comp ((a.continuous_act_const g).tendsto y)
    exact (h₁.eventually_eq_iff h₂).mono fun _ he => propext he
  intro o' ho' y
  obtain ⟨s, rfl⟩ := ho.uniq ho'
  have hy : InvariantOrientation a b f o y g := Eq.mp (hl.apply_eq_of_preconnectedSpace x y) h
  exact hy.smul s

theorem FredholmEquation.positive_one (hf : FredholmEquation a b f i) :
    PreservesOrientation a b f 1 :=
  fun o _ x => invariantOrientation_one (hf.fredholm x) b o

theorem FredholmEquation.positive_mul (hf : FredholmEquation a b f i) (g h : G) :
    PreservesOrientation a b f (g * h) ↔ (PreservesOrientation a b f g ↔ PreservesOrientation a b f h) := by
  obtain ⟨o, ho⟩ := hf.exists_orient
  rw [hf.positive_iff ho 0, hf.equiv.invariantOrientation_mul (hf.fredholm 0),
    ← hf.positive_iff ho, ← hf.positive_iff ho]
  exact iff_comm

theorem FredholmEquation.positive_inv (hf : FredholmEquation a b f i) (g : G) :
    PreservesOrientation a b f g⁻¹ ↔ PreservesOrientation a b f g :=
  (hf.positive_mul _ _).mp (by rw [inv_mul_cancel]; exact hf.positive_one)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem FredholmEquation.soundAt (hf : FredholmEquation a b f i) (hor : Orientable a b f)
    (ho : ContinuousOrientation a f o) (x : X) :
    FredholmDataAt a b f o i x :=
  ⟨hf.sm.contDiffAt, hf.fredholm x, hf.index x, fun g => hor g o ho x, ho x⟩

omit [CompleteSpace X] [CompleteSpace Y] in
theorem FredholmEquation.valid {K : Set X} (hf : FredholmEquation a b f 0)
    (hor : Orientable a b f)
    (ho : ContinuousOrientation a f o) (hK : IsolatedLocus a f K) :
    OrientedEquation a b f K o :=
  ⟨hK, hf.aGood, hf.bGood, hf.equiv,
    fun _ _ => Eventually.of_forall (hf.soundAt hor ho)⟩

end

/-! ## Family version

Even if the parameter space isn't contractible, we locally in the
parameter have orientations continuous jointly on the whole fiber.
This gives the local constancy of positivity (regardless of whether
the problem is orientable).
-/

private theorem section_over_fiber [ContractibleSpace Q]
    {B : Type*} [TopologicalSpace B] {E : B → Type*} [∀ b, Torsor ℤˣ (E b)] {D : SignBundle E}
    (hd : D.Coherent) {f : P × Q → B} (hc : Continuous f) (hg : ∀ z, D.admissible (f z)) (p : P) :
    ∃ o, ∀ᶠ q in 𝓝 p, ∀ y, D.Converges (𝓝 (q,y)) f o (f (q,y)) (o (q,y)) := by
  -- Contract the fiber.
  obtain ⟨c, h⟩ := id_nullhomotopic Q
  obtain ⟨H⟩ := h.symm
  let F := fun z : P × Q => fun t => f (z.1, H (t,z.2))
  have hF : Continuous (Function.uncurry F) :=
    hc.comp (continuous_fst.fst.prodMk
      (H.continuous.comp (continuous_snd.prodMk continuous_fst.snd)))
  have hF0 (z : P × Q) : F z 0 = f (z.1,c) := by simp [F]
  have hF1 : (fun z => F z 1) = f := by ext; simp [F]
  -- At the center choose a section by local chart.
  obtain ⟨v⟩ : Nonempty (E (f (p,c))) := inferInstance
  let s := fun z => (D.identify (f (p,c)) (F z 0)).symm v
  have he : ∀ᶠ q in 𝓝 p, D.Chart (f (p,c)) (f (q,c)) := by
    have ht : Tendsto (fun q => f (q,c)) (𝓝 p) (𝓝 (f (p,c))) :=
      (hc.comp (continuous_id.prodMk continuous_const)).tendsto p
    exact (ht.eventually (hd.eventually_chart (hg _))).mono (fun _ hq => hq (hg _))
  -- Transport the choice to the original family.
  rw [← hF1]
  refine ⟨fun z => D.pathTransport (F z) (s z), ?_⟩
  filter_upwards [he] with q hq y
  have hFc (z : P × Q) : Continuous (F z) :=
    hF.comp (continuous_const.prodMk continuous_id)
  apply hd.lim_pathTransport (hFc (q,y)) (fun _ => hg _)
    (Eventually.of_forall fun z => ⟨hFc z, fun _ => hg _⟩)
    (fun t => by rw [← nhds_prod_eq]; exact hF.tendsto _)
  have hh : D.Chart (f (p,c)) (F (q,y) 0) := by rw [hF0]; exact hq
  exact hh.lim (hg _) (Eventually.of_forall fun _ => hg _)
    ((hF.comp (continuous_id.prodMk continuous_const)).tendsto _)
    (Eventually.of_forall fun _ => by simp [s])

section
variable {f : P → X → Y}

private abbrev ContinuousOrientationAt (a : AffineAction G X) (f : P → X → Y)
    (o : ∀ p, OrientationField a (f p)) (p : P) :=
  ∀ x, PairOrientationLimit (𝓝 (p,x)) (fun z => linearization a (f z.1) z.2) (fun z => o z.1 z.2)
    (linearization a (f p) x) (o p x)

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem ContinuousOrientationAt.fiber {p : P} {o : ∀ p, OrientationField a (f p)}
    (h : ContinuousOrientationAt a f o p) :
    ContinuousOrientation a (f p) (o p) :=
  fun x => (h x).comp (tendsto_const_nhds.prodMk_nhds tendsto_id)

omit [CompleteSpace X] [CompleteSpace Y] in
private theorem ContinuousOrientationAt.sound {p : P} {o : ∀ p, OrientationField a (f p)}
    (h : ContinuousOrientationAt a f o p)
    (hp : FredholmEquation a b (f p) i) (hc : ∀ y, SmoothFamilyAt f p y)
    (hor : Orientable a b (f p)) (x : X) :
    FamilyDataAt a b f o i p x :=
  ⟨hc x, hp.fredholm x, hp.index x, fun g => hor g _ h.fiber x, h x⟩

private theorem exists_continuousOrientationAt (hf : ∀ p, ∃ j, FredholmEquation a b (f p) j)
    (hc : ∀ p x, SmoothFamilyAt f p x) (p : P) :
    ∃ o, ∀ᶠ q in 𝓝 p, ContinuousOrientationAt a f o q := by
  obtain ⟨o, ho⟩ := section_over_fiber OperatorPair.coherent (continuous_joint_linearization a hc)
    (fun z => (hf z.1).choose_spec.fredholm z.2) p
  exact ⟨fun q y => o (q,y), ho⟩

theorem family_positive_lc (hf : ∀ p, ∃ j, FredholmEquation a b (f p) j)
    (hc : ∀ p x, SmoothFamilyAt f p x) :
    IsLocallyConstant (fun z : P × G => PreservesOrientation a b (f z.1) z.2) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨p, g⟩
  obtain ⟨o, ho⟩ := exists_continuousOrientationAt hf hc p
  have hp := ho.self_of_nhds
  have ht : Tendsto (fun z : P × G => (z.1, (0 : X))) (𝓝 (p,g)) (𝓝 (p,0)) :=
    (continuous_fst.prodMk continuous_const).tendsto _
  have ht' : Tendsto (fun z : P × G => (z.1, a.act z.2 0)) (𝓝 (p,g)) (𝓝 (p,a.act g 0)) :=
    (continuous_fst.prodMk (a.continuous_act.comp (continuous_snd.prodMk continuous_const))).tendsto _
  have h₁ := pairOrientationLimit_act ((hp 0).comp ht) (hf p).choose_spec.equiv
    (Eventually.of_forall fun _ => (hf _).choose_spec.equiv) (continuous_snd.tendsto (p,g))
  have h₂ := (hp (a.act g 0)).comp ht'
  filter_upwards [(continuous_fst.tendsto (p,g)).eventually ho, h₁.eventually_eq_iff h₂]
    with z hz he
  rw [(hf z.1).choose_spec.positive_iff hz.fiber 0,
    (hf p).choose_spec.positive_iff hp.fiber 0]
  exact propext he

theorem family_positive [PreconnectedSpace P] (hf : ∀ p, FredholmEquation a b (f p) i)
    (hc : ∀ p x, SmoothFamilyAt f p x) (p q : P) (g : G) :
    PreservesOrientation a b (f p) g ↔ PreservesOrientation a b (f q) g :=
  have hl : IsLocallyConstant (fun r => PreservesOrientation a b (f r) g) :=
    (family_positive_lc (fun r => ⟨_, hf r⟩) hc).comp_continuous
      (continuous_id.prodMk continuous_const)
  Iff.of_eq (hl.apply_eq_of_preconnectedSpace p q)

theorem family_orientable [PreconnectedSpace P] (hf : ∀ p, FredholmEquation a b (f p) i)
    (hc : ∀ p x, SmoothFamilyAt f p x) (p q : P) :
    Orientable a b (f p) ↔ Orientable a b (f q) :=
  forall_congr' (family_positive hf hc p q)

theorem family_exists_sound_local {f : P → X → Y}
    (hf : ∀ p, FredholmEquation a b (f p) i)
    (hc : ∀ p x, SmoothFamilyAt f p x)
    (hp : ∀ p, Orientable a b (f p))
    (p : P) (x : X) (u : (linearization a (f p) x).Orientation) :
    ∃ o, (∀ᶠ q in 𝓝 p, ∀ y, FamilyDataAt a b f o i q y) ∧ o p x = u := by
  obtain ⟨o, ho⟩ := exists_continuousOrientationAt (fun r => ⟨_, hf r⟩) hc p
  refine ⟨(u /ₛ o p x : ℤˣ) • o, ?_, sdiv_smul ..⟩
  exact ho.mono fun q hq y => (hq.sound (hf q) (hc q) (hp q) y).smul _

theorem family_exists_sound [ContractibleSpace P]
    (hf : ∀ p, FredholmEquation a b (f p) i)
    (hc : ∀ p x, SmoothFamilyAt f p x) (p : P) (hp : Orientable a b (f p))
    (x : X) (u : (linearization a (f p) x).Orientation) :
    ∃ o, (∀ q y, FamilyDataAt a b f o i q y) ∧ o p x = u := by
  obtain ⟨s, hs, he⟩ := OperatorPair.coherent.lift_contract (continuous_joint_linearization a hc)
    (fun z => (hf z.1).fredholm z.2) (p,x) u
  let o := fun q y => s (q,y)
  have ho (q : P) : ContinuousOrientationAt a f o q := fun y => hs (q,y)
  exact ⟨o, fun q => (ho q).sound (hf q) (hc q) ((family_orientable hf hc p q).mp hp), he⟩

omit [CompleteSpace X] [CompleteSpace Y] in
theorem family_sound_eq [PreconnectedSpace P]
    {o o' : ∀ p, OrientationField a (f p)}
    (h : ∀ q y, FamilyDataAt a b f o i q y)
    (h' : ∀ q y, FamilyDataAt a b f o' i q y)
    {p : P} (he : o p x = o' p x) : o = o' := by
  have he' : (fun z : P × X => o z.1 z.2) = fun z : P × X => o' z.1 z.2 :=
    SignBundle.ContinuousSection.eq (fun z => (h _ _).plim) (fun z => (h' _ _).plim) (i := (p,x)) he
  exact funext fun q => funext fun y => congrFun he' (q,y)

end

section
variable {f : X → Y}

theorem FredholmEquation.positive_locallyConstant (hf : FredholmEquation a b f i) :
    IsLocallyConstant (PreservesOrientation a b f) := by
  have hc : ∀ (p : Unit) x, SmoothFamilyAt (fun _ => f) p x := fun _ _ =>
    ⟨hf.sm.contDiffAt, (hf.sm.continuous.comp continuous_snd).continuousAt,
      (hf.sm.continuous_fderiv (by simp) |>.comp continuous_snd).continuousAt⟩
  exact (family_positive_lc (f := fun _ : Unit => f) (fun _ => ⟨_, hf⟩) hc).comp_continuous
    (f := fun g : G => ((),g)) (continuous_const.prodMk continuous_id)

theorem FredholmEquation.positive_congr (hf : FredholmEquation a b f i)
    {g h : G} (hp : Joined g h) :
    PreservesOrientation a b f g ↔ PreservesOrientation a b f h := by
  obtain ⟨p⟩ := hp
  have hl := hf.positive_locallyConstant.comp_continuous p.continuous
  have he := hl.apply_eq_of_preconnectedSpace 0 1
  rw [Function.comp_apply, Function.comp_apply, p.source, p.target] at he
  exact Iff.of_eq he

end

end Yamabe.Degree

end

end

end OAI
