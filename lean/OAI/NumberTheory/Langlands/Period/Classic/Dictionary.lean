module
public import OAI.NumberTheory.Langlands.Period.Classic.Kernels
public import OAI.NumberTheory.Langlands.Period.Classic.Limits
public import OAI.NumberTheory.Langlands.Period.Classic.Log
public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.ArithmeticGeometry.Langlands.Sen.TateZeroClosure

/-!
# Dictionary: period rings

No abstract ring hypotheses here: the claims
are for exactly our canonical period rings.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Classic

open ArithmeticGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt FF Filter Topology

variable {p : ℕ} [Fact p.Prime]

set_option autoImplicit false
open scoped FF.Canonical Period.Canonical
attribute [local instance] Sen.tateH0
open Function

variable (p)

/-- B_dR⁺ is the completion of W(O^flat)[1/p] for ker θ; Galois equivariantly.
Our t is the standard log. See also "PeriodRingFacts", instantiated here
by `Period.Canonical.facts`; in particular fraction field B_dR. -/
structure DVR : Prop where
  dvr : CompleteDVR (BdRPlus.theta p) (BdRPlus.t p)

  injective : Injective (algebraMap (BdRPlus p) (BdR p))

  -- Tilt operations.
  add (x y : Tilt p (Cp p)) (n) :
    Tendsto (fun k => (x.val (n+k) + y.val (n+k)) ^ p^k)
      atTop (𝓝 ((x+y).val n))
  mul (x y : Tilt p (Cp p)) (n) : (x*y).val n = x.val n * y.val n
  norm (x : Tilt p (Cp p)) : ‖x.val 0‖ = ‖x‖

  -- Q p is W(O^flat)[1/p].
  localized : IsLocalization.Away (p : AinfC p) (Q p)
  inj : Injective (BdRPlus.ofAinf p)
  incl (x : AinfC p) : deRham.map p (Laurent.of x) = BdRPlus.ofAinf p x
  integral (x : AinfC p) : ‖BdRPlus.theta p (BdRPlus.ofAinf p x)‖ ≤ 1
  sharp (x : unitBall (Tilt p (Cp p))) :
    BdRPlus.theta p (BdRPlus.ofAinf p (WittVector.teichmuller p x)) = Tilt.sharp x.val
  scalar (x : ℤ_[p]) :
    BdRPlus.ofAinf p (algebraMap _ _ x) = algebraMap ℚ_[p] _ x
  galois (g : Gp p) : ∃ h : ∀ x : Cp p, ‖g • x‖ ≤ ‖x‖, ∀ a,
    g • BdRPlus.ofAinf p a =
      BdRPlus.ofAinf p (Ainf.map p (MulSemiringAction.toRingHom _ _ g) h a)

  -- ξ generates the kernel.
  kernel_int (x : AinfC p) :
    BdRPlus.theta p (BdRPlus.ofAinf p x) = 0 ↔ Ainf.xi p ∣ x
  kernel (n : ℕ) (x : Q p) :
    BdRPlus.t p ^ n ∣ deRham.map p x ↔ deRham.xiQ p ^ n ∣ x
  dense (n : ℕ) (x : BdRPlus p) :
    ∃ a, BdRPlus.t p ^ n ∣ x - deRham.map p a

  p_ne : (p:ℚ_[p]) ≠ 0
  denom (n : ℕ) : IsUnit ((n+1 : ℕ) : BdRPlus p)
  primitive (n : ℕ) : IsPrimitiveRoot ((Tilt.eps p).val.val n) (p ^ n)
  t (n : ℕ) : BdRPlus.t p ^ n ∣ BdRPlus.t p - logTrunc (deRham.unity p) n

theorem dvr : DVR p where
  dvr := BdRPlus.dvr p
  injective := BdRPlus.injective p
  add := Tilt.tendsto_pow_add
  mul := Tilt.val_mul
  norm := Tilt.norm_val_zero
  inj := BdRPlus.ofAinf_injective p
  localized := inferInstance
  incl := deRham.map_of
  integral x := by rw [BdRPlus.theta_ofAinf]; exact (Ainf.theta p _ x).property
  sharp x := by
    rw [BdRPlus.ofAinf_apply, BdRPlus.theta_ofCircle, B.ofWitt_teichmuller,theta_teich]
  scalar := BdRPlus.ofAinf_algebraMap
  galois g := ⟨fun x => by simpa using ((isometry_smul (Cp p) g).dist_eq x 0).le, BdRPlus.smul_ofAinf g _⟩
  kernel_int x := by
    rw [BdRPlus.theta_ofAinf]
    exact (Subtype.val_injective.eq_iff (b := (0 : unitBall (Cp p)))).trans
      ((Ainf.generator_xi p).theta_eq_zero x)
  kernel := deRham.kernel
  dense := deRham.dense
  p_ne := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  denom n := by
    rw [← map_natCast (algebraMap ℚ_[p] _)]
    exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast n.succ_ne_zero :
      ((n+1 : ℕ) : ℚ_[p]) ≠ 0)).map _
  primitive n := (Sen.zeta_primitive p n).map_of_injective (algebraMap (QpBar p) (Cp p)).injective
  t := deRham.period p

/-- Classical crystalline: inside B_dR take the completed PD ring, then
invert p and t. Frobenius is Witt Frobenius on approximations. -/
structure PD : Prop where
  integral_pd (S : Subring (Q p)) :
    integral p ≤ S ↔
      (∀ x : AinfC p, Laurent.of x ∈ S) ∧
      ∀ n, dp (Laurent.of (Ainf.xi p)) n ∈ S
  factorial (n : ℕ) : (n.factorial : ℚ_[p]) ≠ 0
  stable {x} : x ∈ integral p → Laurent.frob x ∈ integral p
  frob (x : AinfC p) :
    Laurent.frob (Laurent.of x) = Laurent.of (WittVector.map (AG.pfrob _ p) x)

  /- `integral p` is the subring of `x` with `Bound x`. `Cauchy` means
    integral, compatible mod p^n; `Null` detects zero in the completion.
    `WeakLimit` in B_dR⁺ uses lattice image of Ainf plus all t-adic quotients. -/
  unique {f x y} : WeakLimit (p:=p) f x → WeakLimit f y → x = y
  zero {f} (hf : Cauchy f) :
    WeakLimit (fun n => deRham.map p (f n)) 0 ↔ Null f

  limits {f} (hf : Cauchy f) :
    ∃ a b : BdRPlus p, WeakLimit (fun n => deRham.map p (f n)) a ∧
      WeakLimit (fun n => deRham.map p (Laurent.frob (f n))) b ∧
      ∃ x, C.embed p x = algebraMap _ _ a ∧ C.embed p (C.F p x) = algebraMap _ _ b

  /- t belongs to the rationalized completion. -/
  multiple : ∃ n : ℕ, ∃ f, Cauchy f ∧
    WeakLimit (fun i => deRham.map p (f i)) ((p:ℚ_[p]) ^ n • BdRPlus.t p)

  t_ne : BdR.t p ≠ 0
  minimal (S : Subalgebra ℚ_[p] (BdR p)) :
    crystalline p ≤ S ↔
      (BdR.t p)⁻¹ ∈ S ∧
      ∀ f, Cauchy f → ∀ x, WeakLimit (fun n => deRham.map p (f n)) x →
        algebraMap _ _ x ∈ S

  /- F(t) = pt follows also via BCris comparison below. -/
  act (g x) : C.embed p (C.act g x) = g • C.embed p x

theorem pd : PD p where
  integral_pd := integral_dp (Ainf.generator_xi p)
  factorial n := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  stable := frob_integral
  multiple := t_completed p
  t_ne := BdR.t_ne_zero p
  frob := Laurent.frob_of
  unique := WeakLimit.unique
  zero := zero_iff
  limits := exists_pair
  minimal := generation
  act := C.embed_act

/-- Semistable ring: polynomial, N = -d/dX. -/
structure Semi : Prop where
  extend (x) : S.embed p (S.incl p x) = C.embed p x
  flat : Tilt.sharp (Tilt.pFlat p).val = p
  ratio : BdRPlus.theta p (deRham.ratio p) = 1
  X : ∃ z, S.embed p Polynomial.X = algebraMap (BdRPlus p) (BdR p) z ∧
      ∀ n : ℕ, BdRPlus.t p ^ n ∣ z - logTrunc (deRham.ratio p) n
  injective : Injective (S.embed p)
  act (g x) : S.embed p (S.act g x) = g • S.embed p x
  F (x) : S.F p (S.incl p x) = S.incl p (C.F p x)
  FX : S.F p Polynomial.X = (p : S p) * Polynomial.X

theorem semi : Semi p where
  extend := S.embed_incl
  flat := Tilt.sharp_pFlat p
  ratio := deRham.theta_ratio p
  X := deRham.semistable_period p
  injective := S.embed_injective p
  act := S.embed_act
  F := S.F_incl
  FX := S.F_X

/-- Includes our rings via the embeddings to B_dR. Frobenius and
monodromy restrict. -/
structure Restriction : Prop where
  cris (x) : C.embed p (C.compare p x) = algebraMap _ _ x
  st (x) : S.embed p (S.compare p x) = algebraMap _ _ x
  cris_injective : Injective (algebraMap (BCris p) (BdR p))
  z : S.compare p (BSt.z p) = Polynomial.X
  F (x) : C.F p (C.compare p x) = C.compare p (BCris.phi p x)
  FS (x) : S.F p (S.compare p x) = S.compare p (BSt.phi p x)
  N (x) : S.N p (S.compare p x) = S.compare p (BSt.N p x)

theorem restriction : Restriction p where
  cris _ := rfl
  st := S.embed_compare
  cris_injective := BCris.injective p
  z := S.compare_z
  F := C.F_compare
  FS := S.F_compare
  N := S.N_compare

variable {p} {E G : Type} [Field E] [Algebra ℚ_[p] E] [Group G]
  (X : FRep E G) (i : G →* Gp p)

/-- The inclusions induce bijections on period spaces (invariants of the
diagonal action in the period tensor). No admissibility hypothesis needed.
Here i is any homomorphism with open range, e.g. local absolute Galois groups
at p or their open subgroups. -/
theorem period_spaces (hi : IsOpen (Set.range i)) :
    Bijective (C.toClassic X i) ∧ Bijective (S.toClassic X i) :=
  ⟨C.comparison X i hi,S.comparison X i hi⟩

variable [TopologicalSpace E] [IsTopologicalRing E] [TopologicalSpace G]

/-- BK local kernel iff, using the classical rings. -/
theorem kernels (hi : IsOpen (Set.range i)) (c : X.Z1) :
    (X.mkH1 c ∈ X.pCondition i .f ↔
      ∃ x, ∀ g, PT.tmul ℚ_[p] E (c g) 1 = X.diag (C.rep i) g x - x) ∧
    (X.mkH1 c ∈ X.pCondition i .e ↔
      ∃ x, ∀ g, PT.tmul ℚ_[p] E (c g) 1 = X.diag (C.repFixed i) g x - x) ∧
    (X.mkH1 c ∈ X.pCondition i .g ↔
      ∃ x, ∀ g, PT.tmul ℚ_[p] E (c g) 1 = X.diag (BdR.rep i) g x - x) :=
  ⟨C.condition_f X i hi c,C.condition_e X i c,X.mkH1_mem_pCondition_g i c⟩
