module

public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.Transport
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import OAI.NumberTheory.Transcendence.Schanuel.Places.Height
import OAI.NumberTheory.Transcendence.Deep.Lisse.EtGalois
import OAI.NumberTheory.Transcendence.Curves.RCost.SplitDiagonal
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Kummer covers with cyclotomic markings

We construct covers of the multiplicative line over `ℚ` containing a prescribed
root of its coordinate and the needed roots of unity. The marking of the sheets
gives formulas for monodromy and comparison across embeddings. The associated
arithmetic operators satisfy height bounds.

The cover construction follows the root covers in `Curves.GM.Cover`; the local
geometry uses the transversality estimates from `Schanuel.Cylinder`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Kummer
open Curves OAI.NumberTheory.Transcendence.Schanuel Meromorphic

def line : Line ℚ := ⟨Polynomial.X, Polynomial.X_ne_zero⟩

structure RootCover (N : ℕ) where
  A : Cover line
  root : A
  root_pow : root ^ N = A.t
  pos : 0 < A.deg
  cheap : A.SplittingBudget A.deg
  bound : A.deg ≤ N^2

/-! ## Building the cover -/

local notation "R" => line.R
open Module
open scoped TensorProduct

private theorem basic (N : ℕ) [NeZero N] :
    ∃ (A : Cover line) (x : A), x ^ N = A.t ∧ A.deg = N ∧
      ∀ (B : Cover line) (y : B), y ^ N = B.t → ∃ f : A →ₐ[R] B, f x = y := by
  have unit : IsUnit (N : R) := by
    rw [← map_natCast (algebraMap ℚ R)]
    exact (NeZero.ne (N : ℚ)).isUnit.map _
  let P : EtRoot R := ⟨N, NeZero.ne _, line.t, line.d_unit, unit⟩
  refine ⟨.ofRing line P.Alg, P.root, P.root_pow, ?_, fun B y h =>
    ⟨Sol.equivAlgHom (P.lift _ _ h), P.lift_root _ _ h⟩⟩
  change finrank R P.Alg = P.n
  rw [(AdjoinRoot.powerBasis' P.monic).finrank, AdjoinRoot.powerBasis'_dim,
    EtRoot.poly, Polynomial.natDegree_X_pow_sub_C]

section
variable (K : Type) [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K]

open Algebra.TensorProduct in
private theorem adjoin (A : Cover line) (hA : 0 < A.deg) :
    ∃ (T : Cover line) (f : A →ₐ[R] T) (g : K →ₐ[ℚ] T),
      T.deg = A.deg * finrank ℚ K ∧
      ∀ (a : A →ₐ[R] T) (b : K →ₐ[ℚ] T),
        ∃ σ : T →ₐ[R] T, (∀ x, σ (f x) = a x) ∧ ∀ y, σ (g y) = b y := by
  let B := A ⊗[ℚ] K
  have : Nontrivial A := finrank_pos_iff.mp hA
  have : Algebra.Etale ℚ K := ⟨.of_isSeparable ..,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have : Module.Finite R B := Module.Finite.trans A B
  have : Algebra.Etale R B := Algebra.Etale.comp R A B
  refine ⟨{carrier := B}, (includeLeft : A →ₐ[R] B), (includeRight : K →ₐ[ℚ] B),
    ?_, ?_⟩
  · change finrank R B = finrank R A * _
    rw [← finrank_mul_finrank R A B]
    congr 1
    exact finrank_baseChange ..
  · change ∀ (a : A →ₐ[R] B) (b : K →ₐ[ℚ] B), _
    intro a b
    let h : ∀ x y, Commute (a x) (b y) := fun _ _ => Commute.all ..
    exact ⟨lift a b h, DFunLike.congr_fun (lift_comp_includeLeft a b h),
      DFunLike.congr_fun (lift_comp_includeRight a b h)⟩

private theorem mk [IsGalois ℚ K] (N : ℕ) [NeZero N] (small : finrank ℚ K ≤ N)
    (ζ : K) (hz : IsPrimitiveRoot ζ N) : Nonempty (RootCover N) := by
  classical
  obtain ⟨A,x,hx,d,lift⟩ := basic N
  have hA : 0 < A.deg := d.symm ▸ NeZero.pos N
  obtain ⟨T,f,g,e,ext⟩ := adjoin K A hA
  have pos : 0 < T.deg := e.symm ▸ mul_pos hA finrank_pos
  have rt : (f x) ^ N = T.t := by rw [← map_pow, hx]; exact f.commutes _
  refine ⟨⟨T, f x, rt, pos, ?_, e.trans_le (by rw [d, sq]; gcongr)⟩⟩
  suffices h : T.SplitBy T from h.budget ⟨h,pos.ne'⟩

  have step (i : Fin N) (τ : Gal(K/ℚ)) : ∃ σ : T →ₐ[R] T,
      σ (f x) = g (ζ ^ i.val) * f x ∧ ∀ y, σ (g y) = g (τ y) := by
    obtain ⟨a,ha⟩ := lift T (g (ζ ^ i.val) * f x) (by
      rw [mul_pow, rt, ← map_pow, pow_right_comm, hz.pow_eq_one, one_pow, map_one, one_mul])
    obtain ⟨σ,h,k⟩ := ext a (g.comp τ.toAlgHom)
    exact ⟨σ, (h x).trans ha, k⟩
  choose σ hs ht using step
  let : Fintype Gal(K/ℚ) := Fintype.ofFinite _
  refine Cover.SplitBy.of_fiber (ι := algebraMap ℚ ℂ) (z := 1) (Function.uncurry σ)
    ?_ (by simp [line]) ?_
  · rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, e, d]
  · rintro p ⟨i,τ⟩ ⟨j,ρ⟩ h
    have inj := (p.val.toRingHom.comp g.toRingHom).injective
    have nonzero : p.val (f x) ≠ 0 := by
      intro k
      have a : (p.val (f x)) ^ N = 1 := by rw [← map_pow, rt]; exact p.property
      rw [k, zero_pow (NeZero.ne _)] at a
      exact zero_ne_one a
    have eq (z : T) : p.val (σ i τ z) = p.val (σ j ρ z) :=
      DFunLike.congr_fun (congrArg Subtype.val h) z
    refine Prod.ext (Fin.ext (hz.pow_inj i.isLt j.isLt (inj ?_))) (AlgEquiv.ext fun y => inj ?_)
    · apply mul_right_cancel₀ nonzero
      simpa only [hs, map_mul] using! eq (f x)
    · simpa only [ht] using! eq (g y)

end

theorem exists_root_cover (N : ℕ) [NeZero N] : Nonempty (RootCover N) := by
  have : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) := by
    exact CyclotomicField.isCyclotomicExtension N ℚ
  have := IsCyclotomicExtension.isGalois {N} ℚ (CyclotomicField N ℚ)
  refine mk (CyclotomicField N ℚ) N ?_ _ (IsCyclotomicExtension.zeta_spec N ℚ _)
  rw [IsCyclotomicExtension.finrank _ (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))]
  exact Nat.totient_le N

/-! ## Geometry -/

open Complex Metric

lemma pole_iff (z : ℂ) : z ∈ poles line ↔ z = 0 := by
  rw [poles, Line.mem_poles]
  simp [line]

lemma mem_base (z : ℂ) : z ∈ Base line ↔ z ≠ 0 := by
  rw [Base, U, Set.mem_compl_iff, Finset.mem_coe, pole_iff]

lemma core {x : ℂ} {H : ℝ} (hx : ‖x‖ ≤ H) : Core line H (exp x) := by
  refine ⟨?_, fun z hz => ?_⟩
  · rw [norm_exp, Real.exp_le_exp]
    exact (re_le_norm x).trans hx
  · rw [(pole_iff z).1 hz, dist_zero_right, norm_exp, Real.exp_le_exp]
    exact (abs_le.mp ((abs_re_le_norm x).trans hx)).1

private lemma around {x y : ℂ} (h : dist y x < 1 / 2) :
    segment ℝ (exp x) (exp y) ⊆ Base line := by
  have sub : ball (exp x) ‖exp x‖ ⊆ Base line := by
    intro z hz
    rw [mem_base]
    rintro rfl
    exact (mem_ball.mp hz).ne (dist_zero_left _)
  have pos := norm_pos_iff.mpr (exp_ne_zero x)
  refine Set.Subset.trans ((convex_ball _ _).segment_subset
    (mem_ball_self pos) ?_) sub
  have eq : exp y - exp x = (exp (y - x) - 1) * exp x := by
    rw [sub_mul, ← exp_add, sub_add_cancel, one_mul]
  rw [mem_ball, dist_eq_norm_sub, eq, norm_mul]
  rw [dist_eq_norm_sub] at h
  apply mul_lt_of_lt_one_left pos
  exact (norm_exp_sub_one_le (h.le.trans (by norm_num))).trans_lt (by linarith)

/-! ## Markings

At log x, sheet root r, read the tag h, the Kummer winding mod N:

    exp(τ h / N) = exp(M x / N) / r^M.

Use parameter a (the knot intended to hit x = τ a / M).
The geometric marking blocks by χ⁻¹(h−a). At that knot it
matches the arithmetic marking. See `sync`.
-/

open Equiv

/-- Which permutations to use; e.g. a permutation representation
of Dᵃ T(h). -/
structure Code (N : ℕ) (Z : Type) where
  mark : ℕ → ZMod N → Perm Z
  add (a h j) : mark a (h + j) = mark a h * mark 0 j

local notation "τ" => tatePeriod
local notation "𝕖" => ZMod.stdAddChar

/-- Pick an exponent, for roots of unity. -/
def count (ζ w : ℂ) : ℕ :=
  Classical.epsilon fun i => ζ ^ i = w

variable {N : ℕ}

private lemma count_spec [NeZero N] {ζ w : ℂ} (h : IsPrimitiveRoot ζ N) (hw : w ^ N = 1) :
    ζ ^ count ζ w = w := by
  obtain ⟨i,-,e⟩ := h.eq_pow_of_pow_eq_one hw
  exact Classical.epsilon_spec (p := fun j : ℕ => ζ ^ j = w) ⟨i, e⟩

private lemma char_nat [NeZero N] (a : ℕ) :
    𝕖 (a : ZMod N) = exp (τ / N) ^ a := by
  have h := ZMod.stdAddChar_coe (N := N) a
  push_cast at h
  rw [h, ← exp_nat_mul, ← mul_div_assoc, mul_comm]
  rfl

/-- Choice of arithmetic M-th root of unity. -/
structure Mooring (M : ℕ) where
  w : ℂ
  ne : w ≠ 0
  root : w ^ M = 1

def knot (M a : ℕ) : ℂ := a * (τ / M)

lemma knot_zero (M) : knot M 0 = 0 := by simp [knot]

variable {M : ℕ}

/-- Embedding hitting the standard M-th root of unity. -/
def Mooring.Hit (m : Mooring M) (σ : Places.Arch) : Prop :=
  σ m.w = exp (τ / M)

def down (x : ℂ) : Base line := ⟨exp x, (mem_base _).mpr (exp_ne_zero _)⟩

namespace RootCover

variable (T : RootCover N) {Z : Type}
local notation "ι" => algebraMap ℚ ℂ

def tag (M : ℕ) (x : ℂ) (p : T.A.Pt ι) : ZMod N :=
  count (exp (τ / N)) (exp (M*x/N) / p T.root ^ M)

def geo (c : Code N Z) (M : ℕ) (χ : (ZMod N)ˣ) (a : ℕ) (x : ℂ) : Point T.A Z :=
  ⟨down x, fun p => c.mark a ((χ⁻¹).val * (T.tag M x p.val - a))⟩

def ground (c : Code N Z) (m : Mooring M) (ζ : ℂ) (a : ℕ) : Point T.A Z :=
  ⟨⟨m.w ^ a, (mem_base _).mpr (pow_ne_zero _ m.ne)⟩,
    fun p => c.mark a (count ζ (p.val T.root ^ M)⁻¹)⟩

variable (c : Code N Z)

lemma geo_z (M χ a x) : (T.geo c M χ a x).z = exp x := rfl

lemma ground_z (m : Mooring M) (ζ a) : (T.ground c m ζ a).z = m.w ^ a := rfl

private lemma power (p : T.A.Pt ι) : (p T.root)^N = T.A.z p := by
  rw [← map_pow, T.root_pow]
  rfl

variable [NeZero N]

private lemma ne (p : T.A.Pt ι) : p T.root ≠ 0 := by
  intro h
  exact T.A.z_notMem_poles p ((pole_iff _).mpr (by rw [← T.power, h, zero_pow (NeZero.ne _)]))

private lemma tag_rule (M : ℕ) (x : ℂ) (p : T.A.Pt ι) (hp : T.A.z p = exp x) :
    𝕖 (T.tag M x p) = exp (M*x/N) / p T.root ^ M := by
  rw [tag, char_nat]
  refine count_spec (isPrimitiveRoot_exp N (NeZero.ne _)) ?_
  rw [div_pow, ← exp_nat_mul, pow_right_comm, T.power, hp, ← exp_nat_mul,
    mul_div_cancel₀ _ (NeZero.ne _), div_self (exp_ne_zero _)]

private lemma tag_move (M : ℕ) (x y : ℂ) (h : dist y x < 1/2)
    (p : T.A.Fiber ι (down x)) :
    T.tag M x p.val =
      T.tag M y (T.A.monodromy (direct (down x) (down y)) p).val := by
  let q (z : ℂ) := T.A.monodromy (direct (down x) (down z)) p
  let winding (z : ℂ) := 𝕖 (T.tag M z (q z).val)
  apply ZMod.injective_stdAddChar
  rw [show p.val = (q x).val by simp [q]]
  change winding x = winding y
  refine (convex_ball x (1/2)).isPreconnected.constant_of_mapsTo (f := winding)
    (Set.finite_range (ZMod.stdAddChar (N := N))).isDiscrete ?_ (fun z _ => ⟨_, rfl⟩)
    (mem_ball_self (by norm_num)) h
  have cd : Continuous down := continuous_exp.subtype_mk _
  refine ContinuousOn.congr (f := fun z => exp (M*z/N) / (q z).val T.root ^ M)
    ?_ (fun z _ => tag_rule _ _ _ _ (q z).property)
  refine (continuous_exp.comp (by fun_prop)).continuousOn.div
    (((Sol.continuous_apply _).comp_continuousOn ?_).pow _)
    (fun z _ => pow_ne_zero _ (T.ne _))
  intro z hz
  exact ((T.A.continuousAt_monodromy p (y := down z) (around hz)).comp
    cd.continuousAt).continuousWithinAt

theorem geo_move (M χ a x y) (h : dist y x < 1/2) :
    (T.geo c M χ a x).move (exp y) = T.geo c M χ a y := by
  refine (Point.move_coe _ (down y)).trans ?_
  refine Point.ext rfl (fun p q e => ?_)
  let p' := (T.A.monodromy (direct (down x) (down y))).symm p
  have step := T.tag_move M x y h p'
  have eq : T.A.monodromy (direct (down x) (down y)) p' = q :=
    (Equiv.apply_symm_apply _ _).trans (Subtype.ext e)
  rw [eq] at step
  exact congrArg (fun t => c.mark a ((χ⁻¹).val * (t - a))) step

private lemma tag_shift (M : ℕ) (x : ℂ) (k : ℤ) (p : T.A.Pt ι) (hp : T.A.z p = exp x) :
    T.tag M (x + k * τ) p = M * k + T.tag M x p := by
  apply ZMod.injective_stdAddChar
  have add : T.A.z p = exp (x + k * τ) := by
    rw [hp, exp_add, exp_int_mul, exp_tatePeriod, one_zpow, mul_one]
  have kz : (M : ZMod N) * k = ((M * k : ℤ) : ZMod N) := by push_cast; rfl
  rw [tag_rule _ _ _ _ add, kz, AddChar.map_add_eq_mul, tag_rule _ _ _ _ hp,
    ZMod.stdAddChar_coe, ← mul_div_assoc, ← exp_add]
  push_cast
  congr 2
  unfold tatePeriod
  ring

theorem geo_shift (M χ a x) (k : ℤ) :
    T.geo c M χ a (x + k*τ) = (T.geo c M χ 0 x).shift
      (c.mark a ((χ⁻¹).val * (M*k - a))) := by
  refine Point.ext (by simp [geo_z, exp_add, exp_int_mul]) (fun p q e => ?_)
  dsimp only [geo, Point.shift]
  rw [e, tag_shift _ _ _ _ _ q.property, ← c.add]
  push_cast
  congr 1
  ring

/-- Comparing arithmetic and analytic markings. -/
theorem sync [NeZero M] (m : Mooring M) (σ : Places.Arch) (hm : m.Hit σ)
    (χ : (ZMod N)ˣ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ N)
    (hχ : σ ζ = exp (τ / N) ^ χ.val.val) (a : ℕ) :
    Vertex.Mirror σ 1 1 ⟨T.ground c m ζ a, 0⟩
      ⟨T.geo c M χ a (knot M a), 0⟩ := by
  have center : σ (m.w ^ a) = exp (knot M a) := by
    rw [map_pow, knot, exp_nat_mul, hm]
  refine ⟨center, map_zero σ, fun p q h => ?_⟩
  dsimp only [ground, geo]
  rw [one_mul, mul_one]
  congr 1
  let i := count ζ (p.val T.root ^ M)⁻¹
  have hp : ζ ^ i = (p.val T.root ^ M)⁻¹ :=
    count_spec hz (by
      rw [inv_pow, pow_right_comm, T.power, show T.A.z p.val = m.w ^ a from p.property,
        pow_right_comm, m.root, one_pow, inv_one])
  change (i : ZMod N) = _
  suffices T.tag M (knot M a) q.val = a + i * χ.val by
    rw [this, add_sub_cancel_left, mul_left_comm, Units.inv_mul, mul_one]

  apply ZMod.injective_stdAddChar
  have std : 𝕖 χ.val = σ ζ := by rw [hχ, ← char_nat (N := N), ZMod.natCast_zmod_val]
  rw [tag_rule _ _ _ _ q.property, AddChar.map_add_eq_mul, char_nat, ← exp_nat_mul,
    ← nsmul_eq_mul i, AddChar.map_nsmul_eq_pow, std, ← map_pow σ, hp, map_inv₀, map_pow, h]
  have : (M : ℂ) * knot M a / N = a * (τ / N) := by
    rw [knot, mul_left_comm, mul_div_cancel₀ _ (NeZero.ne _), mul_div_assoc]
  rw [this, div_eq_mul_inv]

end RootCover

/-! ## Travel -/

open Places Filter
open scoped Topology

lemma moor (M : ℕ) [NeZero M] (u : Ultrafilter Arch) :
    ∃ m : Mooring M, ∀ᶠ σ in u, m.Hit σ := by
  let s := Polynomial.nthRootsFinset M (1 : ℂ)
  have h : ∀ᶠ σ : Arch in u, ∃ w ∈ (s : Set ℂ), σ w = exp (τ / M) := by
    refine .of_forall fun σ => ⟨σ.symm _, (Polynomial.mem_nthRootsFinset
      (NeZero.pos M) 1).mpr ?_, σ.apply_symm_apply _⟩
    rw [← map_pow, ← exp_nat_mul, mul_div_cancel₀ _ (NeZero.ne _), exp_tatePeriod, map_one]
  obtain ⟨w,hw,e⟩ := (Ultrafilter.eventually_exists_mem_iff s.finite_toSet).mp h
  refine ⟨⟨w, ?_, (Polynomial.mem_nthRootsFinset (NeZero.pos M) 1).mp hw⟩, e⟩
  obtain ⟨σ,h⟩ := e.exists
  intro k
  rw [k, map_zero] at h
  exact exp_ne_zero _ h.symm

/-- Sufficiently large fixed M. -/
structure Fine (M : ℕ) : Prop where
  norm : ‖knot M 1‖ < 1 / 2
  short : dist (exp (knot M 1)) 1 ≤ Real.exp (-1000)

lemma fine : ∃ M, NeZero M ∧ Fine M := by
  have h : Tendsto (fun M => knot M 1) atTop (𝓝 0) := by
    simpa [knot] using tendsto_const_div_atTop_nhds_zero_nat τ
  refine Eventually.exists (f := atTop) ?_
  have e := h.cexp
  rw [exp_zero] at e
  filter_upwards [eventually_gt_atTop 0,
    h.norm.eventually (gt_mem_nhds (b := ‖(0 : ℂ)‖) (a := 1/2) (by norm_num)),
    Metric.tendsto_nhds.mp e _ (Real.exp_pos (-1000))]
    with M p q r using ⟨⟨p.ne'⟩, q, r.le⟩

namespace RootCover
variable (T : RootCover N) {Z : Type} (c : Code N Z)

/-- Endpoints of the analytically marked travel. -/
abbrev port (M : ℕ) (χ : (ZMod N)ˣ) (a : ℕ) := T.geo c M χ a (knot M a)

variable [DecidableEq Z]

/-- Exact analytic travel. -/
abbrev travel (M : ℕ) (χ : (ZMod N)ˣ) (D : ℕ) :=
  exactTransport (T.port c M χ 0) (T.port c M χ 1) D

/-- Arithmetic implementation. -/
def rail (m : Mooring M) (ζ : ℂ) (D : ℕ) :=
  trip ⟨T.ground c m ζ 0, 0⟩ ⟨T.ground c m ζ 1, 0⟩ D 0

private lemma eval_zero (P Q : Vertex T.A Z) (D) (z : ℂ) :
    (trip P Q D 0).map (Polynomial.eval z) = exactTransport P.toPoint Q.toPoint D := by
  ext i j
  simp [trip, PowerSeries.trunc_apply, Vertex.atZ]

lemma run [Fintype Z] [NeZero M] [NeZero N] (kit : HeightEstimates.{0}) (σ : Arch)
    {m : Mooring M} (hit : m.Hit σ)
    (χ : (ZMod N)ˣ) (ζ : ℂ) (hz : IsPrimitiveRoot ζ N)
    (hχ : σ ζ = exp (τ / N) ^ χ.val.val) (D : ℕ) (z : ℂ) :
    MatrixHeight.run σ z (T.rail c m ζ D) = T.travel c M χ D := by
  let P a : Vertex T.A Z := ⟨T.port c M χ a, 0⟩
  have h := T.sync c m σ hit χ ζ hz hχ
  change _ = exactTransport (P 0).toPoint (P 1).toPoint _
  have map : (T.rail c m ζ D).map (Polynomial.map σ.toAlgHom.toRingHom) =
      trip (P 0) (P 1) D 0 := kit.mirror T.pos (h 0) (h 1) D 0
  rw [← T.eval_zero _ _ _ z, ← map]
  ext
  exact Polynomial.eval₂_eq_eval_map _

end RootCover

lemma ticket (kit : HeightEstimates.{0}) [NeZero M] (m : Mooring M) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {N} (T : RootCover N), ∃ B : ℝ, 0 ≤ B ∧
      ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (c : Code N Z) ζ (μ : Law) (D : ℕ),
      MatrixHeight.MeanPolyBound μ 0 ((B + C*D) * (1 + Real.log T.A.deg)) (T.rail c m ζ D) := by
  obtain ⟨C,hC,h⟩ := kit.height line
  refine ⟨C,hC,fun {N} T => ?_⟩
  obtain ⟨B,hB,h⟩ := h T.A T.pos
  refine ⟨B,hB,fun {Z} _ _ c ζ μ D => ?_⟩
  have hm : μ.h m.w = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (NeZero.ne (M : ℝ))
    rw [← μ.h_pow, m.root, μ.h_one]
  let P a : Vertex T.A Z := ⟨T.ground c m ζ a, 0⟩
  have hz a : μ.h (P a).z ≤ 0 := by simp [P, RootCover.ground_z, hm]
  simpa only [Nat.cast_zero, add_zero] using!
    h _ T.cheap μ 0 Z (P 0) (P 1) (hz _) μ.h_zero.le (hz _) μ.h_zero.le D 0

end OAI.NumberTheory.Transcendence.PadicSchanuel.KummerComparison.Kummer
