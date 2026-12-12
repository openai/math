module

public import OAI.NumberTheory.Transcendence.Deep.N.Eval
import OAI.NumberTheory.Transcendence.Deep.N.Depth
import OAI.NumberTheory.Transcendence.Arith.Local.Ax

/-!
# Carrying cheap lifts up a finite extension

The cost is polynomial in trace gap and in cost downstairs, for
fixed length.

We use a particular Newton formula. Here our lifts downstairs
need not be compatible in any way; and we do *not* achieve compatibility
upstairs (e.g., multiplicativity). Instead we arrange that the derivative
with respect to the variables representing values upstairs vanishes.
This is enough to damp dependence on (potentially expensive) initial lifts.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.N
open IntermediateField Polynomial Module
open Ultrametric

namespace Newton

section Algebra

variable {F E ι : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [Algebra.IsSeparable F E] [Fintype ι] [DecidableEq ι] (b : Basis ι F E)
variable {A R S : Type} [CommRing A] [CommRing R] [CommRing S]

def c (x : E) (i j : ι) : F := b.repr (b.traceDual i * x) j

lemma c_swap (x i j) : c b x i j = c b x j i := by
  rw [c,c,repr_eq_trace,repr_eq_trace,mul_left_comm]

variable (a : F → R)

def D (z : E → R) (x : E) (i : ι) := ∑ j, a (c b x i j) * z (b j)
def Q (z y : E → R) (x) := ∑ i, z (b i) * D b a y x i
def step (z : E → R) (x) := Q b a z z x + z x * (1 - Q b a z z 1)

lemma Q_swap z y x : Q b a z y x = Q b a y z x := by
  simp only [Q,D,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [c_swap]
  ring

lemma step_map (f : R →+* S) z :
    f ∘ step b a z = step b (f ∘ a) (f ∘ z) := by
  funext x; simp [step,Q,D,Function.comp]

variable {a} {θ : R →+* S} {ζ : E →+* S} {z y : E → R}
variable (ha : ∀ u, θ (a u) = ζ (algebraMap F E u))
variable (hz : ∀ x, θ (z x) = ζ x) (hy : ∀ x, θ (y x) = ζ x)

include ha hz

lemma θD (x i) : θ (D b a z x i) = ζ (b.traceDual i * x) := by
  simp only [D,map_sum,map_mul,hz,ha,c]
  rw [← map_mul]
  conv => rhs; rw [← b.sum_repr (b.traceDual i * x)]
  simp [Algebra.smul_def]

lemma θQ x : θ (Q b a z z x) = ζ x := by
  simp only [Q,map_sum,map_mul,hz,θD b ha hz]
  simp only [← map_mul, ← map_sum, ← mul_assoc, ← Finset.sum_mul]
  rw [sum_mul_traceDual,one_mul]

lemma θstep x : θ (step b a z x) = ζ x := by simp [step,θQ b ha hz]

include hy

variable {I : Ideal R} (hI : ∀ x, z x - y x ∈ I)

include hI in
lemma diff (x) : step b a z x - step b a y x ∈ I * RingHom.ker θ := by
  have h (t : E → R) (ht : ∀ x, θ (t x) = ζ x) :
      (Q b a z t x - Q b a y t x) - y x * (Q b a z t 1 - Q b a y t 1) ∈ I * RingHom.ker θ := by
    simp only [Q, ← Finset.sum_sub_distrib, Finset.mul_sum]
    apply sum_mem
    intro i _
    rw [← sub_mul, ← sub_mul, mul_left_comm (y x), ← mul_sub]
    refine Ideal.mul_mem_mul (hI _) ?_
    rw [RingHom.mem_ker,map_sub,map_mul,θD b ha ht,θD b ha ht,hy,mul_one,
      map_mul,mul_comm,sub_self]
  have h₁ := h z hz
  rw [Q_swap b a y z, Q_swap b a y z] at h₁
  have h₂ : 1 - Q b a z z 1 ∈ RingHom.ker θ := by
    simp [RingHom.mem_ker, θQ b ha hz]
  convert add_mem (add_mem h₁ (h y hy)) (Ideal.mul_mem_mul (hI x) h₂) using 1
  unfold step
  ring

omit hy in
lemma θiterate (n : ℕ) : ∀ x, θ (((step b a)^[n] z) x) = ζ x := by
  induction n with
  | zero => exact hz
  | succ n h => rw [Function.iterate_succ_apply']; exact θstep b ha h

lemma coincide (l : ℕ) (hl : RingHom.ker θ ^ l = ⊥) :
    (step b a)^[l] z = (step b a)^[l] y := by
  have h (n : ℕ) (x : E) :
      (step b a)^[n] z x - (step b a)^[n] y x ∈ RingHom.ker θ ^ n := by
    induction n generalizing x with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,Function.iterate_succ_apply',Function.iterate_succ_apply']
      exact diff b ha (θiterate b ha hz n) (θiterate b ha hy n) ih _
  funext x
  simpa [hl,sub_eq_zero] using h l x

omit ha hz hy in
lemma iterate_map (f : R →+* S) (a : F → R) z n :
    f ∘ ((step b a)^[n] z) = (step b (f ∘ a))^[n] (f ∘ z) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',step_map,ih]

end Algebra

end Newton

variable {p l : ℕ} [Fact p.Prime]

local notation "K" => PX.K p
local notation "Ω" => PX.C p
local notation "IF" => IntermediateField K Ω
local notation "G" => PX.localGal p


namespace Newton

variable {F E : Type} [NontriviallyNormedField F] [NontriviallyNormedField E]
    [NormedAlgebra F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
variable {W : Window p l} {w : Pair p} {j : ℕ} {B : ℝ}

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Basis ι F E}

lemma c_bound (hb : IsFrame F b 1) (x i k) :
    ‖b i‖ * (‖c b x i k‖ * ‖b k‖) ≤ traceGap F E * ‖x‖ := by
  rw [← hb.mul_traceDual_eq i,mul_assoc,← norm_mul]
  gcongr
  simpa [c] using hb.repr_bound (b.traceDual i * x) k

variable {a : Pair p → F → W.R} {z : Pair p → E → W.R}

lemma step_cost (hb : IsFrame F b 1) (hB : 1 ≤ B) (hg : traceGap F E ≤ B)
    (ha : ∀ u, Cost w j (fun v => a v u) (B * ‖u‖))
    (hz : ∀ x, Cost w j (fun v => z v x) (B * ‖x‖)) (x : E) :
    Cost w j (fun v => step b (a v) (z v) x) (B^5 * ‖x‖) := by
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have q (y) : Cost w j (fun v => Q b (a v) (z v) (z v) y) (B^4 * ‖y‖) := by
    simp only [Q,D,Finset.mul_sum]
    refine Cost.sum (by positivity) fun i _ => Cost.sum (by positivity) fun k _ => ?_
    refine ((hz _).mul ((ha _).mul (hz _))).mono ?_
    calc
      _ = B^3 * (‖b i‖ * (‖c b y i k‖ * ‖b k‖)) := by ring
      _ ≤ B^3 * (B * ‖y‖) := mul_le_mul_of_nonneg_left ((c_bound hb y i k).trans
        (mul_le_mul_of_nonneg_right hg (norm_nonneg _))) (by positivity)
      _ = _ := by ring
  refine ((q x).mono (by gcongr; decide)).add ?_
  have q₁ := q 1
  rw [norm_one,mul_one] at q₁
  rw [show B^5 * ‖x‖ = (B * ‖x‖) * B^4 by ring]
  exact (hz x).mul ((Cost.const (norm_one.le.trans (one_le_pow₀ hB))).sub q₁)

lemma iterate_cost (hb : IsFrame F b 1) (hB : 1 ≤ B) (hg : traceGap F E ≤ B)
    (ha : ∀ u, Cost w j (fun v => a v u) (B * ‖u‖))
    (hz : ∀ x, Cost w j (fun v => z v x) (B * ‖x‖)) (n : ℕ) (x : E) :
    Cost w j (fun v => (step b (a v))^[n] (z v) x) (B ^ 5 ^ n * ‖x‖) := by
  induction n generalizing x with
  | zero => simpa using hz x
  | succ n ih =>
    have he : B ≤ B ^ 5 ^ n := le_self_pow₀ hB (by positivity)
    simp_rw [Function.iterate_succ_apply',pow_succ 5 n,pow_mul]
    exact step_cost hb (hB.trans he) (hg.trans he)
      (fun u => (ha u).mono (by gcongr)) ih _

end

variable [NormedAlgebra E (PX.C p)] [CompleteSpace F] [IsUltrametricDist E]

lemma raise {A : Type} [CommRing A] (π : A →+* E) (f : Pair p → A →+* W.R)
    (hf : ∀ v y, W.θ (f v y) = algebraMap E Ω (π y)) (hπ : Function.Surjective π)
    (hd : DiscreteValues F) (hB : p ≤ B) (hg : traceGap F E ≤ B)
    (lift : ∀ u : F, ∃ y, π y = algebraMap F E u ∧ Cost w j (fun v => f v y) (B * ‖u‖))
    (x : E) :
    ∃ y, π y = x ∧ Cost w j (fun v => f v y) (B ^ 5 ^ l * ‖x‖) := by
  choose a ha ca using lift
  choose z hz using hπ
  choose t ht ct using fun x : E => W.small (algebraMap _ Ω x)
  obtain ⟨b,hb⟩ := exists_basis F E le_rfl (fun _ => hd)
  refine ⟨(step b a)^[l] z x,
    θiterate b (ζ := .id E) ha hz l x, ?_⟩
  have e (v) : f v ((step b a)^[l] z x) = (step b (f v ∘ a))^[l] t x := by
    change (f v ∘ ((step b a)^[l] z)) x = _
    rw [iterate_map]
    exact congrFun (coincide b
      (fun u => by rw [Function.comp_apply,hf,ha])
      (fun u => by rw [Function.comp_apply,hf,hz])
      ht l W.nil) x
  simp_rw [e]
  refine iterate_cost (z := fun _ => t) hb ((one_lt_p p).le.trans hB) hg ca
    (fun u => Cost.const ((ct u).trans ?_)) l x
  rw [norm_algebraMap' _]
  gcongr

end Newton

namespace Window
open scoped Ultrametric.SubfieldInstances

public lemma Cheap.raise {W : Window p l} {w : Pair p} {j : ℕ} {F E : IF}
    [FiniteDimensional K F] [FiniteDimensional K E]
    {B : ℝ} (hc : W.Cheap w j F B) (h : F ≤ E) (hp : p ≤ B) (hg : gap h ≤ B) :
    W.Cheap w j E (B ^ 5 ^ l) := by
  refine Newton.raise (E := extendScalars h) constantCoeff W.read W.θ_read
    (fun x => ⟨C x,coeff_C_zero⟩) (discrete p).finite hp hg ?_
  intro u
  obtain ⟨y,hy,hc⟩ := hc u
  refine ⟨y.map (algebraMap _ _), ?_, hc.congr (fun v _ => (W.read_map v _ rfl y).symm)⟩
  rw [constantCoeff_apply,coeff_map,hy]

variable (W : Window p l)

lemma fin_bound (E : IF) [FiniteDimensional K E] :
    traceGap K E ≤ finrank K E := by
  have h := traceGap_mul_norm_finrank_le_one K E
  have h' := cast_bound p _ (finrank_pos (R := K) (M := E))
  exact le_of_mul_le_mul_right (h.trans h')
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr finrank_pos.ne'))

/-- Bare (constant lift) bound. -/
public lemma bare (w : Pair p) (E : IF) [FiniteDimensional K E]
    {B : ℝ} (hb : W.base ≤ B) (hd : finrank K E ≤ B) (x : E) :
    ‖W.φ w x‖ ≤ B ^ 5 ^ l * ‖x‖ := by
  let f v := (W.φ v).comp (algebraMap E Ω)
  obtain ⟨y,hy,hc⟩ := Newton.raise (w := w) (j := 0) (.id E) f
    (fun v x => W.θ_φ ..) (fun x => ⟨x,rfl⟩) (discrete p)
    (W.ample.p_le.trans hb) ((fin_bound E).trans hd) (fun u =>
      ⟨algebraMap K E u,rfl,
        (W.cost_φ_Y w 0 ((w.Y 0).algebraMap_mem u)).mono (by
          rw [norm_algebraMap' _]; gcongr)⟩) x
  change y = x at hy
  subst y
  exact hc.bound

end Window
end OAI.NumberTheory.Transcendence.Deep.N

end

/-! # Descent in the Gauss field -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.N
open IntermediateField Ultrametric Arith.Local
variable {p l : ℕ} [Fact p.Prime]

local notation "K" => PX.K p
local notation "Ω" => PX.C p
local notation "IF" => IntermediateField K Ω
local notation "G" => PX.localGal p


local notation "A" => algebraicClosure K Ω
open scoped Ultrametric.SubfieldInstances

variable (p) in
lemma dense : DenseRange (algebraMap A Ω) :=
  (PX.dense_isAlgebraic p).mono (fun x hx => ⟨⟨x,mem_algebraicClosure_iff.mpr hx⟩,rfl⟩)

lemma prolong (τ : A ≃ₐ[K] A) :
    ∃ g : G, ∀ x : A, g.val x = τ x := by
  obtain ⟨f,hf,h⟩ := Gauss.exists_iso_extension _ (dense p)
    ((algebraMap A Ω).comp τ.toRingHom)
    (fun x => (isometry_algHom τ.toAlgHom).norm_map_of_map_zero (map_zero _) x)
  have hc (x : K) : f (algebraMap K Ω x) = algebraMap K Ω x := by
    rw [IsScalarTower.algebraMap_apply K A Ω,h]
    exact congrArg (algebraMap A Ω) (τ.commutes x)
  have hs : Function.Surjective f := fun x =>
    (dense p).induction_on x
      (AddMonoidHomClass.isometry_of_norm f hf).isClosedEmbedding.isClosed_range
      (fun a => ⟨_, (h (τ.symm a)).trans (congrArg (algebraMap A Ω) (τ.apply_symm_apply _))⟩)
  exact ⟨⟨AlgEquiv.ofBijective { f with commutes' := hc } ⟨f.injective,hs⟩,hf⟩, h⟩

variable {E : Type} [Field E] [Algebra (PX.K p) E] [Algebra.IsAlgebraic (PX.K p) E]

def into (i : E →ₐ[K] Ω) : E →ₐ[K] A :=
  i.codRestrict (A).toSubalgebra (fun x => mem_algebraicClosure_iff.mpr
    ((Algebra.IsAlgebraic.isAlgebraic x).algHom i))

public lemma conjugate (i j : E →ₐ[K] Ω) :
    ∃ g : G, ∀ x, g.val (i x) = j x := by
  let := (into i).toRingHom.toAlgebra
  have : IsScalarTower K E A :=
    .of_algebraMap_eq (fun x => ((into i).commutes x).symm)
  let f := (into j).liftNormal A
  obtain ⟨g,hg⟩ := prolong (AlgEquiv.ofBijective f (f.normal_bijective K _ _))
  exact ⟨g, fun x => (hg (into i x)).trans
    (congrArg Subtype.val ((into j).liftNormal_commutes A x))⟩

@[expose] public def loss (p : ℕ) : ℝ := (p : ℝ) ^ (p / (p - 1 : ℝ)^2)
public lemma loss_one (p : ℕ) [Fact p.Prime] : 1 ≤ loss p := one_le_ax_factor p

public lemma approx (F : IF) [Algebra.IsAlgebraic K F] (x : Ω) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ g : G, Fix g F → ‖g.val x - x‖ ≤ ε) :
    ∃ y : F, ‖x - (y : Ω)‖ ≤ ε * loss p := by
  let i := into F.val
  let H := i.fieldRange.fixingSubgroup
  choose s hs using fun τ : H => prolong τ.val
  have hall (τ) : Fix (s τ) F := by
    intro a ha
    let y : F := ⟨a,ha⟩
    have he : τ.val (i y) = i y :=
      (i.fieldRange.mem_fixingSubgroup_iff _).mp τ.prop _ (AlgHom.mem_fieldRange.mpr ⟨y,rfl⟩)
    exact (hs τ (i y)).trans (congrArg Subtype.val he)
  let : SMul H Ω := ⟨fun τ => (s τ).val⟩
  have : IsIsometricSMul H Ω :=
    ⟨fun τ => AddMonoidHomClass.isometry_of_norm _ (gal_norm (s τ))⟩
  have hd (y : A) : (MulAction.orbit H y).Finite :=
    (finite_orbit_gal (Algebra.IsAlgebraic.isAlgebraic y)).subset
      (MulAction.orbit_subgroup_subset H y)
  have : IsAlgClosed A := IsAlgClosure.isAlgClosed K
  obtain ⟨y,hy,hxy⟩ := ax_of_denseRange p hd _ (algebraMap_isometry A Ω)
    (fun τ y => (hs τ y).symm) (dense p) x hε (fun τ => h _ (hall τ))
  have hm : y ∈ i.fieldRange := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup i.fieldRange]
    exact (mem_fixedField_iff ..).mpr (fun τ hτ => hy ⟨τ,hτ⟩)
  obtain ⟨z,rfl⟩ := AlgHom.mem_fieldRange.mp hm
  exact ⟨z,hxy⟩

public lemma of_fix {F : IF} [FiniteDimensional K F] {x : Ω}
    (h : ∀ g : G, Fix g F → g.val x = x) : x ∈ F := by
  have hm : x ∈ Set.range (algebraMap F Ω) := by
    rw [← (algebraMap_isometry F Ω).isClosedEmbedding.isClosed_range.closure_eq]
    refine Metric.mem_closure_iff.mpr fun ε hε => ?_
    have hl : 0 < loss p := zero_lt_one.trans_le (loss_one p)
    have hd : 0 < ε / 2 / loss p := by positivity
    obtain ⟨y,hy⟩ := approx F x hd (fun g hg => by
      rw [h g hg,sub_self,norm_zero]; exact hd.le)
    refine ⟨_, ⟨y,rfl⟩, ?_⟩
    rw [dist_eq_norm]
    rw [div_mul_cancel₀ _ hl.ne'] at hy
    exact hy.trans_lt (half_lt_self hε)
  obtain ⟨y,rfl⟩ := hm
  exact y.prop

public lemma le_of_fix {F E : IF} [FiniteDimensional K F]
    (h : ∀ g : G, Fix g F → Fix g E) : E ≤ F :=
  fun _ hx => of_fix (fun g hg => h g hg _ hx)

end OAI.NumberTheory.Transcendence.Deep.N

end

/-!
# Bounded traces on cheap levels

First use triangularity in ε (called X here) to estimate traces and
to move among branches agreeing to given depth. Then take traces in
two steps: sum evaluations over embeddings, down to a Kummer level;
finish at the Kummer level using the clean lifts.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.N
open IntermediateField Polynomial Module
open Ultrametric
open scoped Ultrametric.SubfieldInstances

variable {p l : ℕ} [Fact p.Prime]

local notation "K" => PX.K p
local notation "Ω" => PX.C p
local notation "IF" => IntermediateField K Ω
local notation "G" => PX.localGal p


namespace Window

variable {W : Window p l} {w : Pair p} {j : ℕ} {B : ℝ} {E : IntermediateField (PX.K p) (PX.C p)}

public lemma short_mul (W : Window p l) (w i) (a) : ‖W.t w ^ i * a‖ ≤ ‖a‖ :=
  (norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (short_pow (W.norm_t _) _))

lemma shifted (y : Polynomial E) (i : ℕ) :
    ‖W.read w (X ^ i * y)‖ ≤ ‖W.read w y‖ := by
  rw [map_mul,map_pow,W.read_X]; exact W.short_mul ..

lemma entry {i} (hi : i < l) (y : Polynomial E) :
    ‖y.coeff 0‖ ≤ W.base * ‖W.read w (X ^ i * y)‖ := by
  rw [map_mul,map_pow,W.read_X]
  simpa [θ_read] using W.ample.symbol w i hi (W.read w y)

lemma triangle {S : Type} [NormedAddCommGroup S] [IsUltrametricDist S]
    (f : Polynomial E → S) (hf : ∀ a b, f (a + b) = f a + f b) (hz : ∀ y, f (X^l * y) = 0)
    (hB : W.base ≤ B)
    (lift : ∀ x : E, ∃ y, y.coeff 0 = x ∧ ‖W.read w y‖ ≤ B * ‖x‖ ∧
      ∀ i : ℕ, ‖f (X^i * y)‖ ≤ B * ‖x‖) (y) :
    ‖f y‖ ≤ (B^2)^l * ‖W.read w y‖ := by
  have h1 : 1 ≤ B := W.one_le.trans hB
  have h0 : 0 ≤ B := zero_le_one.trans h1
  suffices h : ∀ i ≤ l, ∀ z, ‖f (X ^ i * z)‖ ≤
      (B^2)^(l-i) * ‖W.read w (X ^ i * z)‖ by simpa using h 0 l.zero_le y
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro z
    rw [hz, norm_zero]
    positivity
  | of_succ i hi ih =>
    intro z
    let M := ‖W.read w (X ^ i * z)‖
    change _ ≤ _ * M
    obtain ⟨u,hu,hs,ht⟩ := lift (z.coeff 0)
    have he : B * ‖z.coeff 0‖ ≤ B^2 * M := by
      rw [sq,mul_assoc]
      gcongr
      exact (entry hi z).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    obtain ⟨v,hv⟩ : X ∣ z - u := X_dvd_iff.mpr (by rw [coeff_sub,hu,sub_self])
    have e : X ^ (i+1) * v = X ^ i * z - X ^ i * u := by
      rw [pow_succ,mul_assoc,← hv,mul_sub]
    have h2 := one_le_pow₀ (n := 2) h1
    have hw : ‖W.read w (X ^ (i+1) * v)‖ ≤ B^2 * M := by
      rw [e,map_sub]
      exact sub_le_of (le_mul_of_one_le_left (norm_nonneg _) h2)
        ((shifted u i).trans (hs.trans he))
    rw [← eq_sub_iff_add_eq.mp e,hf,
      show l-i=l-(i+1)+1 by omega, pow_succ (B^2),mul_assoc _ _ M]
    exact add_le_of ((ih v).trans (mul_le_mul_of_nonneg_left hw (by positivity)))
      (((ht i).trans he).trans (le_mul_of_one_le_left
        (mul_nonneg (sq_nonneg _) (norm_nonneg _)) (one_le_pow₀ h2)))

lemma move {v} (hn : w.Near v j) (hc : W.Cheap w j E B) (hB : W.base ≤ B)
    (y : Polynomial E) :
    ‖W.read v y‖ ≤ (B^2)^l * ‖W.read w y‖ := by
  refine triangle _ (map_add _) (fun y => by
    rw [map_mul,map_pow,W.read_X,W.t_nil,zero_mul]) hB ?_ _
  intro x
  obtain ⟨u,hu,h⟩ := hc x
  exact ⟨u,hu,h.bound,fun i => (shifted ..).trans (h.near hn)⟩

lemma trace_T (hj : 0 < j) (h3 : W.base ^ 3 ≤ B)
    (y : Polynomial (w.T j)) {k} (hk : k < l) :
    ‖Algebra.trace K _ (y.coeff k)‖ ≤ (B^2)^l * ‖W.read w y‖ := by
  have hB := (le_self_pow₀ W.one_le (by decide : 3 ≠ 0)).trans h3
  have h1 := W.one_le.trans hB
  refine triangle (fun y => Algebra.trace K _ (y.coeff k))
    (fun a b => by rw [coeff_add,map_add]) (fun y => by
      rw [coeff_X_pow_mul',ite_eq_right hk.not_ge,map_zero]) hB ?_ _
  intro x
  obtain ⟨u,hu,h,ht⟩ := W.clean_lift w j hj x
  refine ⟨u,hu,h.bound.trans (by gcongr),fun i => ?_⟩
  apply le_trans _ (le_mul_of_one_le_left (norm_nonneg _) h1)
  rw [coeff_X_pow_mul']
  split
  · by_cases he : k-i = 0
    · rw [he,hu]
      exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_traceGap K _)).trans
        (traceGap_mul_norm_trace_le ..)
    rw [ht _ he, norm_zero]; positivity
  · rw [map_zero,norm_zero]; positivity

variable [FiniteDimensional (PX.K p) E]

lemma emb (hc : W.Cheap w j E B) (hB : W.base ≤ B)
    (σ : E →ₐ[K] Ω) (h : w.T j ≤ E)
    (hσ : ∀ x : w.T j, σ (inclusion h x) = x)
    (y : Polynomial E) :
    ‖W.ev w σ.toRingHom y‖ ≤ (B^2)^l * ‖W.read w y‖ := by
  obtain ⟨g,hg⟩ := conjugate σ E.val
  have ht : Fix g (w.T j) := by
    intro x hx
    exact (congrArg g.val (hσ ⟨x,hx⟩).symm).trans (hg _)
  rw [← W.norm_act g, W.act_ev w g σ.toRingHom (algebraMap E Ω)
    (fun x => (Algebra.IsAlgebraic.isAlgebraic x).algHom σ) hg]
  exact move (w.turn_near ht) hc hB y

lemma exists_map {R S : Type} [Semiring R] [Semiring S] (f : R → S) (hf : f 0 = 0)
    (y : Polynomial R) : ∃ z : Polynomial S, ∀ i, z.coeff i = f (y.coeff i) := by
  refine ⟨∑ k ∈ y.support, monomial k (f (y.coeff k)), fun i => ?_⟩
  simp [finsetSum_coeff,coeff_monomial]
  grind

lemma traced (hc : W.Cheap w j E B) (hB : W.base ≤ B)
    (h : w.T j ≤ E) (y : Polynomial (extendScalars h)) :
    ∃ z : Polynomial (w.T j),
      (∀ i, Algebra.trace K _ (z.coeff i) = Algebra.trace K _ (y.coeff i)) ∧
      ‖W.read w z‖ ≤ (B^2)^l * ‖W.read w y‖ := by
  obtain ⟨z,hz⟩ := exists_map (Algebra.trace (w.T j) (extendScalars h)) (map_zero _) y
  refine ⟨z,fun i => by rw [hz,Algebra.trace_trace],?_⟩
  have he : z.map (algebraMap _ Ω) =
      ∑ σ : extendScalars h →ₐ[w.T j] Ω, y.map σ.toRingHom := by
    ext i
    simp only [finsetSum_coeff,coeff_map,hz]
    exact trace_eq_sum_embeddings Ω
  rw [← W.read_map w (algebraMap (w.T j) Ω) rfl z, he,map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun σ _ => ?_)
  rw [read,W.ev_map]
  exact emb hc hB (σ.restrictScalars K) h σ.commutes y

public theorem Cheap.trace (hc : W.Cheap w j E B) (hj : 0 < j) (h3 : W.base ^ 3 ≤ B)
    (h : w.T j ≤ E) (y : Polynomial E) {i} (hi : i < l) :
    ‖Algebra.trace K E (y.coeff i)‖ ≤ ((B^2)^l)^2 * ‖W.read w y‖ := by
  have hB := (le_self_pow₀ W.one_le (by decide : 3 ≠ 0)).trans h3
  obtain ⟨z,hz,ht⟩ := traced hc hB h y
  have e := hz i
  change _ = Algebra.trace K E (y.coeff i) at e
  rw [← e,sq,mul_assoc]
  exact (trace_T hj h3 z hi).trans (mul_le_mul_of_nonneg_left ht (by positivity))

end Window
end OAI.NumberTheory.Transcendence.Deep.N
