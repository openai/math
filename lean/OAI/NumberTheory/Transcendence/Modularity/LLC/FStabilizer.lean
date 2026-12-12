module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.FCurveFacts
public import OAI.NumberTheory.Transcendence.Modularity.LLC.FAwayLink
public import OAI.NumberTheory.Transcendence.Modularity.LLC.FArithmetic
import OAI.NumberTheory.Transcendence.Modularity.LLC.FFiber
import OAI.NumberTheory.Transcendence.Modularity.EC.IsoClassification
import OAI.NumberTheory.Transcendence.Exponential.CM.End

/-! # Quaternionic structure of stabilizers in the supersingular locus

Each point of the full away-from-q tower can be realized by a fixed
supersingular elliptic curve with compatible markings. Whenever this
is the case and we have compatible links for transitions plus certain
transitivity and finiteness properties, we show that the stabilizer
of such a point under away-from-q GL₂ can be recognized in terms of
a definite quaternion algebra. Moreover we record a congruence estimate
for links, for application in a jet criterion later.
-/

@[expose] public section
noncomputable section

/-! ## Tate coordinates of a system of markings -/

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

open Matrix Function

namespace Markings
variable {q p : Nat.Primes} {d : ℕ} {k : Type} [Field k]
variable (A : Markings q d k)

/-- Map from local columns given by the markings. -/
def tateMap (h : p ≠ q) : (Fin 2 → ℤ_[p]) →ₗ[ℤ_[p]] A.E.Tate p where
  toFun x := {
    ev := fun r => A.markP h r (Col.mod _ (Col.single p x))
    ev_zero := by
      simpa only [pow_zero, one_smul] using A.markP_killed h 0 (Col.mod _ (Col.single p x))
    step n := by rw [markP_step, Vec.reduce_mod]
  }
  map_add' _ _ := TateModule.ext (fun n => by
    rw [TateModule.add_ev]
    dsimp only
    rw [map_add, map_add, map_add])
  map_smul' a x := TateModule.ext fun n => by
    rw [TateModule.smul_ev]
    dsimp only [RingHom.id_apply]
    rw [← map_nsmul]
    congr 1
    funext i
    rw [Pi.smul_apply, nsmul_eq_mul, Col.mod_prime_pow, Col.mod_prime_pow, Col.proj_single,
      Col.proj_single, Pi.smul_apply, smul_eq_mul, map_mul, ZMod.natCast_zmod_val]

lemma tateMap_ev (h : p ≠ q) (x : Col) (r : ℕ) :
    (A.tateMap h (Col.proj p x)).ev r = A.markP h r (Col.mod _ x) :=
  congrArg (A.markP h r) (funext fun _ => by rw [Col.mod_prime_pow,Col.mod_prime_pow,Col.proj_single])

variable [CharP k q.val]

lemma tateMap_bijective (h : p ≠ q) : Bijective (A.tateMap h) := by
  constructor
  · intro x y e
    funext i
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    have hcol := A.markP_injective h n (show A.markP h n (Col.mod _ (Col.single p x)) =
      A.markP h n (Col.mod _ (Col.single p y)) from congrArg (·.ev n) e)
    simpa only [Col.mod_prime_pow, Col.proj_single] using congrFun hcol i
  · intro x
    let s (n) := {v : Col | (A.tateMap h (Col.proj p v)).ev n = x.ev n}
    have c (n) : IsClosed (s n) := by
      simp only [s, A.tateMap_ev]
      exact (isClosed_discrete {v | A.markP h n v = x.ev n}).preimage (Col.continuous_mod _)
    suffices hn : (⋂ n, s n).Nonempty by
      obtain ⟨v,hv⟩ := hn
      exact ⟨_, TateModule.ext (Set.mem_iInter.mp hv)⟩
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      s ?_ ?_ (c _).isCompact c
    · intro n v e
      exact (TateModule.step ..).symm.trans ((congrArg (p.val • ·) e).trans (x.step n))
    · intro n
      obtain ⟨v,hv⟩ := A.markP_onto h n _ (x.killed n)
      obtain ⟨w,rfl⟩ := Col.mod_surjective _ v
      exact ⟨w,(A.tateMap_ev ..).trans hv⟩

def frame (h : p ≠ q) : (Fin 2 → ℤ_[p]) ≃ₗ[ℤ_[p]] A.E.Tate p :=
  .ofBijective _ (A.tateMap_bijective h)

lemma frame_ev (h : p ≠ q) (x : Col) (r : ℕ) :
    (A.frame h (Col.proj p x)).ev r = A.markP h r (Col.mod _ x) :=
  A.tateMap_ev ..

variable (B C : Markings q d k)

/-- Matrix between two marked curves. -/
def intMat (h : p ≠ q) : A.E.Hom B.E →+ Matrix (Fin 2) (Fin 2) ℤ_[p] where
  toFun φ := LinearMap.toMatrix' ((B.frame h).symm.toLinearMap ∘ₗ
    φ.tate p ∘ₗ (A.frame h).toLinearMap)
  map_add' _ _ := by simp [LinearMap.add_comp, LinearMap.comp_add]
  map_zero' := by simp

lemma det_intMat (h : p ≠ q) (φ : A.E.End) :
    (A.intMat A h φ).det = LinearMap.det (φ.tate p) :=
  (LinearMap.det_toMatrix' _).trans (LinearMap.det_conj _ (A.frame h).symm)

lemma frame_intMat (h : p ≠ q) (φ : A.E.Hom B.E) (x) :
    B.frame h (A.intMat B h φ *ᵥ x) = φ.tate p (A.frame h x) := by
  simp [intMat, LinearMap.toMatrix'_mulVec]

lemma intMat_comp (h : p ≠ q) (φ : A.E.Hom B.E) (ψ : B.E.Hom C.E) :
    A.intMat C h (ψ.comp φ) = B.intMat C h ψ * A.intMat B h φ :=
  mulVec_injective (funext fun _ => (C.frame h).injective (by
    rw [← mulVec_mulVec,frame_intMat,frame_intMat,frame_intMat,
      EC.Hom.tate_comp,LinearMap.comp_apply]))

lemma intMat_one (h : p ≠ q) : A.intMat A h 1 = 1 :=
  mulVec_injective (funext fun _ => (A.frame h).injective (by rw [frame_intMat, EC.Hom.tate_one,
    Module.End.one_apply,one_mulVec]))

abbrev Mat (p : Nat.Primes) := Matrix (Fin 2) (Fin 2) ℚ_[p]

def mat (h : p ≠ q) : A.E.Hom B.E →+ Mat p :=
  PadicInt.Coe.ringHom.mapMatrix.toAddMonoidHom.comp (A.intMat B h)

lemma mat_apply (h : p ≠ q) (φ : A.E.Hom B.E) (i j) :
    A.mat B h φ i j = A.intMat B h φ i j := rfl

lemma mat_comp (h : p ≠ q) (φ : A.E.Hom B.E) (ψ : B.E.Hom C.E) :
    A.mat C h (ψ.comp φ) = B.mat C h ψ * A.mat B h φ :=
  (congrArg PadicInt.Coe.ringHom.mapMatrix (A.intMat_comp B C h φ ψ)).trans (map_mul ..)

lemma mat_one (h : p ≠ q) : A.mat A h 1 = 1 :=
  (congrArg PadicInt.Coe.ringHom.mapMatrix (A.intMat_one h)).trans (map_one _)

lemma det_mat (h : p ≠ q) (φ : A.E.End) :
    (A.mat A h φ).det = LinearMap.det (φ.tate p) :=
  (PadicInt.Coe.ringHom.map_det (A.intMat A h φ)).symm.trans
    (congrArg _ (A.det_intMat ..))

lemma integral (h : p ≠ q) (φ : A.E.Hom B.E) (i j) : ‖A.mat B h φ i j‖ ≤ 1 :=
  (A.intMat B h φ i j).2

def matEnd (h : p ≠ q) : A.E.End →+* Mat p where
  __ := A.mat A h
  map_one' := A.mat_one h
  map_mul' _ _ := A.mat_comp A A h ..

variable {A B}

lemma markP_of_scalar (h : p ≠ q) (φ : A.E.Hom B.E) (n : ℕ)
    (hn : A.mat B h φ = ↑n) (r : ℕ) (v) :
    φ.pt (A.markP h r v) = n • B.markP h r v := by
  have e : A.intMat B h φ = ↑n := by
    have e' : PadicInt.Coe.ringHom.mapMatrix _ = _ :=
      hn.trans (map_natCast PadicInt.Coe.ringHom.mapMatrix n).symm
    exact Matrix.ext fun i j => Subtype.ext (congrArg (fun M => M i j) e')
  obtain ⟨x,rfl⟩ := Col.mod_surjective _ v
  rw [← A.frame_ev, ← EC.Hom.tate_ev, ← A.frame_intMat, e, ← nsmul_one, smul_mulVec,
    one_mulVec, map_nsmul, TateModule.nsmul_ev, frame_ev]

lemma map_mark_of_mat (ss : ∀ P : B.E.Pt, q.val • P = 0 → P = 0) (φ : A.E.Hom B.E)
    (hφ : ∀ (p : Nat.Primes) (h : p ≠ q), A.mat B h φ = 1)
    (m : DLvl q d) (v) : φ.pt (A.mark m v) = B.mark m v :=
  map_mark ss (fun p h r v =>
    (markP_of_scalar h φ 1 (by rw [Nat.cast_one, hφ]) r v).trans (one_smul _ _)) m v

end Markings

lemma AwayLink.mat {q p : Nat.Primes} {d : ℕ} {k : Type} [Field k] [CharP k q.val]
    {A B : Markings q d k} {g : Away q} {φ : A.E.Hom B.E}
    (hl : AwayLink g A B φ) (h : p ≠ q) :
    A.mat B h φ = Scale.den g • ((g.val p)⁻¹).val := by
  have e : A.intMat B h φ = (Scale.matrix g).map (ZHat.proj p) := by
    apply mulVec_injective; funext v
    apply (B.frame h).injective
    rw [A.frame_intMat, ← Col.proj_single p v, ← Col.proj_mulVec]
    apply TateModule.ext; intro r
    rw [EC.Hom.tate_ev,A.frame_ev,B.frame_ev,hl.markP]
  rw [← Scale.localMat_matrix]
  ext i j
  rw [Markings.mat_apply,e]; rfl

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

/-! ## Recognizing equality of frames via Tate modules -/

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

namespace Markings

variable {q p : Nat.Primes} {d : ℕ} {k : Type} [Field k] [CharP k q.val]

/-- Realized up to a denominator prime to q. This does not in itself
record a degree condition. -/
def Realizes (A B : Markings q d k) (g : Away q) : Prop :=
  ∃ (n : ℕ) (φ : A.E.Hom B.E), ¬ q.val ∣ n ∧
    ∀ (p : Nat.Primes) (h : p ≠ q), A.mat B h φ = n • (g.val p).val

variable {A B C : Markings q d k} {g g' : Away q}

lemma Realizes.mul (h : Realizes B C g) (h' : Realizes A B g') :
    Realizes A C (g*g') := by
  obtain ⟨n,φ,hn,hφ⟩ := h
  obtain ⟨m,ψ,hm,hψ⟩ := h'
  refine ⟨n*m,φ.comp ψ, (q.prop.dvd_mul.not).mpr (not_or.mpr ⟨hn,hm⟩), fun p hp => ?_⟩
  rw [mat_comp _ B, hφ,hψ,smul_mul_assoc,mul_smul_comm,mul_smul]
  rfl

lemma realizes_of_link {φ} (h : AwayLink g A B φ) :
    Realizes A B g⁻¹ :=
  ⟨_,φ,Scale.den_good _, fun _ hp => h.mat hp⟩

variable [IsAlgClosed k] [CurveFacts]

lemma det (A : Markings q d k) (h : p ≠ q) (φ : A.E.End) :
    (A.mat A h φ).det = φ.degree := by
  rw [det_mat, CurveFacts.det h, PadicInt.coe_natCast]

lemma faithful (A : Markings q d k) (h : p ≠ q) : Function.Injective (A.mat A h) := by
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  have e := A.det h φ
  rw [hφ,Matrix.det_zero] at e
  exact (CurveFacts.deg φ).eq_zero_iff.mp (Nat.cast_eq_zero.mp e.symm)

lemma Realizes.unscaled (h : Realizes A B 1) :
    ∃ φ : A.E.Hom B.E, ∀ (p : Nat.Primes) (hp : p ≠ q), A.mat B hp φ = 1 := by
  classical
  unfold Realizes at h
  change ∃ (n : ℕ) (φ : A.E.Hom B.E), ¬ q.val ∣ n ∧
    ∀ (p : Nat.Primes) (hp : p ≠ q), A.mat B hp φ = n • (1 : Mat p) at h
  let n := Nat.find h
  obtain ⟨φ,hn,hφ⟩ := Nat.find_spec h
  by_cases he : n = 1
  · exact ⟨φ, by intro p hp; rw [hφ,show Nat.find h = 1 from he,one_smul]⟩
  obtain ⟨l,hl,m,hm⟩ := Nat.exists_prime_and_dvd he
  let p : Nat.Primes := ⟨l,hl⟩
  have hp : p ≠ q := by
    rintro rfl
    exact hn ⟨m,hm⟩
  have hq : ¬ q.val ∣ m := fun e => hn (dvd_trans e (Dvd.intro_left _ hm.symm))

  have hnφ : A.mat B hp φ = ↑n := (hφ p hp).trans (nsmul_one n)
  have hz (P) (hP : p.val • P = 0) : φ.pt P = 0 := by
    obtain ⟨v,rfl⟩ := A.markP_onto hp 1 P (by simpa)
    rw [markP_of_scalar hp φ n hnφ, hm, mul_comm, mul_smul,
      show l • B.markP hp 1 v = 0 by simpa using B.markP_killed hp 1 v, smul_zero]
  obtain ⟨ψ,e⟩ := CurveFacts.dvd_away hp φ hz
  have hlt : m < n := by
    rw [hm]
    exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero (by rintro rfl; exact hq (dvd_zero _))) hl.one_lt
  refine (Nat.find_min h hlt ⟨ψ,hq,fun r hr => ?_⟩).elim
  have e' := hφ r hr
  rw [← e,map_nsmul,show Nat.find h = p.val * m from hm,mul_smul] at e'
  rw [← Nat.cast_smul_eq_nsmul ℚ_[r], ← Nat.cast_smul_eq_nsmul ℚ_[r] p.val] at e'
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr p.prop.ne_zero) e'

theorem iso_of_realizes (ss : ∀ P : B.E.Pt, q.val • P = 0 → P = 0)
    (h : Realizes A B 1) (h' : Realizes B A 1)
    (m : DLvl q d) : Nonempty ((A.atLevel m).Iso (B.atLevel m)) := by
  obtain ⟨φ,hφ⟩ := h.unscaled
  obtain ⟨ψ,hψ⟩ := h'.unscaled
  obtain ⟨p,hp⟩ := exists_ne q
  obtain ⟨i,rfl⟩ := φ.of_left_inverse ψ (A.faithful hp (by
    rw [mat_comp _ B,hψ,hφ,mat_one,one_mul]))
  exact ⟨⟨i,map_mark_of_mat ss i.hom hφ m⟩⟩

end Markings

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

/-! ## Quasi-endomorphisms -/

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

namespace Markings

open scoped TensorProduct
open Filter

variable {q p : Nat.Primes} {d : ℕ} {k : Type} [Field k] (A : Markings q d k)

/-- Endomorphisms up to isogeny. -/
abbrev Quasi := ℚ ⊗[ℤ] A.E.End

def incl : A.E.End →+* A.Quasi :=
  Algebra.TensorProduct.includeRight.toRingHom

lemma denom (x : A.Quasi) : ∃ n : ℕ, 0 < n ∧ ∃ f, n • x = A.incl f :=
  ratTensor_denom x

variable [CharP k q.val]

def split (h : p ≠ q) : A.Quasi →ₐ[ℚ] Mat p :=
  AlgHom.liftEquiv ℤ ℚ _ _ (A.matEnd h).toIntAlgHom

lemma split_incl (h : p ≠ q) (φ) :
    A.split h (A.incl φ) = A.mat A h φ :=
  show (1 : ℚ) • A.mat A h φ = _ from one_smul _ _

lemma integral_split (x : A.Quasi) :
    ∀ᶠ p in cofinite, ∀ (h : p ≠ q) i j, ‖A.split h x i j‖ ≤ 1 := by
  obtain ⟨n,hn,f,e⟩ := A.denom x
  filter_upwards [GLq.eventually_factorization n] with p hp h i j
  have hb := A.integral A h f i j
  rw [← split_incl, ← e, map_nsmul, Matrix.smul_apply, nsmul_eq_mul, norm_mul,
    GLq.norm_nat_eq p hn.ne', hp, pow_zero, one_mul] at hb
  exact hb

lemma split_det_nsmul (x : A.Quasi) (n : ℕ) (h : p ≠ q) :
    (A.split h (n • x)).det = n ^ 2 * (A.split h x).det := by
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p],Matrix.det_smul,Fintype.card_fin]

variable [IsAlgClosed k] [CurveFacts]

lemma exists_det (x : A.Quasi) :
    ∃ r : ℚ, (x ≠ 0 → 0 < r) ∧
      ∀ (p : Nat.Primes) (h : p ≠ q), (A.split h x).det = r := by
  obtain ⟨n,hn,f,e⟩ := A.denom x
  refine ⟨f.degree / n ^ 2, fun hx => ?_, fun p h => ?_⟩
  · have hf : 0 < f.degree := by
      refine Nat.pos_of_ne_zero fun h => hx ?_
      rw [(CurveFacts.deg f).eq_zero_iff.mp h,map_zero, ← Nat.cast_smul_eq_nsmul ℚ,
        smul_eq_zero] at e
      exact e.resolve_left (by positivity)
    positivity
  · rw [Rat.cast_div,Rat.cast_pow,Rat.cast_natCast,Rat.cast_natCast,
      eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr hn.ne')), mul_comm,
      ← split_det_nsmul,e,split_incl,det]

def deg (x : A.Quasi) : ℚ := (A.exists_det x).choose

lemma deg_pos {x : A.Quasi} : x ≠ 0 → 0 < A.deg x :=
  (A.exists_det x).choose_spec.1

lemma det_split (h : p ≠ q) (x : A.Quasi) :
    (A.split h x).det = A.deg x :=
  (A.exists_det x).choose_spec.2 p h

lemma deg_nsmul (x : A.Quasi) (n : ℕ) :
    A.deg (n • x) = n ^ 2 * A.deg x := by
  obtain ⟨p,h⟩ := exists_ne q
  apply Rat.cast_injective (α := ℚ_[p])
  rw [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast, ← A.det_split h, split_det_nsmul, det_split]

lemma deg_incl (φ) : A.deg (A.incl φ) = φ.degree := by
  obtain ⟨p,h⟩ := exists_ne q
  apply Rat.cast_injective (α := ℚ_[p])
  rw [← A.det_split h,split_incl, det, Rat.cast_natCast]

lemma split_injective (h : p ≠ q) : Function.Injective (A.split h) := by
  rw [injective_iff_map_eq_zero]
  intro x e
  by_contra hx
  apply (Rat.cast_ne_zero (α := ℚ_[p])).mpr (A.deg_pos hx).ne'
  rw [← A.det_split h,e,Matrix.det_zero]

/-- q-adic norm of the rational degree. -/
def size (x : A.Quasi) : ℝ := ‖(A.deg x : ℚ_[q])‖

lemma size_incl (φ) : A.size (A.incl φ) = ‖(φ.degree : ℚ_[q])‖ := by
  rw [size,deg_incl,Rat.cast_natCast]

lemma size_nsmul (n : ℕ) (x : A.Quasi) :
    A.size (n • x) = ‖(n : ℚ_[q])‖ ^ 2 * A.size x := by
  simp only [size,deg_nsmul,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,norm_mul,norm_pow]

lemma size_nsmul_of_not_dvd (n : ℕ) (x : A.Quasi) (hn : ¬ q.val ∣ n) :
    A.size (n • x) = A.size x := by
  rw [size_nsmul, Padic.norm_natCast_eq_one_iff.mpr
    (q.prop.coprime_iff_not_dvd.mpr hn), one_pow, one_mul]

lemma size_nsmul_le (n : ℕ) (x : A.Quasi) :
    A.size (n • x) ≤ A.size x := by
  rw [size_nsmul]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (GLq.norm_nat ..))

variable (ss : ∀ P : A.E.Pt, q.val • P = 0 → P = 0)
include ss

private lemma dvd_q (φ : A.E.End)
    (h : A.size (A.incl φ) ≤ GLq.r q ^ 2) :
    ∃ ψ, q.val • ψ = φ := by
  apply CurveFacts.dvd_here ss
  by_cases hz : φ.degree = 0
  · rw [hz]; exact dvd_zero _
  rw [size_incl,GLq.norm_nat_eq q hz] at h
  exact (q.prop.pow_dvd_iff_le_factorization hz).mpr
    (le_of_not_gt fun h' => (pow_right_strictAnti₀ (GLq.r_pos q) (GLq.r_lt q) h').not_ge h)

lemma dvd_of_small (φ : A.E.End) (n : ℕ)
    (h : A.size (A.incl φ) ≤ GLq.r q ^ (2*n)) :
    ∃ ψ, q.val ^ n • ψ = φ := by
  induction n generalizing φ with
  | zero => exact ⟨φ, by simp⟩
  | succ n ih =>
    obtain ⟨ψ,rfl⟩ := A.dvd_q ss φ (h.trans (GLq.r_antitone q (by omega)))
    rw [map_nsmul,size_nsmul,GLq.norm_q, show 2 * (n+1) = 2 + 2*n by omega, pow_add] at h
    obtain ⟨θ,rfl⟩ := ih ψ ((mul_le_mul_iff_right₀ (pow_pos (GLq.r_pos q) _)).mp h)
    exact ⟨θ, by rw [pow_succ',mul_smul]⟩

lemma denom_away (x : A.Quasi) (hx : A.size x ≤ 1) :
    ∃ n : ℕ, ¬ q.val ∣ n ∧ ∃ f, n • x = A.incl f := by
  classical
  obtain ⟨hn,f,hf⟩ := Nat.find_spec (A.denom x)
  refine ⟨_,?_,f,hf⟩
  rintro ⟨m,e⟩
  rw [e] at hn
  rw [e,mul_smul] at hf
  have h : A.size (A.incl f) ≤ GLq.r q ^ 2 := by
    rw [← hf,size_nsmul,GLq.norm_q]
    exact mul_le_of_le_one_right (sq_nonneg _) ((A.size_nsmul_le m x).trans hx)
  obtain ⟨ψ,rfl⟩ := A.dvd_q ss f h
  have hm := Nat.pos_of_mul_pos_left hn
  apply Nat.find_min (A.denom x) (m := m) (by rw [e]; exact lt_mul_of_one_lt_left hm q.prop.one_lt)
  refine ⟨hm,ψ,?_⟩
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ q.val] at hf
  exact smul_right_injective _ (Nat.cast_ne_zero.mpr q.prop.ne_zero) hf

end Markings

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

/-! ## Which away elements arise from quasi-endomorphisms? -/

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

namespace Markings

variable {q : Nat.Primes} {d : ℕ} {k : Type} [Field k] [CharP k q.val]
variable (A : Markings q d k)

/-- Matrix of a quasi-endomorphism. -/
def MatrixOf (g : Away q) (z : A.Quasi) : Prop :=
  ∀ (p : Nat.Primes) (h : p ≠ q), A.split h z = (g.val p).val

namespace MatrixOf

variable {A} {g g' : Away q} {z z' : A.Quasi}

lemma ne_zero (hg : A.MatrixOf g z) : z ≠ 0 := by
  rintro rfl
  obtain ⟨p,h⟩ := exists_ne q
  exact (g.val p).ne_zero ((hg _ h).symm.trans (map_zero _))

lemma mul (hg : A.MatrixOf g z) (hg' : A.MatrixOf g' z') :
    A.MatrixOf (g*g') (z*z') := by
  intro p h; rw [map_mul,hg,hg']; rfl

lemma eq (hg : A.MatrixOf g z) (hg' : A.MatrixOf g' z) : g = g' := by
  apply Subtype.ext; apply RestrictedProduct.ext
  intro p
  by_cases h : p = q
  · subst p; simp
  · exact Units.ext ((hg p h).symm.trans (hg' p h))

variable [IsAlgClosed k] [CurveFacts]

lemma unique (hg : A.MatrixOf g z) (hg' : A.MatrixOf g z') : z = z' := by
  obtain ⟨p,h⟩ := exists_ne q
  exact A.split_injective h ((hg p h).trans (hg' p h).symm)

lemma realizes (ss : ∀ P : A.E.Pt, q.val • P = 0 → P = 0)
    (hg : A.MatrixOf g z) (hz : A.size z ≤ 1) : Realizes A A g := by
  obtain ⟨n,hn,f,hf⟩ := A.denom_away ss z hz
  exact ⟨n,f,hn,fun p h => by rw [← split_incl,← hf,map_nsmul,hg]⟩

end MatrixOf
end Markings

namespace AwayLink

open Scale

variable {q : Nat.Primes} {d : ℕ} {k : Type} [Field k] [CharP k q.val]
variable [IsAlgClosed k] [CurveFacts]
variable {A : Markings q d k} {g : Away q} {φ : A.E.End}

lemma rational (h : AwayLink g A A φ) :
    ∃ z : A.Quasi, A.MatrixOf g⁻¹ z ∧ A.size z = 1 ∧ den g • z = A.incl φ := by
  let z := (den g : ℚ)⁻¹ • A.incl φ
  have hden := (den_pos g).ne'
  have hz : den g • z = A.incl φ := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]
    exact smul_inv_smul₀ (Nat.cast_ne_zero.mpr hden) _
  refine ⟨z,?_,?_,hz⟩
  · intro p hp
    apply smul_right_injective _ (show (den g : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr hden)
    dsimp only
    rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul, ← map_nsmul,hz,
      Markings.split_incl,h.mat]
    rfl
  · rw [← A.size_nsmul_of_not_dvd _ _ (den_good g),hz,A.size_incl]
    exact Padic.norm_natCast_eq_one_iff.mpr (q.prop.coprime_iff_not_dvd.mpr h.degree_good)

/-- Congruence for links close to the identity. -/
lemma dvd_close (ss : ∀ P : A.E.Pt, q.val • P = 0 → P = 0)
    (h : AwayLink g A A φ) {z : A.Quasi} (hz : A.MatrixOf g⁻¹ z)
    (n : ℕ) (hsmall : A.size (z-1) ≤ GLq.r q ^ (2*n)) :
    ∃ ψ : A.E.End, q.val ^ n • ψ = φ - ↑(den g) := by
  obtain ⟨_,hz',-,e⟩ := h.rational
  rw [← hz.unique hz'] at e
  apply A.dvd_of_small ss
  rw [map_sub,← e,map_natCast,← nsmul_one, ← smul_sub]
  exact (A.size_nsmul_le ..).trans hsmall

end AwayLink

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

/-! ## Definite algebra and arithmetic stabilizer -/

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing

namespace Frames

open Markings

variable {q : Nat.Primes} {d : ℕ}

/-- Supersingular markings attached to the points of a frame system. -/
structure Marked (F : Frames q d) (k : Type) [Field k] where
  A : F.Pt → Markings q d k
  detect {x y : F.Pt}
      (h : ∀ m, Nonempty (((A x).atLevel m).Iso ((A y).atLevel m))) : x = y
  ss (x : F.Pt) (P : (A x).E.Pt) : q.val • P = 0 → P = 0
  link {x y : F.Pt} {g : Away q} (e : x.shift g = y) :
    ∃ φ, AwayLink g (A x) (A y) φ

variable {F : Frames q d} {k : Type} [Field k]
variable (s : F.Marked k) (x : F.Pt)

namespace Marked

/-- Quantitative congruence property of the arithmetic structure on the stabilizer. -/
def Congr (T : Arithmetic x.stab) : Prop :=
  ∀ (n : ℕ) (g : x.stab), g ∈ T.filtration (2*n) →
    ∀ φ, AwayLink g.val (s.A x) (s.A x) φ →
      ∃ ψ, q.val ^ n • ψ = φ - ↑(Scale.den g.val)

variable [IsAlgClosed k] [CharP k q.val] [CurveFacts]

lemma rational (g : Away q) (hg : g ∈ x.stab) :
    ∃ z, (s.A x).MatrixOf g z ∧ (s.A x).size z = 1 := by
  obtain ⟨_,hl⟩ := s.link (x.mem_stab.mp (x.stab.inv_mem hg))
  obtain ⟨z,hz,hu,-⟩ := hl.rational
  rw [inv_inv] at hz
  exact ⟨z,hz,hu⟩

lemma stabilize (g : Away q)
    (h : Realizes (s.A x) (s.A x) g)
    (h' : Realizes (s.A x) (s.A x) g⁻¹) : g ∈ x.stab := by
  let y := x.shift g
  obtain ⟨_,hl⟩ := s.link (show x.shift g = y from rfl)
  obtain ⟨_,hb⟩ := s.link (show y.shift g⁻¹ = x by
    dsimp only [y]; rw [← Pt.shift_mul, mul_inv_cancel, Pt.shift_one])
  apply x.mem_stab.mpr
  symm
  apply s.detect
  apply iso_of_realizes (s.ss y)
  · simpa only [inv_mul_cancel] using (realizes_of_link hl).mul h
  · simpa only [inv_inv, inv_mul_cancel] using h'.mul (realizes_of_link hb)

lemma noncomm [∀ m, Finite (F.X m)] (h : F.Good) :
    ∃ a b : (s.A x).Quasi, a*b ≠ b*a := by
  obtain ⟨p,hp⟩ := exists_ne q
  obtain ⟨a,b,hn⟩ := h.noncomm x hp
  obtain ⟨z,hz,-⟩ := s.rational x a.val a.2
  obtain ⟨w,hw,-⟩ := s.rational x b.val b.2
  refine ⟨z,w,fun e => hn ?_⟩
  exact congrArg (fun g : Away q => g.val p)
    ((hz.mul hw).eq (e.symm ▸ hw.mul hz))

/-- A quaternion model compatible with our matrices and degrees. -/
structure Quat where
  D : Definite {q}
  e : D.A ≃ₐ[ℚ] (s.A x).Quasi
  mat (a : D.Aˣ) : (s.A x).MatrixOf (D.away a) (e a.val)
  size (b) : (s.A x).size (e b) = ‖QA.nrd (D.ram q (by simp) b)‖

lemma exists_quat [Definite.Theory] [∀ m, Finite (F.X m)] (h : F.Good) :
    Nonempty (s.Quat x) := by
  obtain ⟨D,e,he,hs⟩ := Definite.Theory.recognize _ q
    (s.A x).deg (fun _ => (s.A x).split) (s.noncomm x h)
    (fun _ => (s.A x).deg_pos) (fun _ => (s.A x).det_split) (s.A x).integral_split
  refine ⟨⟨D,e.symm,?_,?_⟩⟩
  · intro a p hp
    rw [← hs, AlgEquiv.apply_symm_apply,D.away_apply _ p (by simpa using hp)]
    rfl
  · intro b
    rw [D.ram_nrd,Markings.size,← he,AlgEquiv.apply_symm_apply]

namespace Quat

variable {s x} (Q : s.Quat x)

lemma mem (a : Q.D.Aˣ) :
    Q.D.ramU q (by simp) a ∈ Dq.U q ↔ (s.A x).size (Q.e a.val) = 1 := by
  rw [Q.size,Dq.mem_U_iff_norm]
  rfl

lemma realizes (a : Q.D.Aˣ) (ha : Q.D.ramU q (by simp) a ∈ Dq.U q) :
    Realizes (s.A x) (s.A x) (Q.D.away a) :=
  (Q.mat a).realizes (s.ss x) ((Q.mem a).mp ha).le

def arith : Arithmetic x.stab where
  D := Q.D
  mem g := by
    constructor
    · intro hg
      obtain ⟨z,hz,hu⟩ := s.rational x g hg
      obtain ⟨a,rfl⟩ := Q.e.surjective z
      have ha := Q.D.isUnit (show a ≠ 0 from fun e =>
        hz.ne_zero (by rw [e,map_zero]))
      exact ⟨ha.unit,(Q.mat ha.unit).eq hz,(Q.mem _).mpr hu⟩
    · rintro ⟨a,rfl,ha⟩
      apply s.stabilize _ _ (Q.realizes a ha)
      rw [← map_inv]
      exact Q.realizes _ (by rw [map_inv]; exact inv_mem ha)

lemma matrix (g : x.stab) :
    (s.A x).MatrixOf g.val (Q.e (Q.arith.unit g).val) := by
  have e : Q.D.away (Q.arith.unit g) = g.val := Q.arith.away_unit g
  rw [← e]
  exact Q.mat _

lemma small {g : x.stab} {n : ℕ} (hg : g ∈ Q.arith.filtration n) :
    (s.A x).size (Q.e (Q.arith.unit g).val - 1) ≤ GLq.r q ^ n := by
  have ht := ((Dq.mem_filtration q (Q.arith.ram g) n).mp hg).2
  rw [GLq.norm_q] at ht
  erw [← map_one Q.e, ← map_sub, Q.size, map_sub, map_one]
  exact ht.le.trans (GLq.r_antitone q (Nat.le_succ n))

lemma congr : s.Congr x Q.arith := by
  intro n g hg φ h
  exact h.dvd_close (s.ss x) (Q.matrix g⁻¹) n (Q.small (inv_mem hg))

end Quat

/-- The stabilizer of each supersingular frame has a quaternionic
description with a congruence estimate. -/
theorem arithmetic [Definite.Theory] [∀ m, Finite (F.X m)] (h : F.Good) :
    ∃ T : Arithmetic x.stab, s.Congr x T := by
  obtain ⟨Q⟩ := s.exists_quat x h
  exact ⟨Q.arith,Q.congr⟩

end Marked
end Frames

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
