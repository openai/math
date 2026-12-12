module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.PeakReady

public import OAI.NumberTheory.Transcendence.Exponential.Transport.PeakControl
public import OAI.NumberTheory.Transcendence.Arith.Gauge.AbsoluteClip
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
import OAI.NumberTheory.Transcendence.MatrixApprox.Factor

/-!
# Algebraic finite Fourier decoder for peak drive

Closes `AdapterReady` (peak-transport amplitude service and control).

Grid packets → gates in sheet basis, indexed also by a register.
We write the inversion formula directly; orthogonality sends a wave
packet to a shift. We prove covariance under Galois and linear change
of sheet coordinates.

For unbounded columns or exceptional packets use a factorization.
* A packet error on a bad point becomes a rank error.
* Clip the left factor (column heights → joint height, modulo small
  rank), and pay logarithmic joint height on multiplying by the right factor.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive

open Matrix Groups MatrixApprox Arith

variable {ι J : Type} [DecidableEq ι] [Fintype ι]
  {n : ℕ} [NeZero n]

local notation "H" => (ι → ZMod n)

def nut (w y : H) : qbar := tateChar n (w ⬝ᵥ y)

omit [DecidableEq ι] [NeZero n] in
lemma nut_add (w u y : H) : nut (w + u) y = nut w y * nut u y := by
  rw [nut,add_dotProduct,AddChar.map_add_eq_mul]; rfl

omit [DecidableEq ι] in
lemma nut_height (w y : H) : height (nut w y) = 0 :=
  height_eq_zero_of_pow_eq_one (NeZero.ne n) (tateChar_pow _)


omit [DecidableEq ι] in
lemma nut_norm {L : Type} [NormedField L] (σ : qbar →+* L) (w y : H) :
    ‖σ (nut w y)‖ = 1 := by
  refine pow_left_inj₀ (norm_nonneg _) (zero_le_one' ℝ) (NeZero.ne n) |>.mp ?_
  rw [one_pow, ← norm_pow, ← map_pow, nut, tateChar_pow, map_one, norm_one]

omit [DecidableEq ι] in
lemma wave_eq (q : ι → ℤ) (y : H) :
    wave (ivec ℂ q) (GridApprox.point y) =
      algebraMap qbar ℂ (nut (ivec _ q) y) := by
  let z := ∑ i, q i * (y i).val
  have h : ivec _ q ⬝ᵥ y = (z : ZMod n) := by simp [ivec,dotProduct,z]
  rw [wave,nut,h,show algebraMap qbar ℂ _ = _ from coe_tateChar_intCast n z]
  simp [dotProduct,ivec,← mul_div_assoc,← Finset.sum_div,z,tatePeriod]

lemma sum_nut (w : H) :
    ∑ y, nut w y = if w = 0 then (Fintype.card H : qbar) else 0 := by
  split
  · rename_i hw
    simp [hw,nut]
  rename_i hw
  let χ : AddChar H qbar := {
    toFun := nut w
    map_zero_eq_one' := by simp [nut]
    map_add_eq_mul' := fun _ _ => by rw [nut,dotProduct_add,AddChar.map_add_eq_mul]; rfl }
  refine AddChar.sum_eq_zero_of_ne_one (ψ := χ) (fun e => hw ?_)
  ext i
  apply injective_tateChar n
  simpa [χ,nut] using DFunLike.congr_fun e (Pi.single i 1)


variable (G : GL ι (ZMod n))

def weightAt {L : Type} [Field L] (σ : qbar →+* L)
    (a b y : H) : L :=
  (Fintype.card H : L)⁻¹ * σ (nut (G.val *ᵥ b - G.val *ᵥ a) y)

def decode {L : Type} [Field L] (σ : qbar →+* L) :
    (H → Matrix J J L) →ₗ[L] Matrix (H × J) (H × J) L where
  toFun A := of fun (a,i) (b,j) => ∑ y, weightAt G σ a b y * A y i j
  map_add' := by
    intro x y
    ext ⟨a,i⟩ ⟨b,j⟩
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    ext ⟨a,i⟩ ⟨b,j⟩
    simp [Finset.mul_sum,mul_left_comm]

lemma decode_apply {L : Type} [Field L] (σ : qbar →+* L) (A : H → Matrix J J L)
    (a b : H) (i j : J) :
    decode G σ A (a,i) (b,j) = ∑ y, weightAt G σ a b y * A y i j := rfl

section

variable {L : Type} [Field L] (σ : qbar →+* L)

lemma map_decode (A : H → Matrix J J qbar) :
    (decode G (RingHom.id qbar) A).map σ = decode G σ (fun y => (A y).map σ) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  simp [decode_apply,weightAt]

lemma decode_shift (w : H) (M : Matrix J J L) (a b : H) (i j : J) :
    decode G σ (fun y => σ (nut w y) • M) (a,i) (b,j) =
      if G.val *ᵥ a = w + G.val *ᵥ b then M i j else 0 := by
  have hc : (Fintype.card H : L) ≠ 0 := by
    rw [← map_natCast σ]
    exact (map_ne_zero σ).mpr (by exact_mod_cast Fintype.card_ne_zero)
  rw [decode_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,weightAt,mul_assoc,← Finset.mul_sum]
  simp only [← mul_assoc (σ _) (σ _), ← map_mul, ← nut_add,
    ← Finset.sum_mul, ← map_sum, sum_nut]
  rw [add_comm (_ - _) w, ← add_sub_assoc]
  simp only [sub_eq_zero, eq_comm (a := w + _)]
  split
  · rw [map_natCast,inv_mul_cancel_left₀ hc]
  · rw [map_zero,zero_mul,mul_zero]

variable [DecidableEq J] [Fintype J]

lemma decode_left (A : H → Matrix J J L) (B : GL J L) :
    decode G σ (fun y => B.val * A y) =
      (glCopies H B).val * decode G σ A := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single a]
  · simp only [Matrix.mul_apply,glCopies_val_apply,↓reduceIte,decode_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · intro k _ hk
    simp [glCopies_val_apply,hk.symm]
  · simp

lemma decode_right (A : H → Matrix J J L) (B : GL J L) :
    decode G σ (fun y => A y * B.val) =
      decode G σ A * (glCopies H B).val := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single b]
  · simp only [Matrix.mul_apply,glCopies_val_apply,↓reduceIte,decode_apply,
      Finset.mul_sum,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm]
  · intro k _ hk
    simp [glCopies_val_apply,hk]
  · simp

end

section

variable {L : Type} [Field L] (σ : qbar →+* L)

lemma decode_turn (T : GL ι (ZMod n)) (A : H → Matrix J J L) :
    decode G σ A =
      decode (T * G) σ (fun y => A (T.valᵀ *ᵥ y)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [decode_apply,decode_apply]
  refine (Equiv.sum_comp (glLinear (glDual T)⁻¹).toEquiv _).symm.trans ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [weightAt,nut,LinearEquiv.coe_toEquiv,glLinear_apply,glDual_inv_val,
    ← transpose_mulVec_dotProduct,transpose_transpose, mulVec_sub,
    mulVec_mulVec,Units.val_mul]

variable {K : IntermediateField ℚ ℂ} (V : Drive.Vertex K ι) (δ : GK K)

lemma gal_nut (w y : H) :
    barMap δ (nut w (((V.galMod n δ)⁻¹).val *ᵥ y)) =
      nut ((V.dualTate.galMod n δ).val *ᵥ w) y := by
  rw [V.dualTate_galMod]
  change (δ : GQ) _ =
    nut (((modCyc n δ).val • ((V.galMod n δ)⁻¹).valᵀ) *ᵥ w) y
  rw [nut,nut,gal_tateChar,smul_mulVec,smul_dotProduct,
    transpose_mulVec_dotProduct,smul_eq_mul]

lemma decode_gal (A : H → Matrix J J L) :
    decode G (σ.comp (barMap δ)) A =
      decode (V.dualTate.galMod n δ * G) σ
        (fun y => A (((V.galMod n δ)⁻¹).val *ᵥ y)) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [decode_apply,decode_apply]
  refine (Equiv.sum_comp (glLinear (V.galMod n δ)⁻¹).toEquiv _).symm.trans ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [weightAt,LinearEquiv.coe_toEquiv,glLinear_apply,RingHom.comp_apply,gal_nut,
    mulVec_sub,mulVec_mulVec,Units.val_mul]

end


/-! ### Rank errors -/

section

variable {L : Type} [Field L] (σ : qbar →+* L)

def backHalf (A : H → Matrix J J L) : Matrix (H × J) (H × J) L :=
  of fun (a,i) (y,j) => σ (nut (-(G.val *ᵥ a)) y) * A y i j

def foreHalf [DecidableEq J] : Matrix (H × J) (H × J) L :=
  of fun (y,i) (b,j) =>
    if i = j then (Fintype.card H : L)⁻¹ * σ (nut (G.val *ᵥ b) y) else 0

lemma mul_foreHalf [DecidableEq J] [Fintype J]
    (D : Matrix (H × J) (H × J) L) (a : H × J) (b : H × J) :
    (D * foreHalf G σ (J := J)) a b =
      (Fintype.card H : L)⁻¹ *
        ∑ y, σ (nut (G.val *ᵥ b.1) y) * D a (y,b.2) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [foreHalf,of_apply,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,↓reduceIte]
  rw [mul_comm, mul_assoc]

lemma decode_factor [DecidableEq J] [Fintype J]
    (A : H → Matrix J J L) :
    decode G σ A = backHalf G σ A * foreHalf G σ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [decode_apply,mul_foreHalf,Finset.mul_sum]
  simp only [weightAt,sub_eq_add_neg,nut_add,map_mul,mul_assoc,backHalf,of_apply]

lemma rank_decode [Fintype J]
    (A : H → Matrix J J L) {η : ℝ}
    (s : Set H) (hs : (sᶜ.ncard:ℝ) ≤ η * Nat.card H)
    (ha : ∀ y ∈ s, A y = 0) :
    LowRank (η * Fintype.card (H × J)) (decode G σ A) := by
  classical
  rw [decode_factor]
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hs
  refine (rank_of_mask (· ∈ s) hs ?_).mul_right _
  rintro ⟨a,i⟩ ⟨y,j⟩ hy
  simp [backHalf,ha y hy]

end

variable [Fintype J]

lemma near_decode {L : Type} [NormedField L] (σ : qbar →+* L)
    {η e : ℝ} (A B : H → Matrix J J L)
    (hm : Most η fun y => MatSmall e (A y - B y))
    (h : ∀ (D : H → Matrix J J L), (∀ y, MatSmall e (D y)) →
      MatSmall e (decode G σ D)) :
    Near (η * Fintype.card (H × J)) e (decode G σ A) (decode G σ B) := by
  classical
  obtain ⟨s,hs,he⟩ := hm
  let D y := if y ∈ s then B y else A y
  refine Near.of_corrected (C := decode G σ D) ?_ ?_
  · rw [← map_sub]
    refine h _ fun y => ?_
    by_cases hy : y ∈ s
    · simpa [D,hy] using he y hy
    · simpa [D,hy] using (MatSmall.zero (m := J) (n := J) (K := L) (a := e))
  · rw [← map_sub]
    exact rank_decode G σ _ s hs fun y hy => by simp [D,hy]

lemma near_decode_arch
    {η e : ℝ} (A B : H → Matrix J J ℂ)
    (hm : Most η fun y => MatSmall e (A y - B y)) :
    Near (η * Fintype.card (H × J)) e
      (decode G (algebraMap qbar ℂ) A) (decode G (algebraMap qbar ℂ) B) := by
  apply near_decode _ _ _ _ hm
  rintro D h ⟨a,i⟩ ⟨b,j⟩
  rw [decode_apply]
  refine (norm_sum_le_of_le _ (n := fun _ => (Fintype.card H : ℝ)⁻¹ * Real.exp e) ?_).trans ?_
  swap
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_inv_cancel_left₀ (by positivity)]
  · intro y _
    rw [norm_mul,weightAt,norm_mul,nut_norm,mul_one,norm_inv,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (h y i j) (by positivity)

variable {p : ℕ} [Fact p.Prime]

lemma near_decode_p (hp : p.Coprime n) (ρ : qbar →+* ℂ_[p])
    {η e : ℝ} (A B : H → Matrix J J ℂ_[p])
    (hm : Most η fun y => MatSmall e (A y - B y)) :
    Near (η * Fintype.card (H × J)) e (decode G ρ A) (decode G ρ B) := by
  have hcard : ‖(Fintype.card H : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap, norm_one,
      mul_one,Padic.norm_natCast_eq_one_iff,Fintype.card_fun,ZMod.card]
    exact hp.pow_right _
  apply near_decode _ _ _ _ hm
  rintro D h ⟨a,i⟩ ⟨b,j⟩
  rw [decode_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    (fun y _ => ?_)
  rw [norm_mul, weightAt, norm_mul, nut_norm, norm_inv, hcard,inv_one,mul_one,one_mul]
  exact h y i j

lemma p_mul_small {a b : ℝ} {A B : Matrix J J ℂ_[p]} (ha : MatSmall a A)
    (hb : MatSmall b B) : MatSmall (a+b) (A * B) := by
  intro i j
  rw [Matrix.mul_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    (fun k _ => norm_mul_le_exp (ha i k) (hb k j))

/-! ### Clipping and height -/

omit [DecidableEq ι] in
private lemma mul_nut_low {I : Type} [Fintype I] (w y : I → H) (x : I → qbar) :
    affineHeight (fun i => nut (w i) (y i) * x i) ≤ affineHeight x := by
  refine (affineHeight_mul_le (Set.finite_range _) (Set.finite_range _)).trans ?_
  exact add_le_of_nonpos_left ((affineHeight_le_sum _).trans (by simp [nut_height]))

lemma backHalf_height (A : H → Matrix J J qbar) (j : H × J) :
    affineHeight (fun i => backHalf G (RingHom.id qbar) A i j) ≤
      affineHeight (Function.uncurry (A j.1)) :=
  (mul_nut_low (fun i : H × J => -(G.val *ᵥ i.1)) (fun _ => j.1)
    (fun i => A j.1 i.2 j.2)).trans
    (affineHeight_comp_le (Set.finite_range (Function.uncurry (A j.1)))
      (fun i : H × J => (i.2,j.2)))

private lemma inverse_card :
    height (Fintype.card H : qbar)⁻¹ ≤ Real.log (Fintype.card H) := by
  rw [height_inv]
  have h := height_sum_le_joint (Set.finite_range (1 : H → qbar)) Finset.univ
  rw [affineHeight_one,add_zero] at h
  simpa using h

lemma foreHalf_height [DecidableEq J] (D : Matrix (H × J) (H × J) qbar) :
    affineHeight (Function.uncurry (D * foreHalf G (RingHom.id qbar) : Matrix _ _ qbar)) ≤
      2 * Real.log (Fintype.card H) + affineHeight (Function.uncurry D) := by
  rw [two_mul,add_assoc]
  unfold Function.uncurry
  simp only [mul_foreHalf,RingHom.id_apply]
  refine (affineHeight_mul_le (Set.finite_range _) (Set.finite_range _)).trans
    (add_le_add ((affineHeight_const_le _).trans inverse_card) ?_)
  refine (affineHeight_sum_le_joint (Set.finite_range _) _).trans
    (add_le_add (by rw [Finset.card_univ]) ?_)
  exact (mul_nut_low (fun p : ((H × J) × (H × J)) × H => G.val *ᵥ p.1.2.1) Prod.snd
    (fun p => D p.1.1 (p.2,p.1.2.2))).trans
    (affineHeight_comp_le (Set.finite_range (Function.uncurry D))
      (fun p : ((H × J) × (H × J)) × H => (p.1.1,p.2,p.1.2.2)))


/-- Clipped decoder cost per matrix. -/
def clipCost (W J : Type) [Fintype W] [Fintype J] (η h : ℝ) :=
  2 * Real.log (Fintype.card W) +
    100 * (h + Real.log ((Fintype.card (W × J) : ℝ)+1) + 1) / η

def Clipped (η : ℝ) (A : H → Matrix J J qbar)
    (M : Matrix (H × J) (H × J) qbar) : Prop :=
  LowRank (η * Fintype.card (H × J)) (decode G (RingHom.id qbar) A - M)

lemma clip [Gauge.AbsoluteClip.{0,0,0}] {η h : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1)
    (A : H → Matrix J J qbar)
    (ha : ∀ y, affineHeight (Function.uncurry (A y)) ≤ h) :
    ∃ M, Clipped G η A M ∧
      affineHeight (Function.uncurry M) ≤ clipCost H J η h := by
  classical
  obtain ⟨D,hr,hd⟩ := Gauge.AbsoluteClip.columns (backHalf G (RingHom.id qbar) A) hη hη'
    ((affineHeight_nonneg _).trans (ha 0))
    (fun j => (backHalf_height G A j).trans (ha _))
  refine ⟨D * foreHalf G (RingHom.id qbar), ?_,
    (foreHalf_height G D).trans (add_le_add_right hd _)⟩
  rw [Clipped,decode_factor,← Matrix.sub_mul,← neg_sub D]
  exact (LowRank.neg hr).mul_right _

lemma rank_decode_clip {η} {A : H → Matrix J J qbar} {M}
    (hm : Clipped G η A M) {L : Type} [Field L] (σ : qbar →+* L) :
    LowRank (η * Fintype.card (H × J))
      (decode G σ (fun y => (A y).map σ) - M.map σ) := by
  rw [← map_decode,← Matrix.map_sub]
  exact LowRank.map hm _
  exact map_sub _

/-! ### Decoder service -/

variable {K : IntermediateField ℚ ℂ} {ℓ : Nat.Primes}
  (S : Scale ℓ)

/-- Grid budgets for drive. -/
def plan : Setting where
  m := S.level
  d := S.deg
  ref := S.M
  padic := S.s ^ (S.B + 4)
  terminal := (S.s:ℝ) ^ (S.B + 13)
  height := S.M * (S.k:ℝ)^2
  height' := (S.s:ℝ) ^ (S.B + 4) * (S.k:ℝ)^2
  width := band S

structure Margin (ι J : Type) [DecidableEq ι] [Fintype ι] [Fintype J] (η : ℝ) : Prop where
  pos : 0 < η
  lt : η < 1
  ref : -(plan S).ref + 5*(S.deg:ℝ)^2 ≤ -((S.s:ℝ) ^ (S.B - 1))
  padic : -((plan S).padic:ℝ) + 4*(S.deg:ℝ)^2 ≤ -((S.s:ℝ) ^ (S.B + 3))
  terminal : -(plan S).terminal + 5*(S.deg:ℝ)^2 ≤ -((S.s:ℝ) ^ (S.B + 12))
  left : clipCost (Sheet S ι) J η (plan S).height ≤ (S.s:ℝ) ^ (S.B + 1)
  right : clipCost (Sheet S ι) J η (plan S).height' ≤ (S.s:ℝ) ^ (S.B + 10)

omit [Fintype J] in
lemma decode_tone (G : GL ι (ZMod S.N))
    (W : Drive.Vertex K ι) (t : Ticket ι J S.deg) (q : ι → ℤ) :
    decode G (algebraMap qbar ℂ) (tone t W (ivec ℂ q)) =
      primal S G t W q := by
  ext ⟨a,i⟩ ⟨b,j⟩
  unfold tone
  simp only [wave_eq]
  exact decode_shift _ _ _ _ _ _ _ _

open Adapter

variable (X : Pair K p ι) (L R : Drive.Vertex K ι)

/-- Frame at the bridge. -/
def pivot (δ : GK K) : GL ι (ZMod S.N) :=
  reduced X ℓ S.level * X.left.galMod _ δ

variable (ρ : qbar →+* ℂ_[p])

omit [Fintype J] in
lemma pivot_left (hl : X.left = L.dualTate) (δ : GK K)
    (A : Sheet S ι → Matrix J J ℂ_[p]) :
    decode 1 (leftEmb ρ δ) A =
      decode (pivot S X δ) ρ (fun y => A (relabel X L ℓ S.level δ *ᵥ y)) := by
  change decode 1 (ρ.comp (barMap δ)) A = _
  rw [decode_gal _ _ L, mul_one,decode_turn _ _ (reduced X ℓ S.level)]
  simp only [pivot,hl,relabel,mulVec_mulVec]

omit [Fintype J] in
lemma pivot_terminal (hr : X.right = R.dualTate) (δ σ : GK K)
    (A : Sheet S ι → Matrix J J ℂ) :
    decode (pivot S X δ) (rightEmb σ) A =
      decode (X.passMod ℓ S.level δ σ) (algebraMap qbar ℂ)
        (fun y => A (((R.galMod _ σ)⁻¹).val *ᵥ y)) := by
  change decode _ ((algebraMap qbar ℂ).comp (barMap σ)) A = _
  rw [decode_gal _ _ R]
  simp only [Pair.passMod,Pair.pass,map_mul,Drive.Vertex.map_galProj,
    hr,mul_assoc]
  rfl

variable {η : ℝ} (hs : Margin S ι J η)
  (t : Ticket ι J S.deg)
include hs

lemma allowance_add :
    allowance S ι J η + allowance S ι J η ≤ allowance S ι J (3*η) := by
  unfold allowance
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith only [hs.pos]) (by positivity)

lemma ref_of_clip {A : Blocks ι ℓ S.level J} {M : Gate S ι J}
    {q : ι → ℤ}
    (ha : RefBlocks (plan S) X ℓ t η A (ivec ℂ q))
    (hm : Clipped 1 η A M)
    (low : affineHeight (Function.uncurry M) ≤ clipCost (Sheet S ι) J η (plan S).height) :
    GateRef S X t (3*η) M q := by
  refine ⟨low.trans hs.left, ?_⟩
  rw [← decode_tone]
  exact ((near_decode_arch 1 _ _ ha).symm.trans_lowRank
    (rank_decode_clip _ hm _)).symm.mono (allowance_add S hs) hs.ref

lemma terminal_of_clip (hr : X.right = R.dualTate) (δ σ : GK K)
    {A : Blocks ι ℓ S.level J} {M : Gate S ι J}
    (ha : LocalBlocks (plan S) X R ℓ t η σ A)
    (hm : Clipped (pivot S X δ) η A M) :
    GateTerminal S X t (3*η) M δ σ := by
  obtain ⟨a,c,hband,he⟩ := ha
  refine ⟨_,a,c,freq, fun i hi j => ?_, ?_⟩
  · have h : (freq i j).natAbs ≤ band S := Nat.cast_le.mp (hband i hi j)
    exact ⟨Int.natCast_nonneg _,by omega⟩
  · simp only [← decode_tone, ← map_smul, ← map_sum]
    have herr := rank_decode_clip _ hm (rightEmb σ)
    rw [pivot_terminal S X R hr δ σ] at herr
    refine ((near_decode_arch _ _ _ ?_).symm.trans_lowRank herr).symm.mono
      (allowance_add S hs) hs.terminal
    simp only [Finset.sum_apply,Pi.smul_apply]
    exact he


variable [DecidableEq J]
  (hp : p.Coprime ℓ.val)
  (hl : X.left = L.dualTate)
  (B : GL J ℂ_[p])
  (hb : MatSmall ((S.deg:ℝ)^2) B.val)
  (hi : MatSmall ((S.deg:ℝ)^2) (B⁻¹).val)

include hb hi

lemma bridge_small_one {D D' : Matrix J J ℂ_[p]}
    (he : MatSmall (-((plan S).padic:ℝ) + 2*(S.deg:ℝ)^2)
      (B.val * D * (B⁻¹).val - D')) :
    MatSmall (-((S.s:ℝ) ^ (S.B + 3))) (D - (B⁻¹).val * D' * B.val) := by
  have h := p_mul_small (p_mul_small hi he) hb
  rw [mul_sub, sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Units.inv_mul,
    Matrix.one_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one] at h
  refine h.mono (le_trans ?_ hs.padic)
  exact le_of_eq (by ring)

include hp hl

lemma bridge_of_clip (δ : GK K)
    {A A' : Blocks ι ℓ S.level J} {M M' : Gate S ι J}
    (ha : BridgeBlocks ρ (plan S) X L ℓ η B δ A A')
    (hm : Clipped 1 η A M)
    (hm' : Clipped (pivot S X δ) η A' M')
    (low : affineHeight (Function.uncurry M') ≤ clipCost (Sheet S ι) J η (plan S).height') :
    GateBridge S ρ B (3*η) M M' δ := by
  refine ⟨low.trans hs.right, ?_⟩
  have hlerr := rank_decode_clip _ hm (leftEmb ρ δ)
  rw [pivot_left S X L ρ hl] at hlerr
  have hrerr := ((rank_decode_clip _ hm' ρ).mul_left (glCopies _ (B⁻¹)).val).mul_right
    (glCopies _ B).val
  rw [mul_sub,sub_mul,← decode_left,← decode_right] at hrerr
  refine Near.mono (Near.trans_lowRank
    ((near_decode_p _ (hp.pow_right _) ρ _ _ (η := η) ?_).symm.trans_lowRank hlerr).symm hrerr)
    ?_ le_rfl
  · obtain ⟨s,hs',he⟩ := ha
    exact ⟨s,hs',fun y hy => bridge_small_one S hs B hb hi (he y hy)⟩
  · unfold allowance
    exact le_of_eq (by ring)


variable (hr : X.right = R.dualTate)
  [Gauge.AbsoluteClip.{0,0,0}]
  (E : Set (GK K))
  (h : Service ρ (plan S) X L R ℓ η E)
include hr h

/-- Decode block service by clipped Fourier packets. -/
lemma gateService (ht : t.Compatible ρ X.tr.val B) :
    GateService S X ρ t B (3*η) E := by
  intro q hq
  obtain ⟨A,lo,ref,pass⟩ := h t B ht (ivec ℂ q) hq
  obtain ⟨M,hm,low⟩ := clip 1 hs.pos hs.lt.le A lo
  refine ⟨M, ref_of_clip S X hs t ref hm low, fun δ hδ => ?_⟩
  obtain ⟨A',lo',br,te⟩ := pass δ hδ
  obtain ⟨M',hm',low'⟩ := clip (pivot S X δ) hs.pos hs.lt.le A' lo'
  exact ⟨M',bridge_of_clip S X L ρ hs hp hl B hb hi δ br hm hm' low',
    fun σ hσ => terminal_of_clip S X R hs t hr δ σ (te σ hσ) hm'⟩


end OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive

open Adapter Arith PolyAction Filter

/-! ### Parameter choice -/

variable (ℓ : Nat.Primes) (a B L : ℕ)

private def staged (k : ℕ) : Scale ℓ := ⟨a,B,L,k⟩

local notation "S" => staged ℓ a B L


private lemma grow_s : Tendsto (fun k => (S k).s) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt ℓ.property.one_lt

private lemma high_s (C : ℝ) : ∀ᶠ k in atTop, C ≤ ((S k).s:ℝ) :=
  (tendsto_natCast_atTop_atTop.comp (grow_s ℓ a B L)).eventually
    (eventually_ge_atTop C)

private lemma step_up {s C : ℝ} (hs : 1 ≤ s) (hc : C ≤ s)
    {m n : ℕ} (h : m < n) : C * s^m ≤ s^n :=
  (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    ((pow_succ' s m).symm.trans_le (pow_le_pow_right₀ hs h))

private lemma exponential (ha : 0 < a) (C : ℝ) :
    ∀ᶠ k in atTop, 2 * (C * ((S k).s:ℝ)^(B+4))+1 ≤ Real.exp (((S k).s:ℝ)^a) := by
  filter_upwards [((Real.tendsto_exp_div_pow_atTop (B+4)).comp
      (tendsto_natCast_atTop_atTop.comp (grow_s ℓ a B L))).eventually
      (eventually_ge_atTop (2*C+1))] with k hk
  let x := ((S k).s:ℝ)
  have hx : 1 ≤ x := by unfold x; exact_mod_cast (show 1 ≤ (S k).s from (S k).s_pos)
  calc
    _ ≤ (2*C+1)*x^(B+4) := by rw [add_mul,mul_assoc,one_mul]; gcongr; exact one_le_pow₀ hx
    _ ≤ Real.exp x := (le_div_iff₀ (by positivity)).mp hk
    _ ≤ _ := Real.exp_le_exp.mpr (le_self_pow₀ hx ha.ne')

private lemma overhead {C k : ℝ} (hC : 1 ≤ C)
    (hk : 1 ≤ k)
    (h : 9*C + 2*C^2*(L+1 : ℝ) ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    9 * (C*x) + 2 * (C*x) * (C*(k*L+1)) ≤ x*k^2 := by
  calc
    _ ≤ 9 * (C*x) * k + 2 * (C*x) * (C*(k*L+k)) := by
      refine add_le_add (le_mul_of_one_le_right (by positivity) hk) ?_
      gcongr
    _ = x*(k*(9*C+2*C^2*(L+1 : ℝ))) := by ring
    _ ≤ x*k^2 := by rw [sq k]; gcongr

private lemma growth (ha : 0 < a) (hB : 2*a < B) (hL : 0 < L) :
    Growth (fun k => plan (S k)) where
  level :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k hL) tendsto_id
  degree := (tendsto_pow_atTop ha.ne').comp (grow_s ℓ a B L)
  slack C hC := by
    filter_upwards [high_s ℓ a B L C, high_s ℓ a B L (C*C),
      exponential ℓ a B L ha C,
      tendsto_natCast_atTop_atTop.eventually
        (eventually_ge_atTop (9*C+2*C^2*(L+1 : ℝ))),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))]
      with k hc hc' he hk hk'
    have hs := hC.trans hc
    constructor <;>
      simp only [plan, band, Scale.level,Scale.deg,Scale.M,Nat.cast_pow,Nat.cast_mul]
    · exact one_le_pow₀ hs
    · rw [← pow_mul,mul_comm]
      exact pow_le_pow_right₀ hs hB.le
    · exact he
    · exact step_up hs hc (by omega)
    · rw [← mul_assoc]
      exact step_up hs hc' (by omega)
    · exact overhead L hC hk' hk (by positivity)
    · exact overhead L hC hk' hk (by positivity)
    · exact step_up hs hc (by omega)

private lemma loss {s : ℝ} (hs : 6 ≤ s) {m n : ℕ}
    (ha : 2*a < n) (hm : m < n) {c : ℝ} (hc : c ≤ 5) :
    - (s^n) + c*(s^a)^2 ≤ - (s^m) := by
  have h : 1 ≤ s := by linarith
  have he : c*(s^a)^2 ≤ 5*s^(n-1) := by
    rw [← pow_mul]; gcongr; omega
  have hm' : s^m ≤ s^(n-1) := pow_le_pow_right₀ h (by omega)
  linarith only [he,hm',step_up h hs (show n-1 < n by omega)]

variable (ι Y : Type) [DecidableEq ι] [Fintype ι] [Fintype Y]

private lemma card_bound (k : ℕ) (hs : 2 ≤ (S k).s) :
    Fintype.card (Sheet (S k) ι × Mon Y (S k).deg) + 1 ≤
      (S k).s ^ (L*Fintype.card ι + (a+1)*Fintype.card Y + 1) := by
  have h : 1 ≤ (S k).s := (S k).s_pos
  have up (m : ℕ) : (S k).s ^ m + 1 ≤ (S k).s ^ (m+1) := by
    rw [pow_succ]
    exact (Nat.add_le_add_left (one_le_pow₀ h) _).trans
      ((mul_two _).symm.trans_le (Nat.mul_le_mul_left _ hs))
  rw [Fintype.card_prod,card_sheet]
  refine le_trans ?_ (up _)
  rw [pow_add,pow_mul _ (a+1)]
  exact Nat.add_le_add (Nat.mul_le_mul le_rfl ((Mon.card_le _ _).trans
    (Nat.pow_le_pow_left (up _) _))) le_rfl

private lemma clip_bound {W J : Type} [Fintype W] [Fintype J]
    [Nonempty W] [Nonempty J]
    {s D : ℕ} (hs : 1 ≤ s)
    (hc : Fintype.card (W × J) + 1 ≤ s^D)
    {η k : ℝ} (hη : 0 < η) (hk : 1 ≤ k)
    (hd : D ≤ k)
    (hw : (2 + 300/η)*k^2 ≤ s)
    (m : ℕ) (hm : 1 ≤ m) :
    clipCost W J η (s^m*k^2) ≤ (s:ℝ)^(m+1) := by
  let x := (s:ℝ)^m*k^2
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hx : 1 ≤ x := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hs') (one_le_pow₀ hk)
  have hlog : Real.log ((Fintype.card (W × J) : ℝ)+1) ≤ x := calc
    _ ≤ Real.log ((s:ℝ)^D) := Real.log_le_log (by positivity) (by exact_mod_cast hc)
    _ ≤ x := by
      rw [Real.log_pow,mul_comm]
      exact mul_le_mul
        ((Real.log_le_self (by positivity)).trans (le_self_pow₀ hs' (by omega)))
        (hd.trans (le_self_pow₀ hk (by decide))) (by positivity) (by positivity)
  have hlog' : Real.log (Fintype.card W) ≤ x := by
    refine (Real.log_le_log (by positivity) ?_).trans hlog
    rw [Fintype.card_prod]
    exact_mod_cast (Nat.le_mul_of_pos_right _ (Fintype.card_pos (α := J))).trans
      (Nat.le_add_right _ 1)
  rw [clipCost,pow_succ _ m]
  calc
    _ ≤ 2 * x + 100 * (x+x+x) / η := by gcongr
    _ = (s:ℝ)^m * ((2+300/η)*k^2) := by unfold x; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)


private lemma eventual_margin (hB : 2*a < B)
    {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    ∀ᶠ k in atTop, Margin (S k) ι (Mon Y (S k).deg) η := by
  have he := (tendsto_pow_const_div_const_pow_of_one_lt 2
    (show (1:ℝ) < ℓ.val by exact_mod_cast ℓ.2.one_lt)).const_mul (2 + 300/η)
  rw [mul_zero] at he
  filter_upwards [(grow_s ℓ a B L).eventually (eventually_ge_atTop 6),
    eventually_ge_atTop (L*Fintype.card ι + (a+1)*Fintype.card Y + 1),
    he.eventually (ge_mem_nhds zero_lt_one)]
    with k hs hd hk
  have hs' : 6 ≤ ((S k).s:ℝ) := by exact_mod_cast hs
  have hw : (2 + 300/η) * (k:ℝ)^2 ≤ (S k).s := by
    change _ ≤ (1:ℝ) at hk
    rw [← mul_div_assoc, ← Nat.cast_pow ℓ.val] at hk
    exact (div_le_one (by positivity)).mp hk
  have bound := clip_bound (S k).s_pos (card_bound ℓ a B L ι Y k (by omega))
    hη (by exact_mod_cast (show 1 ≤ k by omega)) (Nat.cast_le.mpr hd) hw
  refine ⟨hη,hη',?_,?_,?_,?_,?_⟩ <;> simp only [plan,Scale.M,Scale.deg,Nat.cast_pow]
  · exact loss _ hs' hB (show B-1 < B by omega) le_rfl
  · exact loss _ hs' (show 2*a < B+4 by omega) (show B+3 < B+4 by omega) (by norm_num)
  · exact loss _ hs' (show 2*a < B+13 by omega) (show B+12 < B+13 by omega) le_rfl
  · exact bound B (by omega)
  · exact (bound (B+4) (by omega)).trans (pow_le_pow_right₀ (by linarith)
      (show B+4+1 ≤ B+10 by omega))


/-! ### Pair ready -/

variable {ι}
  {K : IntermediateField ℚ ℂ} [NumberField K]
  {p : ℕ} [Fact p.Prime]
  (ρ : qbar →+* ℂ_[p]) (X : Pair K p ι)
  [AGp.ExpTheory] [PeakGeometry] [Gauge.AbsoluteClip.{0,0,0}]

lemma driveable (hp : p.Coprime ℓ.val) (P Q : Peak K ι) (u : Q.L →+ P.L)
    (hp₁ : P.Adapted) (hp₂ : Q.Adapted)
    (hleft : P.IsLetter X.left) (hright : Q.IsLetter X.right)
    (hu : Uniform ρ P Q X u ℓ) :
    Driveable ρ ℓ (auxPair X) (extract (ι := ι)) weight 1 := by
  obtain ⟨V,hV,hl⟩ := hleft
  obtain ⟨W,hW,hr⟩ := hright
  use cap ι
  filter_upwards [eventually_gt_atTop 0] with a ha
  filter_upwards [eventually_gt_atTop (2*a)] with B hB
  filter_upwards [eventually_ge_atTop (B+16)] with L hL
  use L * Fintype.card ι
  intro Y _ _ v ε hε
  obtain ⟨η,hη,hη'⟩ := exists_between (show 0 < min 1 (ε/3) by positivity)
  rw [lt_min_iff] at hη'
  have hg := growth ℓ a B L ha hB (by omega)
  obtain ⟨E,hE,hs⟩ := service P ρ Q X V W ℓ u hη hp₁ hp₂
    ⟨V,hV,hl⟩ ⟨W,hW,hr⟩ _ hg hη'.1 hV hW hu
  obtain ⟨F,hF,-,_,hFF⟩ := exists_galois_GK_subset' K hE
  refine ⟨F,hF,?_⟩
  have htend := (((tendsto_const_nhds (x := (3:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop.comp (grow_s ℓ a B L))).const_mul
      (Fintype.card ι : ℝ)).const_add (3*η)
  filter_upwards [hs,eventual_margin ℓ a B L ι Y hB hη hη'.1,
    hg.degree.eventually (eventually_fits v ρ),
    htend.eventually (ge_mem_nhds (a := ε) (by linarith))]
    with k hk hm ht hrank
  obtain ⟨t,ht⟩ := ht
  exact works_of_gateService (staged ℓ a B L k) v ht hL hrank F
    (fun σ hσ => hFF ⟨σ,hσ⟩)
    (gateService _ X V W ρ hm t hp hl _ ht.gauge ht.inverse hr E hk ht.compatible)

lemma ready (ha : X.HasAdapter ρ) : X.Ready ρ := by
  obtain ⟨P,Q,u,hp₁,hp₂,hleft,hright,h⟩ := ha
  have pp : p.Prime := Fact.out
  filter_upwards [h,eventually_cofinite_ne (⟨p,pp⟩ : Nat.Primes)] with ℓ hu hne
  have hp : p.Coprime ℓ.val :=
    (Nat.coprime_primes pp ℓ.2).mpr fun e => hne (Subtype.ext e.symm)
  refine ⟨_,inferInstance,inferInstance,auxPair X,extract,weight,1,projects X,?_,
    driveable ℓ ρ X hp P Q u hp₁ hp₂ hleft hright hu⟩
  rintro (i|i) <;> simp [weight]

end OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive

namespace OAI.NumberTheory.Transcendence.Exponential.Transport

theorem AdapterReady.assemblyStep
    [AGp.ExpTheory] [PeakGeometry] [Arith.Gauge.AbsoluteClip.{0,0,0}] :
    AdapterReady := by
  intro K _ p _ ι _ _ X ρ ha
  exact PeakDrive.ready ρ X ha

end OAI.NumberTheory.Transcendence.Exponential.Transport
