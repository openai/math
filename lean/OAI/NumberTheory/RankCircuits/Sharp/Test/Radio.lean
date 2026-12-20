module

public import OAI.NumberTheory.RankCircuits.W.Tag
public import OAI.NumberTheory.RankCircuits.Sharp.Tripods
public import OAI.NumberTheory.RankCircuits.Sharp.Test.Widen
import OAI.LinearAlgebra.TensorProduct.Induction

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum NumberField
open scoped TensorProduct

/-- Receiver over the code field K. -/
structure Radio (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (S : Scene) (p : Nat.Primes) (α : Type) [Finite α] where
  T : Tripods S
  w : World S p α
  pos : w.Forward

namespace Radio

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Scene} {p : Nat.Primes} {α : Type} [Finite α]
  (u : Radio K S p α)

abbrev A := W p u.w.M.A
abbrev B := Over K u.A
abbrev Q := K ⊗[ℤ] u.A

def spectrum : Action S K u.Q :=
  Widen.action K u.w.M.wact

def inc : u.B →+* u.Q :=
  Over.lift Algebra.TensorProduct.includeRight.toRingHom
    ((algebraMap K u.Q).comp (algebraMap (𝓞 K) K))

lemma inc_tmul (a : u.A) (b : 𝓞 K) :
    u.inc (a ⊗ₜ b) = (b : K) ⊗ₜ a := by
  rw [inc,Over.lift_tmul]
  change (1 ⊗ₜ a) * ((b:K) ⊗ₜ 1) = _
  simp

lemma inc_ofR (b : 𝓞 K) :
    u.inc (Over.ofR _ b) = algebraMap K u.Q (b : K) := by
  rw [Over.ofR_apply,u.inc_tmul]; rfl

lemma spectrum_inc (F : Frame S) (U : Set F.M) (x : u.B) :
    u.spectrum.e F U (u.inc x) = u.inc (u.w.M.oe F U x) := by
  induction x using TensorProduct.inductionWithZero with
  | tmul => rw [inc_tmul, spectrum, Widen.tmul, Model.oe_tmul, inc_tmul]
  | _ => simp_all

lemma atColor_zero (v : K →+* u.w.M.A) (j : ℤ) {x : u.B} (h : u.inc x = 0) (σ : Gal(K/ℚ)) :
    Over.atColor (W.ghost j) v σ x = 0 := by
  let f : u.Q →ₐ[ℤ] u.w.M.A :=
    Algebra.TensorProduct.lift (v.comp σ.toAlgHom.toRingHom).toIntAlgHom
      (W.ghost j).toIntAlgHom (fun _ _ => Commute.all ..)
  have e (y : u.B) : Over.atColor (W.ghost j) v σ y = f (u.inc y) := by
    induction y using TensorProduct.inductionWithZero with
    | zero => simp
    | add _ _ ha hb => rw [map_add,map_add,map_add,ha,hb]
    | tmul => rw [Over.atColor_tmul,inc_tmul,mul_comm]; simp [f]
  rw [e,h,map_zero]

lemma inc_inj : Function.Injective u.inc := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let v := (algebraMap (Cp p) u.w.M.A).comp (Classical.ofNonempty : FinEmb K p)
  exact Over.ext (RingOfIntegers.basis K) fun i =>
    W.ext fun j => by
      rw [map_zero,map_zero]
      exact Over.coord_zero_of_colors _ v x (u.atColor_zero v j hx) i

def rational (I : Ideal u.B) : AddSubgroup u.Q where
  carrier := {x | ∃ n : ℕ, 0 < n ∧ ∃ y ∈ I, n • x = u.inc y}
  zero_mem' := ⟨1, one_pos, 0, I.zero_mem, by simp⟩
  neg_mem' := by
    rintro _ ⟨n,h,y,hy,e⟩
    exact ⟨n,h,-y,I.neg_mem hy,by rw [smul_neg,e,map_neg]⟩
  add_mem' := by
    rintro _ _ ⟨n,h,y,hy,e⟩ ⟨m,g,z,hz,f⟩
    exact ⟨m*n,mul_pos g h,m • y + n • z,I.add_mem (I.toAddSubgroup.nsmul_mem hy _)
      (I.toAddSubgroup.nsmul_mem hz _), by
        rw [map_add,map_nsmul,map_nsmul,← e, ← f,smul_add,← mul_smul,← mul_smul,mul_comm n m]⟩

lemma rational_full (x : u.Q) : x ∈ u.rational ⊤ := by
  induction x using TensorProduct.inductionWithZero with
  | zero => exact zero_mem _
  | add _ _ ha hb => exact add_mem ha hb
  | tmul b a =>
    have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    have hb : IsAlgebraic ℤ b :=
      IsAlgebraic.restrictScalars ℤ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) b)
    obtain ⟨n,t,h,e⟩ := hb.exists_nsmul_eq (𝓞 K)
    exact ⟨n,Nat.pos_of_ne_zero h,a ⊗ₜ t,Submodule.mem_top,
      by rw [inc_tmul, TensorProduct.smul_tmul',e]⟩

lemma rational_product {I J H : Ideal u.B} (h : I * J ≤ H)
    {x y : u.Q} (hx : x ∈ u.rational I) (hy : y ∈ u.rational J) :
    x * y ∈ u.rational H := by
  obtain ⟨n,hn,a,ha,e⟩ := hx
  obtain ⟨m,hm,b,hb,f⟩ := hy
  exact ⟨n*m, mul_pos hn hm, a*b, h (Ideal.mul_mem_mul ha hb),
    by rw [map_mul, ← e, ← f, smul_mul_assoc, mul_smul_comm, ← mul_smul]⟩

lemma rational_inc {I : Ideal u.B}
    (h : ∀ n : ℕ, 0 < n → ∀ y : u.B, n • y ∈ I → y ∈ I) (x : u.B) :
    u.inc x ∈ u.rational I ↔ x ∈ I := by
  refine ⟨?_, fun hx => ⟨1,one_pos,x,hx,one_smul ..⟩⟩
  rintro ⟨n,hn,y,hy,e⟩
  rw [← map_nsmul] at e
  exact h n hn x ((u.inc_inj e).symm ▸ hy)

end Radio

end OAI.NumberTheory.RankCircuits.Sharp
