module
import Mathlib.RingTheory.Flat.Basic
public import OAI.NumberTheory.Langlands.Satake.Cusp
public import OAI.NumberTheory.Langlands.Satake.Delta
public import OAI.NumberTheory.Langlands.SmRep.HasSatake.Smooth
public import OAI.NumberTheory.Langlands.BZ.SphericalTheory
import OAI.NumberTheory.Langlands.BZ.ParabolicBasic
import OAI.NumberTheory.Langlands.ParabolicLemmas
import OAI.NumberTheory.Langlands.FiniteRS.Cone

/-!
# Borel functionals and Satake eigenvalues

A Borel functional injective on the fixed space implies the Satake
eigenvalue formula. The property is preserved by subobjects and
normalized parabolic induction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Satake
open BZ MGL Finset
open scoped TensorProduct

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n a b : ℕ}

abbrev packet (x : Fin n → LocalChar K) : Multiset ℂ :=
  univ.val.map (fun i => x i (uniformizer K))

def eigenweight (x : Fin n → LocalChar K) (d : Fin n → Kˣ) : ℂ :=
  √(borelDelta d) * ∏ i, (x i (d i) : ℂ)

def Reads (π : SmRep (MGL n K)) (A : Multiset ℂ) : Prop :=
  ∃ x : Fin n → LocalChar K, packet x = A ∧ ∃ L : π →ₗ[ℂ] ℂ,
    Function.Injective (L.domRestrict (π.fixed (maxK n K))) ∧
    (∀ u ∈ unip n K, ∀ v, L (π.ρ u v) = L v) ∧
    ∀ d v, L (π.ρ (diag d) v) = eigenweight x d * L v

variable {π σ : SmRep (MGL n K)} {A : Multiset ℂ}


lemma Reads.pull (h : Reads π A) (f : σ.Hom π) (hf : Function.Injective f) :
    Reads σ A := by
  obtain ⟨x,e,L,i,u,d⟩ := h
  refine ⟨x,e,L.comp f.toLinearMap, ?_, fun g hg v => ?_, fun g v => ?_⟩
  · exact fun v w h => Subtype.ext (hf (Subtype.ext_iff.mp
      (i (a₁:=⟨_,f.mem_fixed v.2⟩) (a₂:=⟨_,f.mem_fixed w.2⟩) h)))
  · change L (f _) = _
    rw [f.comm,u g hg]; rfl
  · change L (f _) = _
    rw [f.comm,d]; rfl

lemma Reads.dimension (h : Reads π A) (hs : π.Spherical) :
    Module.finrank ℂ (π.fixed (maxK n K)) = 1 := by
  obtain ⟨_,_,L,i,-⟩ := h
  obtain ⟨v,hv,v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs
  let f := L.domRestrict (π.fixed (maxK n K))
  have : f ⟨v,hv⟩ ≠ 0 := (map_ne_zero_iff f i).mpr fun e => v0 (Subtype.ext_iff.mp e)
  have sur (z : ℂ) : ∃ x, f x = z := ⟨(z / f ⟨v,hv⟩) • ⟨v,hv⟩,
    by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ this]⟩
  simpa using (LinearEquiv.ofBijective f ⟨i,sur⟩).finrank_eq

lemma packet_esymm (x : Fin n → LocalChar K) (r : ℕ) :
    (packet x).esymm r = ∑ J ∈ subsets n r, ∏ i ∈ J, (x i (uniformizer K) : ℂ) := by
  rw [packet, Multiset.esymm, Multiset.powersetCard_map, ← map_val_val_powersetCard,
    Multiset.map_map, Multiset.map_map]
  rfl


lemma Reads.hasSatake (h : Reads π A) : π.HasSatake A := by
  obtain ⟨x,rfl,L,i,u,d⟩ := h
  refine ⟨by simp [packet],fun r _ v hv => ?_⟩
  apply Subtype.ext_iff.mp (i (a₁:=⟨_,hecke_fixed hv r⟩)
    (a₂:=⟨_,Submodule.smul_mem _ _ hv⟩) _)
  change L (∑ _ : Cell n K r, _) = L ((_ : ℂ) • _)
  rw [map_smul, smul_eq_mul,map_sum]
  have right : RightK (fun g => L (π.ρ g v)) := by
    intro g k hk; simp [Module.End.mul_apply,hv k hk]
  change hecke r (fun g => L (π.ρ g v)) = _
  rw [right.hecke_eval r (fun J => eigenweight x (stepDiag K J) * L v) (by
    intro p
    rw [triangular,map_mul,Module.End.mul_apply, u _ (echU_mem_unip p), step,d]),
    eigen, packet_esymm,mul_sum,sum_mul]
  refine sum_congr rfl fun J hJ => ?_
  have ep : ∏ i, (x i (stepDiag K J i) : ℂ) = ∏ i ∈ J, (x i (uniformizer K) : ℂ) := by
    simp [stepDiag,apply_ite]
  rw [eigenweight,ep,nsmul_eq_mul,Nat.cast_pow, ← mul_assoc, ← mul_assoc,
    ← mem_subsets.mp hJ]
  have e := congrArg Complex.ofReal (sqrt_borelDelta_step (K:=K) J)
  rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_natCast] at e
  rw [e]


lemma packet_cat (h : a+b=n) (x : Fin a → LocalChar K) (y : Fin b → LocalChar K) :
    packet (cat h x y) = packet x + packet y := by
  have e {m : ℕ} (v : Fin m → LocalChar K) :
      packet v = ∑ i, ({(v i (uniformizer K):ℂ)} : Multiset ℂ) := by
    unfold packet
    generalize (univ : Finset (Fin m)) = s
    induction s using Finset.induction_on with
    | empty => simp
    | insert _ _ ne ih => simp [ne,← ih]
  simp [e,cat_sum h]

omit [IsUltrametricDist K] in
private lemma normPow_sqrt (z : Kˣ) (n : ℕ) :
    (LocalChar.normPow K (n/2) z : ℂ) = √(uvol z ^ n) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (uvol_pos z).le,
    Real.rpow_def_of_pos (uvol_pos z), Complex.ofReal_exp, mul_one_div, uvol_eq_modulus,
    LocalChar.coe_normPow, mul_comm ((n:ℂ)/2)]
  push_cast; rfl

omit [IsUltrametricDist K] in
lemma eigenweight_cat (h : a+b=n) (x : Fin a → LocalChar K) (y : Fin b → LocalChar K)
    (v : Fin a → Kˣ) (w : Fin b → Kˣ) :
    eigenweight (cat h x y) (cat h v w) =
      (deltaHalf (diag v,diag w) : ℂ) * (eigenweight x v * eigenweight y w) := by
  unfold eigenweight
  rw [borelDelta_cat, cat_prod h, ← map_prod, ← map_prod]

  rw [Real.sqrt_mul' _ (borelDelta_pos w).le, Real.sqrt_mul (borelDelta_pos v).le,
    Real.sqrt_div (pow_nonneg (uvol_pos _).le _),deltaHalf_apply,neg_div,LocalChar.normPow_neg]
  simp only [cat_left,cat_right,det_diag,ContinuousMonoidHom.inv_apply,
    Units.val_mul,Units.val_inv_eq_inv_val,normPow_sqrt,Complex.ofReal_mul,Complex.ofReal_div]
  ring

open TensorProduct

lemma Reads.product [SphericalTheory K]
    {π : SmRep (MGL a K)} {τ : SmRep (MGL b K)} {B : Multiset ℂ}
    (p : Reads π A) (s : Reads τ B) (h : a+b=n) : Reads (prodAt h π τ) (A+B) := by
  obtain ⟨x,rfl,L,i,u,d⟩ := p
  obtain ⟨y,rfl,M,j,w,e⟩ := s
  let T := (TensorProduct.lid ℂ ℂ).toLinearMap.comp (TensorProduct.map L M)
  have t v z : T (v ⊗ₜ z) = L v * M z := by simp [T]
  refine ⟨_,packet_cat h x y,T.comp (prodEval h π τ 1),?_,?_,?_⟩
  · obtain ⟨g,hg⟩ := fixed_prodAt h π τ
    intro v z he
    change T (prodEval _ _ _ _ v.val) = T (prodEval _ _ _ _ z.val) at he
    rw [hg,hg] at he
    replace he := (TensorProduct.lid ℂ ℂ).injective he
    rw [TensorProduct.map_map, TensorProduct.map_map] at he
    exact g.injective (TensorProduct.map_injective_of_flat_flat _ _ i j he)

  · intro g hg v
    let s := Blocks.bin a b h
    let k : s.parabolic K := ⟨g,s.borel_le_parabolic (unip_le_borel hg)⟩
    let m := proj₂ a b h k
    have h := (s.mem_unip_iff_proj k).mp hg
    have h₁ : m.1 ∈ unip a K := h false
    have h₂ : m.2 ∈ unip b K := h true
    have hd : (deltaHalf m : ℂ) = 1 := by
      simp [deltaHalf_apply,det_of_mem_unip h₁,det_of_mem_unip h₂]
    simp only [LinearMap.comp_apply,prodEval_ρ]
    rw [one_mul, show g = k.val * 1 from (mul_one _).symm, prodEval_mul, hd, one_smul]
    generalize prodEval _ _ _ _ v = p
    induction p using TensorProduct.inductionOn with
    | add _ _ i j => rw [map_add,map_add,map_add,i,j]
    | tmul => rw [SmRep.outer_ρ_tmul,t,t,u _ h₁,w _ h₂]
  · intro g v
    obtain ⟨p,s,rfl⟩ := cat_surj h g
    simp only [LinearMap.comp_apply,prodEval_ρ,eigenweight_cat,FiniteRS.diag_cat]
    rw [one_mul, ← mul_one (block₂ a b h _), prodEval_block,map_smul,smul_eq_mul,mul_assoc]
    congr 1
    generalize prodEval _ _ _ _ v = z
    induction z using TensorProduct.inductionOn with
    | add _ _ i j => rw [map_add,map_add,map_add,i,j,mul_add]
    | tmul => rw [SmRep.outer_ρ_tmul,t,t,d,e,mul_mul_mul_comm]

end OAI.NumberTheory.Langlands.Satake
