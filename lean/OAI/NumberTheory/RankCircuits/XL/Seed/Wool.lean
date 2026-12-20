module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Dab
public import OAI.NumberTheory.RankCircuits.XL.Seed.Salve
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

import OAI.NumberTheory.RankCircuits.XL.Seed.Tag

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North NumberField
open scoped ComplexConjugate

/-! At split primes, local residues and a norm twist. -/

variable {K : Type} [Field K] [NumberField K] (p : Nat.Primes)

def Thread (x : K) (f : Emb K → ZMod p) : Prop :=
  ∀ a, ‖Neck.here p a x‖ ≤ 1 ∧
    small p (Neck.here p a x) = algebraMap _ _ (f a)

namespace Thread
variable {p} {x : K} {f : Emb K → ZMod p}


private lemma near_one (a : Emb K) {y} (h : (post p a).Halo 1 (x-y)) :
    ‖Neck.here p a x - Neck.here p a y‖ < 1 := by
  rw [← map_sub]
  rw [post_halo,zpow_one] at h
  exact h.trans_lt (post p a).digit_lt

lemma stitch (h : ∀ a, (post p a).Halo 1 (x-(f a).val)) : Thread p x f := by
  intro a
  have lt := near_one a (h a)
  rw [map_natCast] at lt
  rw [small_of_close _ lt,small_natCast, ← map_natCast (algebraMap (ZMod p) (kL p)),
    ZMod.natCast_zmod_val]
  refine ⟨?_,rfl⟩
  nth_rw 1 [← sub_add_cancel (Neck.here p a x) ((f a).val : QL p)]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le lt.le ?_)
  simpa only [map_natCast] using bound_intQL p ((f a).val : ℤ_[p])

lemma separate (h : Thread p x f) {y g} (k : Thread p y g)
    (c : ∀ a, (post p a).Halo 1 (x-y)) : f = g :=
  funext fun a ↦ (algebraMap _ (kL p)).injective
    ((h a).2.symm.trans ((small_of_close _ (near_one a (c a))).trans (k a).2))

lemma at_iff (h : Thread p x f) (a) : (post p a).At 0 x ↔ f a ≠ 0 := by
  rw [← map_ne_zero_iff (algebraMap _ (kL p)) (algebraMap (ZMod p) (kL p)).injective,
    ← (h a).2,small_ne_zero]
  rcases eq_or_ne x 0 with rfl|nx
  · simp [V.At]
  rw [V.At, and_iff_right nx, post_unit p a nx]; rfl

private lemma reflect {z : ℚ} {u : ZMod p}
    (e : small p z = algebraMap _ _ u) (nz : u ≠ 0) :
    lacquer p z = u := by
  have a : ‖(z : ℚ_[p])‖ = 1 := by
    rw [← norm_ratQL,map_ratCast,← small_ne_zero,e]
    exact (isUnit_iff_ne_zero.mpr nz |>.map _).ne_zero
  let b : ℤ_[p] := ⟨z,a.le⟩
  rw [lacquer_residue b rfl a]
  apply (algebraMap _ (kL p)).injective
  rw [← small_int,IsScalarTower.algebraMap_eq _ ℚ_[p] _,RingHom.comp_apply,
    show algebraMap _ ℚ_[p] b = z from rfl,map_ratCast,e]

lemma norm [IsTotallyComplex K] (h : Thread p x f) (unit : ∀ a, f a ≠ 0) :
    lacquer p (divisor x).norm = ∏ a, f a := by
  let a : Emb K := Classical.ofNonempty
  have n := ((h.at_iff a).mpr (unit a)).1
  let z : Kˣ := Units.mk0 x n
  change lacquer p (divisor (z : K)).norm = _
  rw [D.norm_divisor,abs_of_nonneg (norm_nn _)]
  apply reflect _ (Finset.prod_ne_zero_iff.mpr (fun a _ ↦ unit a))
  have inqb : ((Algebra.norm ℚ x : ℚ) : QB) = ∏ a : Emb K, a x :=
    norm_QB x
  let g (b) := OL.mk _ (h b).1
  have eq : ((Algebra.norm ℚ (z : K) : ℚ) : QL p) =
      algebraMap _ _ (∏ b, g b) := by
    rw [map_prod,← map_ratCast (via p),show (z:K) = x from rfl,inqb,map_prod]
    simp only [g,OL.coe_mk]; rfl
  rw [eq,small_coe,map_prod,map_prod]
  exact Finset.prod_congr rfl (fun b _ ↦ ((small_of_bound p (h b).1).symm.trans (h b).2))

lemma buzz {y : 𝓞 K} (h : Thread p (y:K) f) :
    buzz ((y : K)/p) = ∏ a, ZMod.stdAddChar (f a) := by
  obtain ⟨n,e,w⟩ := spot_trace p y
  have z : (n : ZMod p) = ∑ a, f a := by
    apply (algebraMap _ (kL p)).injective
    rw [map_intCast,w,map_sum]
    exact Finset.sum_congr rfl (fun a _ ↦ by rw [Neck.spot_eq,(h a).2])
  have sum (s : Finset (Emb K)) :
      ∏ a ∈ s, ZMod.stdAddChar (f a) = ZMod.stdAddChar (∑ a ∈ s, f a) := by
    induction s using Finset.induction_on <;> simp_all [AddChar.map_add_eq_mul]
  rw [sum,← z,ZMod.stdAddChar_coe,Seed.buzz,
    show (y : K)/p = (p:ℚ)⁻¹ • (y:K) by simp [Algebra.smul_def]; ring,
    map_smul,← e,smul_eq_mul]
  push_cast; ring_nf

end Thread

/-- Complete splitting. -/
structure Flat (K : Type) [Field K] [NumberField K] (p : Nat.Primes) : Prop where
  e (a : Emb K) : (post p a).e = 1
  inj : Function.Injective (post (K := K) p)

lemma Flat.weave {p : Nat.Primes} (h : Flat K p) (f : Emb K → ZMod p) :
    ∃ x : 𝓞 K, Thread p (x:K) f ∧ ∀ a, (post p a).Halo 1 ((x:K) - (f a).val) := by
  let up := Function.invFun (post (K := K) p)
  obtain ⟨x,c,l⟩ := approximate (0 : D K) (above K p)
    (fun v ↦ (f (up v)).val) (fun _ ↦ 1)
  have ok : Thread p (x:K) f := Thread.stitch (fun a ↦ by
    have t := c (post p a) (by simp)
    rwa [show up (post p a) = a from Function.leftInverse_invFun h.inj _] at t)
  obtain ⟨y,eq⟩ : ∃ y : 𝓞 K, (y:K) = x := by
    apply lat_zero.mp
    apply V.lat.mpr
    intro v
    by_cases m : v ∈ above K p
    · obtain ⟨a,rfl⟩ := send (mem_above.mp m)
      rw [Finsupp.coe_zero,Pi.zero_apply,post_halo,zpow_zero]
      exact (ok a).1
    · exact fun _ ↦ l v m
  refine ⟨y,eq.symm ▸ ok,fun a ↦ ?_⟩
  rw [eq]
  have t := c (post p a) (by simp)
  rwa [show up (post p a) = a from Function.leftInverse_invFun h.inj _] at t

def matP (K : Type) [Field K] (p : Nat.Primes) [NumberField K] : D K := divisor (p:K)

lemma p_nn : 0 ≤ matP K p := by simpa [matP] using divisor_int (p:𝓞 K)

lemma p_bad : (matP K p).bad = above K p := by
  ext v
  rw [D.mem_bad,mem_above]
  have n : ((p:𝓞 K) : K) ≠ 0 := by push_cast; exact Nat.cast_ne_zero.mpr p.prop.ne_zero
  rw [← Nat.Primes.coe_nat_inj]
  simpa [V.ord,matP,v.mem_asIdeal_natCast,(Nat.dvd_prime p.prop),v.p.prop.ne_one] using!
    (v.mem_iff n).symm

namespace Flat
variable {p}
lemma p_post (h : Flat K p) (a : Emb K) : matP K p (post p a) = 1 := by
  rw [matP,post_order,h.e]; rfl
end Flat

lemma tight_P {p : Nat.Primes} {x : K} {f} (t : Thread p x f) :
    Tight (matP K p).bad 0 x ↔ ∀ a, f a ≠ 0 := by
  rw [p_bad]
  refine ⟨fun d a ↦ (t.at_iff _).mp (d _ (by simp)), fun d v m ↦ ?_⟩
  obtain ⟨a,rfl⟩ := send (mem_above.mp m)
  exact (t.at_iff _).mpr (d a)

variable {p}

def hueTwist (χ : DirichletCharacter ℂ p) : Tint K where
  toFun I := .ofMul ⟨χ (lacquer p I.norm), by
    change _ ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere,dist_zero_right]
    exact (char_spark χ (isUnit_iff_ne_zero.mpr (lacquer_ne I.norm_pos.ne'))).norm⟩
  map_zero' := by
    apply glow_injective
    change χ _ = 1; simp
  map_add' I J := by
    apply glow_injective; rw [glow_add]
    exact show χ (lacquer p (I+J).norm) = χ (lacquer p I.norm) * χ (lacquer p J.norm) from
      by rw [D.norm_add,map_mul,map_mul]

lemma glow_hue (χ : DirichletCharacter ℂ p) (I : D K) :
    glow (hueTwist χ I) = χ (lacquer p I.norm) := rfl

namespace Flat
variable [IsTotallyComplex K]

lemma hue_primary (h : Flat K p) (χ : DirichletCharacter ℂ p) (ne : χ ≠ 1) :
    Primary (matP K p) (hueTwist χ) where
  nn := p_nn p
  respects x close := by
    have t : Thread p (x:K) (fun _ ↦ 1) := Thread.stitch (fun a ↦ by
      have c := close (post p a) (by simp [p_bad])
      simpa only [h.p_post,ZMod.val_one,Nat.cast_one] using c)
    apply glow_injective
    rw [glow_hue,t.norm (fun _ ↦ one_ne_zero)]
    simp
  witness v m := by
    obtain ⟨z,n,bad⟩ : ∃ z, z ≠ 0 ∧ χ z ≠ 1 := by
      by_contra! c
      refine ne (DFunLike.ext _ _ fun z ↦ ?_)
      by_cases u : IsUnit z
      · rw [c _ u.ne_zero]; rw [MulChar.one_apply u]
      rw [MulChar.map_nonunit _ u,MulChar.map_nonunit _ u]
    rw [p_bad,mem_above] at m
    obtain ⟨b,rfl⟩ := send m
    obtain ⟨x,t,c⟩ := h.weave (fun a ↦ if b = a then z else 1)
    have un (a : Emb K) : (if b = a then z else 1) ≠ 0 := by split <;> simp [n]
    have d := (tight_P t).mpr un
    refine ⟨Units.mk0 x ((t.at_iff b).mpr (un b)).1, ?_, by simpa using d.away, ?_⟩
    · intro w hw
      have q := D.bad_mono (sub_le_self _ (post p b).atom_nn) hw
      rw [p_bad,mem_above] at q
      obtain ⟨a,rfl⟩ := send q
      rw [D.mem_bad,Finsupp.sub_apply,h.p_post,V.atom_apply] at hw
      have na : post p b ≠ post p a := by intro e; simp [e] at hw
      rw [Finsupp.sub_apply,h.p_post,V.atom_apply,ite_eq_right na,sub_zero,Units.val_mk0]
      simpa only [ite_eq_right (ne_of_apply_ne _ na),ZMod.val_one,Nat.cast_one] using c a
    · rw [Units.val_mk0,ne_eq, ← glow_eq_one, glow_hue,t.norm un]
      simpa using bad

def dye (h : Flat K p) (χ : DirichletCharacter ℂ p) (ne : χ ≠ 1) : Hecke K :=
  ⟨_,_,h.hue_primary χ ne⟩

lemma dye_paint (h : Flat K p) (χ : DirichletCharacter ℂ p) (ne : χ ≠ 1)
    {x : K} {f} (t : Thread p x f) :
    (h.dye χ ne).paint (-matP K p) (x/p) = ∏ a, χ (f a) := by
  have nz : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  have tight : Tight (h.dye χ ne).F.bad (matP K p) (p:K) := fun _ _ ↦ ⟨nz,rfl⟩
  have at_p : (h.dye χ ne).paint (matP K p) (p:K) = 1 := by
    rw [Hecke.paint,ite_eq_left tight,matP,sub_self,map_zero,glow_zero]
  rw [← one_mul ((h.dye χ ne).paint _ _), ← at_p,← Hecke.paint_mul _ tight,
    add_neg_cancel,mul_div_cancel₀ _ nz]
  simp only [Hecke.paint,dye,sub_zero]
  rw [tight_P t]
  split
  next unit => rw [glow_hue,t.norm unit,map_prod]
  next z =>
    push Not at z
    obtain ⟨a,e⟩ := z
    exact (Finset.prod_eq_zero (Finset.mem_univ a) (by
      rw [e,MulChar.map_nonunit _ not_isUnit_zero])).symm

end Flat

lemma p_norm : (matP K p).norm = (p:ℚ)^deg K := by
  let x := Units.mk0 (p:K) (Nat.cast_ne_zero.mpr p.prop.ne_zero)
  change (divisor (x:K)).norm = _
  rw [D.norm_divisor,show (x:K) = p from rfl,Algebra.norm_natCast,abs_of_nonneg (by positivity)]
