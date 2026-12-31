module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Fount
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.MildPoly
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Slight.MildPair
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Nozzle.NozzleLift

/-! # Tracking a sheet of the nozzle -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Filter _root_.CategoryTheory Wall AG

variable {G : Ground} {F : FieldOver G}
  {ι σ : Type} {l : Filter ι} {C : ι → Fount F}
  {L : Type} [CommRing L] [Algebra G.k L]
  {A : G.Alg} {v : σ → A}

structure Mist (s : Set L) (l : Filter ι) (ψ : L →ₐ[G.k] (∀ i, (C i).B)) : Prop where
  mild (a) : Mild l (ψ a)
  inv (d) : d ∈ s → ∃ y, Mild l y ∧ ψ d * y = 1

namespace Nozzle
variable (N : Nozzle v) (x : A →ₐ[G.k] L)

open Polynomial

variable {ψ : L →ₐ[G.k] (∀ i, (C i).B)} {s : Set L}

/-- Element has a gap bound defined using the denominators s. -/
def Guard (s : Set L) (b : N.box) : Prop :=
  let φ := x.comp (N.map.comp N.g)
  ∃ (p : Polynomial (MvPolynomial σ G.k)) (d : L) (m : ℕ) (q : L[X]),
    p.Monic ∧ eval₂ N.g.toRingHom b p = 0 ∧ d ∈ s ∧
      p.map φ.toRingHom = (X-Polynomial.C (x (N.map b)))^m * (Polynomial.C d + (X-Polynomial.C (x (N.map b)))*q)


def Shield (s : Set L) : Prop :=
  letI := N.g.toRingHom.toAlgebra
  Submodule.span (MvPolynomial σ G.k) {b | N.Guard x s b} = ⊤

lemma shield [Nontrivial L] :
    ∃ s : Set L, s.Finite ∧ 0 ∉ s ∧ N.Shield x s := by
  let := N.g.toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial σ G.k) N.box := N.finite
  obtain ⟨t,ht⟩ := this.fg_top
  have key (b) : ∃ d : L, d ≠ 0 ∧ ∀ s, d ∈ s → N.Guard x s b := by
    obtain ⟨p,hp,e⟩ := (Algebra.IsIntegral.isIntegral (R := MvPolynomial σ G.k) (A := N.box) b)
    obtain ⟨_,m,q,n,k⟩ := gap_cert
      (hp.map (x.comp (N.map.comp N.g)).toRingHom).ne_zero (x (N.map b))
    exact ⟨_,n,fun _ h => ⟨p,_,m,q,hp,e,h,k⟩⟩
  choose d n h using key
  refine ⟨_,t.finite_toSet.image d,by rintro ⟨a,-,e⟩; exact n a e,?_⟩
  unfold Shield
  apply top_unique
  rw [←ht]
  exact Submodule.span_mono (fun b hb => h b _ (Set.mem_image_of_mem _ hb))
lemma track (shield : N.Shield x s) (mist : Mist s l ψ)
    (y : N.box →ₐ[G.k] (∀ i, (C i).B))
    (proj : ∀ u, Slight l (y (N.g (MvPolynomial.X u)) - ψ (x (v u))))
    (center : ∀ b, Slight l (fun i => (C i).ev ((y b - ψ (x (N.map b))) i)))
    (b) : Slight l (y b - ψ (x (N.map b))) := by
  let φ := x.comp (N.map.comp N.g)
  let f := y.toRingHom.comp N.g.toRingHom
  let g := ψ.toRingHom.comp φ.toRingHom
  have base (a) : Slight l (f a - g a) := by
    apply Slight.mv_poly _ _ (fun _ => mist.mild _)
    · intro a
      change y (N.g (algebraMap _ _ a)) = ψ (φ (algebraMap _ _ a))
      simp
    · intro u
      change Slight l (_ - ψ (x (N.map (N.g _))))
      rw [N.over,MvPolynomial.aeval_X]
      exact proj _
  let := N.g.toRingHom.toAlgebra
  refine Slight.span (A := MvPolynomial σ G.k) y.toRingHom
    (ψ.comp (x.comp N.map)).toRingHom (fun _ => mist.mild _) base ?_ b (by
      rw [show Submodule.span (MvPolynomial σ G.k) {b | N.Guard x s b} = ⊤ from shield]; trivial)
  rintro b ⟨p,d,m,q,hp,e,t,eq⟩
  have e0 : eval₂ f (y b) p = 0 := (hom_eval₂ p _ _ b).symm.trans (by rw [e,map_zero])
  have mild : Mild l (y b) :=
    mild_monic f (fun _ => NormPowClass.norm_pow_eq)
      (fun a => (mist.mild _).of_sub (base a).mild) hp e0
  obtain ⟨z,hz,k⟩ := mild_gap ψ.toRingHom mist.mild mild eq (by
    rw [eval₂_map]
    have h := (slight_eval f g base mild p).neg
    rwa [e0,zero_sub,neg_neg] at h) (mist.inv d t)
  exact Fount.slight_bridge hz _ k (center b)

lemma climb (mist : Mist s l ψ) (y : N.box →ₐ[G.k] (∀ i, (C i).B))
    (close : ∀ b, Slight l (y b - ψ (x (N.map b)))) :
    ∃ w : A →ₐ[G.k] (∀ i, (C i).B),
      (∀ᶠ i in l, ∀ b, w (N.map b) i = y b i) ∧
      (∀ a, Slight l (w a - ψ (x a))) := by
  have inv : ∃ z, Mild l z ∧ ψ (x (N.map N.h)) * z = 1 := by
    obtain ⟨b,e⟩ := N.unit.exists_right_inv
    exact ⟨_,mist.mild (x b),by rw [← map_mul,← map_mul,e,map_one,map_one]⟩
  have unit := (close _).isUnit inv
  have t (i) : ∃ z : A →ₐ[G.k] (C i).B, IsUnit (y N.h i) → ∀ b, z (N.map b) = y b i := by
    by_cases h : IsUnit (y N.h i)
    · obtain ⟨z,k⟩ := N.extend ((Pi.evalAlgHom G.k _ i).comp y) h
      exact ⟨z,fun _ => k⟩
    · exact ⟨(Pi.evalAlgHom G.k _ i).comp (ψ.comp x),by intro; contradiction⟩
  choose z k using t
  let w := AlgHom.pi z
  have good : ∀ᶠ i in l, ∀ b, w (N.map b) i = y b i := unit.mono k
  refine ⟨w,good,fun a => ?_⟩
  have cl (b) : Slight l (w (N.map b) - ψ (x (N.map b))) :=
    (close b).congr (good.mono fun i h => by rw [Pi.sub_apply,Pi.sub_apply,h])
  obtain ⟨e,n,c,r⟩ := N.powers a
  apply Slight.of_pow (n := G.p ^ e) (fun _ => NormPowClass.norm_pow_eq)
  have : (w a - ψ (x a)) ^ (G.p ^ e) = w (a ^ (G.p ^ e)) - ψ (x (a ^ (G.p ^ e))) := by
    simp only [map_pow]; ext i; exact sub_pow_expChar_pow _ _ _
  rw [this]
  apply (cl _).cancel_pow (mist.mild _) inv (mist.mild _) n
  rw [←map_pow] at r
  simp only [← map_pow,← map_mul,r]
  exact cl c

end Nozzle
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
