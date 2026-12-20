module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Removal

/-!
# Finite slash orbit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi


open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm
open scoped MatrixGroups Real Manifold Topology


def FiniteOrbit (f : ℍ → ℂ) : Prop :=
  (Set.range fun γ : SL(2,ℤ) => f ∣[(2:ℤ)] γ).Finite

namespace Roots

open _root_.OAI.NumberTheory.RankCircuits.XL.Quasi.Frame

private def H : Subring (ℍ → ℂ) where
  carrier := {f | MDiff f}
  zero_mem' := mdifferentiable_const
  one_mem' := mdifferentiable_const
  add_mem' := MDifferentiable.add
  neg_mem' := MDifferentiable.neg
  mul_mem' := MDifferentiable.mul

private lemma domain : IsDomain H := by
  let U := {z : ℂ | 0 < z.im}
  have an (x : H) : AnalyticOnNhd ℂ (x.val ∘ ofComplex) U :=
    (UpperHalfPlane.mdifferentiable_iff.mp x.property).analyticOnNhd isOpen_upperHalfPlaneSet
  have zero (x : H) (hx : ∀ z ∈ U, (x.val ∘ ofComplex) z = 0) : x = 0 :=
    Subtype.ext (funext fun z => by simpa using hx z z.im_pos)
  have : NoZeroDivisors H :=
    ⟨fun {x y} h => ((an x).eq_zero_or_eq_zero_of_mul_eq_zero (an y)
      (fun z _ => congrFun (congrArg Subtype.val h) (ofComplex z))
      (convex_halfSpace_im_gt 0).isPreconnected).imp (zero x) (zero y)⟩
  exact NoZeroDivisors.to_isDomain H

variable {α : Type}

/-- A nontrivial homogeneous weight relation with level-one coefficients. -/
lemma finite (s : Finset α) (l k : α → ℕ) (a : α → PowerSeries ℂ)
    (ha : ∀ i, a i ∈ hol 1 (k i)) (m : ℕ)
    (hne : ∑ i ∈ s with l i = m, a i ≠ 0)
    (w : ℕ) (hom : ∀ i ∈ s, k i + 2*l i = w)
    {x : PowerSeries ℂ} {f : ℍ → ℂ} (hf : Shows 1 x f)
    (eq : ∑ i ∈ s, a i * x^(l i) = 0) : FiniteOrbit f := by
  choose g hg using fun i => mem_hol.mp (ha i)
  let A i : H := ⟨g i,ModularFormClass.holo (g i)⟩
  have zfn : ∑ i ∈ s, (g i : ℍ → ℂ) * f^(l i) = 0 :=
    (Shows.sum _ _ _ (fun i _ => (hg i).mul (hf.pow (l i)))).unique
      (eq.symm ▸ Shows.zero 1)
  let P : Polynomial H := ∑ i ∈ s, Polynomial.monomial (l i) (A i)
  have nz : P ≠ 0 := by
    intro h
    have c : ∑ i ∈ s with l i = m, A i = 0 := by
      rw [Finset.sum_filter]
      simpa [P,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial] using
        congrArg (fun p : Polynomial H => p.coeff m) h
    have e : ∑ i ∈ s with l i = m, (g i : ℍ → ℂ) = 0 := by
      have h := congrArg H.subtype c
      rw [map_sum,map_zero] at h
      exact h
    exact hne ((Shows.sum _ _ _ (fun i _ => hg i)).series_unique
      (by rw [e]; exact Shows.zero 1) one_pos)
  have := domain
  refine ((Polynomial.finite_setOfPred_isRoot nz).image H.subtype).subset ?_
  rintro _ ⟨γ,rfl⟩
  refine ⟨⟨_,(hf.holomorphic one_pos).slash 2 γ⟩,?_,rfl⟩
  change P.eval _ = 0
  apply Subtype.ext
  change H.subtype _ = 0
  unfold P
  rw [Polynomial.eval_finsetSum,map_sum]
  funext z
  rw [Finset.sum_apply,Pi.zero_apply]
  have c := congrFun zfn (γ • z)
  rw [Finset.sum_apply,Pi.zero_apply] at c
  refine Eq.trans ?_ ((congrArg (· * ((denom γ z)⁻¹)^w) c).trans (zero_mul _))
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.eval_monomial,map_mul,map_pow,Pi.mul_apply,Pi.pow_apply,
    Pi.mul_apply,Pi.pow_apply]
  change g i z * (f ∣[(2:ℤ)] γ) z ^ (l i) = _
  have he : ⇑(g i) ∣[(k i:ℤ)] γ = ⇑(g i) :=
    SlashInvariantForm.slash_action_eqn (g i) _
      ⟨γ,Gamma_mem.mpr ⟨Subsingleton.elim ..,Subsingleton.elim ..,
        Subsingleton.elim ..,Subsingleton.elim ..⟩,rfl⟩
  have e := congrFun he z
  rw [SL_slash_apply,zpow_neg,zpow_natCast, ← inv_pow] at e
  rw [← e,SL_slash_apply,zpow_neg,zpow_ofNat, ← inv_pow,mul_pow,
    ← hom i hi,pow_add,pow_mul]
  ring

lemma strip (p : Pack) {w : ℕ} (hp : p.Homog 2 w)
    {x : ZSer} {f : ℍ → ℂ} (hf : Shows 1 (castS x) f)
    (eq : p.eval x = 0) {r : ℕ} (fixI : ∀ q ∈ p.s, q.i = r) :
    FiniteOrbit f := by
  let a (q : Quad) := castS ((p.c q:ZSer) * (tower^q.j * disc^q.k))
  have split (q : Quad) (hq : q ∈ p.s) (y : ZSer) :
      castS anomaly ^ r * (a q * castS y ^ q.l) = castS (p.term y q) := by
    simp [a,Pack.term,Quad.term,fixI q hq]
    ring
  obtain ⟨z,hz⟩ := p.ne
  refine finite p.s Quad.l (fun q => 12*q.j + 12*q.k) a ?_ z.l ?_ (w - 2*r) ?_ hf ?_
  · intro q
    unfold a
    rw [map_mul,map_mul,map_pow,map_pow,map_intCast, ← zsmul_eq_mul]
    exact (hol 1 _).toAddSubgroup.zsmul_mem
      (hol_mul (hol_pow (tower_hol 1) _) (hol_pow (disc_hol 1) _)) _
  · intro e
    let t := p.restrict (p.s.filter (fun q => q.l = z.l)) (Finset.filter_subset ..)
      ⟨z,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
    have sub : t.s ⊆ p.s := Finset.filter_subset ..
    have tw : t.Homog 2 w := fun q h => hp q (sub h)
    apply Pack.fixed_eval_one_ne tw (d := z.l) (fun q h => (Finset.mem_filter.mp h).2)
    apply castS_injective
    change ∑ q ∈ t.s, a q = 0 at e
    refine Eq.trans ?_ (show castS anomaly ^ r * ∑ q ∈ t.s, a q = castS 0 by rw [e]; simp)
    rw [Pack.eval,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun q h => by simpa using! (split q (sub h) 1).symm)
  · intro q h
    have := hp q h
    rw [Quad.wt,Quad.base,fixI q h] at this
    omega
  · apply mul_left_cancel₀ (pow_ne_zero r ((map_ne_zero_iff _ castS_injective).mpr anomaly_ne))
    rw [Finset.mul_sum,mul_zero, ← map_zero castS, ← eq, Pack.eval, map_sum]
    exact Finset.sum_congr rfl fun q h => split q h x

end Roots

theorem finite_orbit {p : Nat.Primes} {v : AbsoluteValue ℂ ℝ} {B : ℕ} {a : ℕ → ℤ}
    (hv : IsNonarchimedean v) (hp : v p.val = (p.val:ℝ)⁻¹)
    (h : RoughHecke B a) (ha : Approx p v a) :
    ∃ f, Shows 1 (intSeries a) f ∧ Moderate f ∧ FiniteOrbit f := by
  obtain ⟨_,g⟩ := h.grows
  obtain ⟨f,hf,m⟩ := g.moderate
  obtain ⟨_,t,w,i⟩ := relation hv hp h ha
  obtain ⟨_,e⟩ := Vertical.removal h w i
  exact ⟨f,by rwa [← castS_mk],m,Roots.strip t w hf i.1 e⟩

end OAI.NumberTheory.RankCircuits.XL.Quasi
