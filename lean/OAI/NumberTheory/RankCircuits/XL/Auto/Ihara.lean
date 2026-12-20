module

public import OAI.NumberTheory.RankCircuits.XL.Auto.PrimeCusp
public import OAI.NumberTheory.RankCircuits.XL.Auto.Boundary

/-!
# Ihara vanishing by a direct loop argument

The rational dial D = diag(q,1/q) acts periodically on a vector invariant
by the special linear group at q. We show such a vector actually D-invariant
after localization: compare loop characters at diagonal components, and use
a negative prime in a progression to realize D as a product of unipotents
on an individual cusp. Then apply this result also to all translates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


open scoped OnePoint

namespace Paths

variable {W : Type*} [AddCommGroup W]

lemma fixed_endpoint {f : Paths W} {g : QG}
    (h : g • f = f) (x : P) (e : g • x = x) (y z : P) :
    f y (g • z) = f y z := by
  rw [at_shift h, loop_vanishes h x e, add_zero]

lemma loop_dial (q : Primes) {T : ℕ} (t : T ≠ 0)
    (a b : Paths W)
    (ga : ∀ᶠ γ in congrFilter, γ • a = a)
    (gb : ∀ᶠ γ in congrFilter, γ • b = b)
    (h : ∀ r : ℕ, T ∣ r+1 → (dialQ q ^ r) • a = b) :
    ∀ᶠ γ in congrFilter, a ∞ (γ • ∞) = b ∞ (γ • ∞) := by
  obtain ⟨M,hM,f⟩ := congrFilter_iff.mp (ga.and gb)
  let N := 2*T*M
  have hN : N ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) t) hM
  have i : GammaQ N ≤ GammaQ M := GammaQ_anti hN (dvd_mul_left ..)
  refine congrFilter_iff.mpr ⟨N,hN,fun γ m => ?_⟩
  by_cases e : γ • (∞ : P) = ∞
  · simp [e]
  obtain ⟨r,dr,U,u,x,L,l,y,z⟩ := PrimeCusp.maneuver q hN (dvd_mul_right _ M) m e
  have w : (dialQ q ^ r)⁻¹ • (∞ : P) = ∞ := by
    rw [dialQ,← map_pow,← map_inv,QG.dial_infty]
  symm
  rw [← fixed_endpoint (f _ (i u)).2 _ x,
    ← h r dr,shift_apply,w,z,
    fixed_endpoint (f _ (i l)).1 _ y,
    fixed_endpoint (f _ (i u)).1 _ x]

end Paths

namespace SLFixed

variable {p q : Primes} {t : Primes → ℤ_[p]} {s : Symb (Divs p)}

lemma dial (h : SLFixed q s) (d : Diagnostic p t) (l : Localized p t s) :
    irat (dialQ q) • s = s := by
  obtain ⟨T,hT,e⟩ := h.period
  rw [smul_eq_iff_eq_inv_smul, ← sub_eq_zero, ← (l.sub (l.shift _)).proj_eq]
  apply Symb.proj_zero_diag d
  intro u
  simp only [Sect.sub_apply,Paths.sub_apply,sub_eq_zero]
  apply Paths.loop_dial q hT _ _ (Sect.germ_stab ..) (Sect.germ_stab ..)
  intro r dr
  have b : (irat (dialQ q))⁻¹ • s = irat (dialQ q) ^ r • s := by
    rw [inv_smul_eq_iff, ← mul_smul, ← pow_succ', e _ dr]
  rw [b, Sect.shift_apply, ← Sect.equiv,map_pow,
    ((commute_dialQ q u).pow_left r).eq]

lemma dial_all (h : SLFixed q s) (d : Diagnostic p t) (l : Localized p t s)
    (g : GA) :
    dialQ q • s g = s g := by
  rw [← Sect.equiv, ← Sect.shift_apply g,
    ← one_mul (irat _), ← Sect.shift_apply,
    (h.shift g).dial d (l.shift g),Sect.shift_apply,one_mul]

lemma vanish (h : SLFixed q s) (d : Diagnostic p t) (l : Localized p t s) :
    s = 0 := by
  refine Symb.ext_edge fun k => ?_
  have a : (1 : ℚ) < q.val := by exact_mod_cast q.property.one_lt
  let γ := QG.of ((q.val : ℚ)^2) 1 1 1 (by nlinarith)
  have e : γ • (∞ : P) = dialQ q • (γ • ((0 : ℚ) : P)) := by
    rw [QG.smul_infty,QG.smul_zero,dialQ]
    simp [γ,QG.dial_coe]
  have f : dialQ q • (∞ : P) = ∞ := QG.dial_infty _
  rw [map_zero,Symb.edge_apply, ← Symb.eqv s γ,e,
    Paths.fixed_endpoint (h.dial_all d l _) _ f,Paths.self]

end SLFixed

theorem ihara : Ihara where
  vanish d _ _ l h := SLFixed.vanish h d l
  inject := by
    intro p t d q s u l hs hu e
    have h : SLFixed q s :=
      SLFixed.of_pair hs (hu.neg) (by rw [smul_neg,eq_neg_iff_add_eq_zero]; exact e)
    obtain rfl := h.vanish d l
    rw [zero_add, smul_eq_iff_eq_inv_smul, smul_zero] at e
    exact ⟨rfl,e⟩

end OAI.NumberTheory.RankCircuits.XL.Auto
