module

public import OAI.NumberTheory.RankCircuits.XL.Auto.PathLoop
public import OAI.NumberTheory.RankCircuits.XL.Auto.Par
public import OAI.NumberTheory.RankCircuits.XL.Auto.SymbolProj
public import OAI.NumberTheory.RankCircuits.XL.Auto.SectHecke

/-!
# Diagnostic localization kills boundary

A loopless symbol can be integrated to a smooth function of cusps. These
functions are Eisenstein: use testing at the cusp ∞ on components and
the triangular shape of the chosen rational Hecke representatives.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology

open scoped OnePoint

namespace CuspFunctions

variable {W : Type*} [AddCommGroup W]

local instance : DistribMulAction QG (P → W) where
  smul γ u x := u (γ⁻¹ • x)
  one_smul u := funext fun x => show u ((1 : QG)⁻¹ • x) = _ by simp
  mul_smul γ δ u := funext fun x =>
    show u ((γ * δ)⁻¹ • x) = u (δ⁻¹ • γ⁻¹ • x) by rw [mul_inv_rev,mul_smul]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

lemma act (γ : QG) (u : P → W) (x : P) : (γ • u) x = u (γ⁻¹ • x) := rfl

def diff : Sect (P → W) →+ Symb W where
  toFun := Sect.map Paths.of (fun _ _ => rfl)
  map_zero' := Symb.ext (fun _ _ _ => sub_self 0)
  map_add' _ _ := Symb.ext fun _ _ _ => add_sub_add_comm ..

lemma diff_shift (g : GA) (u : Sect (P → W)) :
    diff (g • u) = g • diff u := rfl


lemma ext {u v : Sect (P → W)} (h : ∀ k, u (ig k) ∞ = v (ig k) ∞) : u = v := by
  refine Sect.ext_ka fun k => funext fun x => ?_
  obtain ⟨γ,rfl⟩ := exists_sgQ_infty x
  have e := h (sgK γ⁻¹ * k)
  rwa [map_mul, ← irat_sgQ, Sect.equiv,Sect.equiv,act,act,map_inv,inv_inv] at e

lemma hec {u : Sect (P → W)} {N : ℕ} (f : Fixed (Level.full N) u)
    (q : Primes) (e : q.val ≡ 1 [MOD N]) :
    Hec q u = (q.val + 1) • u := by
  apply ext
  intro k
  rw [Sect.Hec_congr f e, Finset.sum_apply]
  have a (i) : (Hecke.step q N i)⁻¹ • (∞ : P) = ∞ := by rw [inv_smul_eq_iff]; symm; simp
  simp [act,a]

lemma boundary_hec {N : ℕ} [NeZero N] {s : Symb W}
    (f : Fixed (Level.full N) s)
    (z : ∀ i, ∀ γ ∈ GammaQ N, (s (ig (compRep N i))).loop γ = 0)
    (q : Primes) (e : q.val ≡ 1 [MOD N]) :
    Hec q s = (q.val + 1) • s := by
  let F i := s (ig (compRep N i)) ∞
  have fix (i) (γ) (m : γ ∈ GammaQ N) : γ • F i = F i := by
    have h := (GammaQ N).inv_mem m
    funext x
    rw [act]
    unfold F
    rw [Paths.at_shift (f.at_k _ _ h), z i _ h, add_zero]
  obtain ⟨u,fu,hu⟩ := exists_sect_comp N F fix
  have a : diff u = s := by
    refine (cover_comp N).ext (fu.map diff diff_shift) f (fun i => Paths.ext fun x y => ?_)
    change u _ y - u _ x = _
    rw [hu]
    exact Paths.diff ..
  rw [← a, ← map_Hec _ _ diff_shift, hec fu q e, map_nsmul]

end CuspFunctions

variable {p : Primes} {t : Primes → ℤ_[p]}

section

variable {X : Type*} [AddCommGroup X] [DistribMulAction GA X]
  [Module ℤ_[p] X] [SMulCommClass GA ℤ_[p] X]

lemma nilAt.zero_eigen {q : Primes} {x : X} (h : nilAt p t q x)
    (a : ℤ_[p]) (u : IsUnit (t q - a)) (e : Hec q x = a • x) :
    x = 0 := by
  have v : IsUnit (a - t q) := by simpa using u.neg
  obtain ⟨n,h⟩ := h
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, deviation_apply, e, ← sub_smul, map_smul] at h
    apply ih
    exact v.smul_left_cancel.mp (by rw [h,smul_zero])

lemma Diagnostic.zero (d : Diagnostic p t)
    (x : X) (l : Localized p t x)
    (N : ℕ) (hN : N ≠ 0)
    (h : ∀ q : Primes, q.val ≡ 1 [MOD N] → Hec q x = (q.val + 1) • x) :
    x = 0 := by
  obtain ⟨q,⟨e,u⟩,k⟩ := ((d N hN).and_eventually l).exists
  apply k.zero_eigen _ u
  rw [h q e, ← Nat.cast_add_one, Nat.cast_smul_eq_nsmul]

end

theorem Symb.proj_zero_diag (d : Diagnostic p t) (s : Symb (Divs p))
    (h : ∀ u, ∀ᶠ γ in congrFilter, s (ig (KA.diagA u)) ∞ (γ • ∞) = 0) :
    proj p t s = 0 := by
  obtain ⟨N,hN,f⟩ := exists_fixed_full s
  have : NeZero N := ⟨hN⟩
  have z (i) : ∀ γ ∈ GammaQ N, (s (ig (compRep N i))).loop γ = 0 :=
    par_ext (g := fun _ => 0) hN (symbol_par f _)
      ⟨fun _ _ _ _ => (add_zero _).symm, fun _ _ _ _ => rfl⟩ (h _)
  apply d.zero _ (proj_local ..) N hN
  intro q e
  rw [← map_Hec _ _ (proj_shift t), CuspFunctions.boundary_hec f z q e, map_nsmul]

theorem Symb.proj_zero_loop (d : Diagnostic p t) (s : Symb (Divs p))
    (h : ∀ k, ∀ᶠ γ in congrFilter, s (ig k) ∞ (γ • ∞) = 0) :
    proj p t s = 0 :=
  Symb.proj_zero_diag d s (fun _ => h _)

end OAI.NumberTheory.RankCircuits.XL.Auto
