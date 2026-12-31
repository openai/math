module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cochar
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Above
public import OAI.NumberTheory.Langlands.MGL.Concrete
public import OAI.NumberTheory.Langlands.SinglePrimeIdele
import OAI.NumberTheory.Langlands.MGL.BasicMap

/-!
# Inserting a displacement

Adelic translation attached to an invariant cocharacter. We also compute
its norms using all absolute factors. `pin` uses positive exponent convention.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

lemma Tori.eval_diag {F : Type} [Field F] [NumberField F] {n : ℕ}
    (v : Place F) (a : Fin n → Idele F) :
    MGL.eval v (MGL.diag a) = MGL.diag (fun i => Idele.eval v (a i)) :=
  MGL.map_diag _ _

namespace FieldSetup.Scope

open Tori MGL

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  (l : S.Scope p)

def over (u : AbovePrime F p) : S.Emb := (l.above_surjective u).choose

@[simp] lemma above_over (u) : l.above (l.over u) = u :=
  (l.above_surjective u).choose_spec

variable (D : Cochar S.n S.Emb)

lemma constant_above (h : shift l.perm D = D) {e e'} (he : l.above e = l.above e') :
    D e = D e' := by
  obtain ⟨i,rfl⟩ := l.above_eq_iff.mp he
  clear he
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih =>
      rw [add_comm,zpow_add,zpow_one,Equiv.Perm.mul_apply]
      refine ih.trans ?_
      simpa [shift_apply] using congrFun h (l.perm ((l.perm ^ (n:ℤ)) e))
  | pred n ih =>
      rw [sub_eq_add_neg,add_comm,zpow_add,zpow_neg,zpow_one,Equiv.Perm.mul_apply]
      exact ih.trans (congrFun h _).symm

def part : AtPrime S.n F p := fun u =>
  diag (fun i => u.pUnit ^ D (l.over u) i)

lemma part_above (h : shift l.perm D = D) (σ) :
    l.part D (l.above σ) = diag (fun i => (l.above σ).pUnit ^ D σ i) := by
  rw [part,l.constant_above D h (l.above_over (l.above σ))]

def pin : MGL S.n (Adele F) := insertPrime (l.part D)

def gems (i : Fin S.n) : Idele F := ∏ u : AbovePrime F p, u.atom ^ D (l.over u) i

lemma gems_eval (i) (u : AbovePrime F p) :
    Idele.eval u.val.toPlace (l.gems D i) = u.pUnit ^ D (l.over u) i := by
  rw [gems,map_prod, Finset.prod_eq_single u]
  · rw [map_zpow, AbovePrime.atom, Idele.eval_apply, Idele.single_same]
  · intro v _ h
    rw [map_zpow,AbovePrime.atom,Idele.eval_apply,Idele.single_of_ne,one_zpow]
    intro e; exact h (Subtype.ext (Place.finite.inj e.symm))
  · simp

lemma gems_eval_off (i) (v : Place F) (h : ∀ u : AbovePrime F p, v ≠ u.val.toPlace) :
    Idele.eval v (l.gems D i) = 1 := by
  rw [gems,map_prod]
  exact Finset.prod_eq_one fun u _ => by
    rw [map_zpow,AbovePrime.atom,Idele.eval_apply,Idele.single_of_ne (h _), one_zpow]

lemma pin_eq : l.pin D = diag (l.gems D) := by
  apply ext_eval
  intro v; rw [pin,eval_insertPrime,eval_diag]
  have off (w) (h : ∀ u : AbovePrime F p, w ≠ u.val.toPlace) :
      diag (fun i => Idele.eval w (l.gems D i)) = 1 := by
    simp_rw [gems_eval_off _ _ _ _ h]; exact map_one _
  cases v with
  | infinite w => exact (off (.infinite w) (fun _ => nofun)).symm
  | finite v =>
      by_cases h : v.p = p
      · rw [factorsPrime,dite_eq_left h,part]
        exact congrArg diag (funext (fun _ => (l.gems_eval D _ _).symm))
      · rw [factorsPrime,dite_eq_right h,off]
        intro u e; apply h; rw [Place.finite.inj e,u.property]

lemma gems_time (h : shift l.perm D = D) (i) :
    (Idele.time _ (l.gems D i)).toAdd = (∑ σ, (D σ i : ℝ)) * Real.log p.val := by
  classical
  rw [gems,map_prod,toAdd_prod,← (Equiv.sigmaFiberEquiv l.above).sum_comp, Fintype.sum_sigma,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_zpow,toAdd_zpow,u.time_atom (l.unramF u)]
  have hb (x : {σ // l.above σ = u}) :
      D ((Equiv.sigmaFiberEquiv l.above) ⟨u,x⟩) = D (l.over u) :=
    l.constant_above D h (x.property.trans (l.above_over u).symm)
  simp_rw [hb]
  rw [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,l.above_card,
    nsmul_eq_mul,zsmul_eq_mul,mul_comm _ ((D (l.over u) i : ℤ):ℝ), mul_assoc]

lemma gems_add (D') : l.gems (D+D') = l.gems D * l.gems D' := by
  funext i; simp only [gems,Pi.add_apply,zpow_add,Finset.prod_mul_distrib,Pi.mul_apply]

lemma pin_add (D') : l.pin (D+D') = l.pin D * l.pin D' := by
  rw [pin_eq,pin_eq,pin_eq,gems_add,map_mul]

