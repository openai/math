module

public import OAI.NumberTheory.Transcendence.Modularity.Galois.Coeff
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmTest
public import OAI.NumberTheory.Transcendence.Modularity.Residual.Basic
import OAI.NumberTheory.Transcendence.Modularity.Stable

/-!
# Integral models of test representations

* `Test.descend` along injective coefficients.
* `Test.model`: model over OBar of any complex test, via a stable lattice.
* rank-one case and congruences.
* finite field of definition (controlled via `largeCoeff`).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local
open Nat (Primes)

open Filter Matrix Function
namespace Test

variable {G R S : Type} [Group G] [TopologicalSpace G] [CommRing R] [CommRing S]

lemma range_finite (t : Test R G) : (Set.range t.ρ).Finite :=
  letI := t.co.compactSpace
  t.lc.range_finite

section Descent
variable (t : Test S G) {f : R →+* S} (i : Injective f)
  (h : ∀ g a b, t.ρ g a b ∈ Set.range f)

def descend : Test R G where
  H := t.H
  co := t.co
  n := t.n
  ρ := by
    let v g := (t.ρ g).map (invFun f)
    have eq g : f.mapMatrix (v g) = t.ρ g :=
      Matrix.ext fun a b => invFun_eq (h g a b)
    have j : Injective (f.mapMatrix (m := t.IX)) := Matrix.map_injective i
    exact
      { toFun := v
        map_one' := j (by rw [eq, map_one, map_one])
        map_mul' := fun _ _ => j (by rw [eq, map_mul, map_mul, eq, eq]) }
  lc := t.lc.comp (fun m => m.map (invFun f))

lemma descend_entry (g : t.H) (a b) :
    f ((t.descend i h).ρ g a b) = t.ρ g a b :=
  invFun_eq (h g a b)

lemma map_descend : (t.descend i h).map f = t :=
  ext rfl rfl (fun _ _ _ _ => descend_entry ..)

include i in
lemma map_injective : Injective (fun s : Test R G => s.map f) := by
  intro u v e
  have each (t : Test S G) (w : Test R G) (eq : t = w.map f) :
      ∃ h, t.descend i h = w := by
    subst t
    exact ⟨fun _ _ _ => ⟨_, rfl⟩,
      ext rfl rfl (fun _ _ _ _ => i (descend_entry ..))⟩
  obtain ⟨h, hu⟩ := each _ u rfl
  exact hu.symm.trans (each _ v e).choose_spec

end Descent

section ChangeBasis
variable (t : Test R G) (u : (Matrix t.IX t.IX R)ˣ)

def newBasis : Test R G where
  H := t.H
  co := t.co
  n := t.n
  ρ := {
    toFun := fun g => u⁻¹.val * t.ρ g * u.val
    map_one' := by simp
    map_mul' := by
      intro x y
      simp [mul_assoc]
  }
  lc := t.lc.comp (fun m => u⁻¹.val * m * u.val)

lemma newBasis_iso : (t.newBasis u).IsIso t :=
  ⟨{
    h := rfl
    e := u.val.toLinearEquiv' u.invertible
    equiv := by
      intro g _ hg v
      let A : Matrix t.IX t.IX R := t.ρ ⟨g, hg⟩
      let w : t.IX → R := v
      change u.val *ᵥ (u⁻¹.val * A * u.val) *ᵥ w = A *ᵥ u.val *ᵥ w
      have hU : u.val * u⁻¹.val = 1 := congrArg Units.val (mul_inv_cancel u)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc, hU, one_mul]
  }⟩

end ChangeBasis

section Integral
variable (t : Test ℂ G) (p : Primes)

lemma exists_basis :
    ∃ u, ∀ g a b, (t.newBasis u).ρ g a b ∈ Set.range (oToC p) :=
  let ⟨u, h⟩ := Stable.finite t.ρ t.range_finite (pnorm p)
  ⟨u, fun g a b => mem_range_oToC.mpr (h g a b)⟩

def model : Test (OBar p) G :=
  (t.newBasis (t.exists_basis p).choose).descend (oToC_injective p)
    (t.exists_basis p).choose_spec

lemma model_H : (t.model p).H = t.H := rfl
lemma model_n : (t.model p).n = t.n := rfl

lemma model_iso : ((t.model p).map (oToC p)).IsIso t := by
  rw [model, map_descend]
  exact newBasis_iso ..

lemma model_ker : (t.model p).ker = t.ker :=
  ((map_ker _ (oToC_injective p)).symm.trans (model_iso t p).ker)

variable {H : Subgroup G} (co : H.IsCO)
  (χ : H →* ℂ) (c : IsLocallyConstant χ)

lemma model_entry_ofChar (g : H) (a b : Fin 1) :
    oToC p (((ofChar co χ c).model p).ρ g a b) = χ g := by
  have e := (model_iso (ofChar co χ c) p).symm.scalar
    (g := g.val) (ht := g.prop) (hu := g.prop) (x := χ g)
  have one (i j : Fin 1) :
      (χ g • (1 : Matrix (Fin 1) (Fin 1) ℂ)) i j = χ g := by simp [Subsingleton.elim i j]
  specialize e (Matrix.ext fun i j => (ofChar_entry co χ c g i j).trans (one i j).symm)
  exact (congrArg (fun m : Matrix (Fin 1) (Fin 1) ℂ => m a b) e).trans (one a b)

lemma model_map_ofChar :
    ((ofChar co χ c).model p).map (oToC p) = ofChar co χ c :=
  ext rfl rfl fun g hg i j =>
    (model_entry_ofChar p co χ c ⟨g, hg⟩ i j).trans
      (ofChar_entry co χ c ⟨g, hg⟩ i j).symm

lemma model_triv : (triv ℂ co).model p = triv (OBar p) co := by
  apply map_injective (oToC_injective p)
  exact (model_map_ofChar p co _ _).trans (map_triv co _).symm

private def entriesClose (a b : Test ℂ G) : Prop :=
  a.H = b.H ∧ a.n = b.n ∧
  ∀ (g : G) (ha : g ∈ a.H) (hb : g ∈ b.H) i j k l,
    Close p (a.ρ ⟨g, ha⟩ i j) (b.ρ ⟨g, hb⟩ k l)

private lemma reduce {a b : Test (OBar p) G}
    (h : entriesClose p (a.map (oToC p)) (b.map (oToC p))) :
    a.map (IsLocalRing.residue _) = b.map (IsLocalRing.residue _) :=
  ext h.1 h.2.1 fun g ha _ _ => close_oToC.mp (h.2.2 g ha _ _ _ _ _)

lemma model_close (ψ : H →* ℂ) (d : IsLocallyConstant ψ)
    (h : ∀ g, Close p (χ g) (ψ g)) :
    ((ofChar co χ c).model p).map (IsLocalRing.residue _) =
      ((ofChar co ψ d).model p).map (IsLocalRing.residue _) := by
  apply reduce
  rw [model_map_ofChar, model_map_ofChar]
  exact ⟨rfl, rfl, fun g ha _ _ _ _ _ => by rw [ofChar_entry, ofChar_entry]; exact h _⟩

end Integral

lemma eventually_descends {p : Primes} (t : Test (OBar p) G) :
    ∀ᶠ (F : CoeffField p) in largeCoeff p, ∃ u : Test (integers F) G, u.map (algebraMap _ _) = t := by
  have all : ∀ᶠ (F : CoeffField p) in largeCoeff p, ∀ m ∈ Set.range t.ρ, ∀ i j,
      m i j ∈ Set.range (algebraMap (integers F) (OBar p)) :=
    t.range_finite.eventually_all.mpr fun _ _ =>
      eventually_all.mpr fun _ => eventually_all.mpr fun _ => largeCoeff_mem_int _
  refine all.mono fun F h => ?_
  exact ⟨_, map_descend t (FaithfulSMul.algebraMap_injective ..)
    (fun g => h _ (Set.mem_range_self g))⟩

-- Definitional identities on n and H, but don't compare projections of
-- distinct models directly. That can force very large reductions.
attribute [irreducible] model

end Test
end OAI.NumberTheory.Transcendence.Modularity
