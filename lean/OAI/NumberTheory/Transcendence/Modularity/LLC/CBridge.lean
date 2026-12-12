module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CMoves
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CGalPat
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TGeneric

/-!
# The bridge to generic cohomology

Identification of parabolic classes with the étale generic theory,
with the convention of Tate-twisted actions. Here a specification at
mod-p and characteristic-zero coefficients.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Arith Arith.Local Pat
open scoped CScalar

/-- Two comparisons with generic cohomology, naturally in level and right
translation. -/
structure GalPat.Cmp {p : Nat.Primes} (P : GalPat p) where
  mod (m : Lvl) :
    Et.cohom (ZMod p) (Fiber (X m) qbar) 1 ≃ₗ[ZMod p] Par (K m) (ZMod p)
  mod_pull {m n g} (h : Dom m n g) (x) :
    mod n (Et.pullH _ (Fiber.xmap qbar (move h)) 1 x) = Par.pull g h.2 (mod m x)
  mod_gal (m σ x) :
    mod m (PadicInt.toZMod (cycQ p σ).val • Et.pullH _ (Fiber.galQ (X m) σ) 1 x) =
      P.mod m σ (mod m x)
  cx (m : Lvl) :
    (etOne p (X m)).CX ≃ₗ[ℂ] Par (K m) ℂ
  cx_pull {m n g} (h : Dom m n g) (x) :
    cx n ((Et.pullTower p 1 (Fiber.xmap qbar (move h))).cx x) = Par.pull g h.2 (cx m x)
  cx_gal (m σ x) :
    cx m (galOneC p (X m) σ x) = P.cx m σ (cx m x)

/-- Assembly node: existence of packages realizing both comparisons. -/
def EtBridge : Prop :=
  ∀ p, ∃ P : GalPat p, Nonempty P.Cmp

namespace GalPat.Cmp

variable {p : Nat.Primes} {P : GalPat p} (C : P.Cmp) {m n : Lvl} {g : GLAd}

lemma mod_symm_pull (h : Dom m n g) (x : Par (K m) (ZMod p)) :
    (C.mod n).symm (Par.pull g h.2 x) =
      Et.pullH _ (Fiber.xmap qbar (move h)) 1 ((C.mod m).symm x) := by
  apply (C.mod n).injective; rw [mod_pull]; simp

lemma mod_symm_gal (m σ x) :
    (C.mod m).symm (P.mod m σ x) =
      PadicInt.toZMod (cycQ p σ).val • Et.pullH _ (Fiber.galQ (X m) σ) 1 ((C.mod m).symm x) := by
  apply (C.mod m).injective; rw [mod_gal]; simp

lemma cx_symm_pull (h : Dom m n g) (x : Par (K m) ℂ) :
    (C.cx n).symm (Par.pull g h.2 x) =
      (Et.pullTower p 1 (Fiber.xmap qbar (move h))).cx ((C.cx m).symm x) := by
  apply (C.cx n).injective; rw [cx_pull]; simp

lemma cx_symm_gal (m σ x) :
    (C.cx m).symm (P.cx m σ x) = galOneC p (X m) σ ((C.cx m).symm x) := by
  apply (C.cx m).injective; rw [cx_gal]; simp

/-- Eichler–Shimura at level m. -/
def es (m : Lvl) :
    (etOne p (X m)).CX ≃ₗ[ℂ] (Fin 2 → (A.rep 2).Fixed (K m)) :=
  (C.cx m).trans (P.es m)

lemma es_apply (m x) : C.es m x = P.es m (C.cx m x) := rfl

lemma es_pull (h : Dom m n g) (x i) :
    (C.es n ((Et.pullTower p 1 (Fiber.xmap qbar (move h))).cx x) i).val =
      (A.rep 2).ρ g (C.es m x i) := by
  rw [es_apply, cx_pull, P.es_pull h]; rfl

lemma es_conj (m x i) :
    C.es m (galOneC p (X m) conjQ x) i = C.es m x i.rev := by
  rw [es_apply, cx_gal, P.es_conj]; rfl

end GalPat.Cmp

end OAI.NumberTheory.Transcendence.Modularity.LLC
