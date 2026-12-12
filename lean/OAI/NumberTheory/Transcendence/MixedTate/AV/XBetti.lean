module

import Mathlib.LinearAlgebra.Dual.Lemmas

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XPath
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lattice
public import OAI.NumberTheory.Transcendence.Geo.Betti.Path

/-!
# Betti lattice with path pairing

For a connected commutative algebraic group, the logarithmic
increment identifies π₁ with the exponential lattice and thus
H¹ with homomorphisms on the lattice. We use singular cohomology
and allow any coefficients. Over ℚ this is an identification
`hBettiQ` with linear maps on the rational lattice.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Betti
variable {S T : Scheme.{0}} {G H : AGp S} {s : S.pt ℂ} [ExpTheory]

/-- Classify based loops by their increment. -/
def fundamentalLog : Additive (FundamentalGroup (G.pt s) 0) ≃+ G.lattice s where
  toFun u := Quotient.lift loopLog (fun _ _ h => Subtype.ext (homotopic_iff_log.mp h))
    (FundamentalGroup.toPath u.toMul)
  invFun v := loopClass (expLoop v)
  left_inv u := by
    obtain ⟨p,rfl⟩ := loopClass_surjective u
    exact Quotient.sound (homotopic_expLoop p).symm
  right_inv v := loopLog_expLoop v
  map_add' u v := by
    obtain ⟨p,rfl⟩ := loopClass_surjective u
    obtain ⟨q,rfl⟩ := loopClass_surjective v
    exact Subtype.ext ((pathLog_trans q p).trans (add_comm ..))

@[simp] lemma fundamentalLog_loopClass (p : Path (0 : G.pt s) 0) :
    fundamentalLog (loopClass p) = loopLog p := rfl

@[simp] lemma fundamentalLog_symm (v : G.lattice s) :
    fundamentalLog.symm v = loopClass (expLoop v) := rfl

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {R : Type} [Ring R] {x : G.pt s}

/-- Evaluate a class on the integral lattice. -/
def hBetti (G : AGp S) (s : S.pt ℂ) [PreconnectedSpace (G.pt s)] :
    cohom A (G.pt s) 1 ≃+ (G.lattice s →ₗ[ℤ] A) :=
  have := pathConnected_pt G s
  let e := fundamentalLog (G := G) (s := s)
  (characterEquiv (R := ℤ) (A := A) (0 : G.pt s)).toAddEquiv.trans {
    toFun χ := (χ.comp e.symm.toAddMonoidHom).toIntLinearMap
    invFun ψ := ψ.toAddMonoidHom.comp e.toAddMonoidHom
    left_inv χ := AddMonoidHom.ext fun u =>
      congrArg χ (fundamentalLog.symm_apply_apply u)
    right_inv ψ := LinearMap.ext fun v =>
      congrArg ψ (fundamentalLog.apply_symm_apply v)
    map_add' _ _ := LinearMap.ext fun _ => rfl }

section
variable [PreconnectedSpace (G.pt s)]

lemma hBetti_apply (c : cohom A (G.pt s) 1) (v : G.lattice s) :
    G.hBetti s c v = loopValue (expLoop v) c := rfl

lemma hBetti_smul [Module R A] (r : R) (c : cohom A (G.pt s) 1) :
    G.hBetti s (r • c) = r • G.hBetti s c :=
  LinearMap.ext fun _ => loopValue_smul ..

lemma hBetti_post (f : A →+ B) (c : cohom A (G.pt s) 1) (v : G.lattice s) :
    G.hBetti s ((post _ f).H 1 c) v = f (G.hBetti s c v) :=
  loopValue_post ..

lemma hBetti_loopLog (c : cohom A (G.pt s) 1) (p : Path x x) :
    G.hBetti s c (loopLog p) = loopValue p c := by
  have := pathConnected_pt G s
  let q := PathConnectedSpace.somePath 0 x
  have h : (expLoop (loopLog p)).Homotopic ((q.trans p).trans q.symm) := by
    rw [homotopic_iff_log, pathLog_expLoop, coe_loopLog,
      pathLog_trans, pathLog_trans, pathLog_symm]
    abel
  rw [hBetti_apply, loopValue_homotopic h, loopValue_conj]

lemma loopValue_hBetti_symm (p : Path x x) (χ : G.lattice s →ₗ[ℤ] A) :
    loopValue p ((G.hBetti s).symm χ) = χ (loopLog p) := by
  rw [← hBetti_loopLog, AddEquiv.apply_symm_apply]

lemma hBetti_pull_pt [PreconnectedSpace (H.pt s)] (f : G ⟶ H)
    (c : cohom A (H.pt s) 1) (v : G.lattice s) :
    G.hBetti s ((pull A ⟨_, continuous_pt f s⟩).H 1 c) v =
    H.hBetti s c (f.dZ s v) := by
  rw [hBetti_apply, loopValue_pull, ← hBetti_loopLog]
  apply congrArg _
  change loopLog ((expLoop v).map (continuous_pt f s)) = _
  apply Subtype.ext
  simp

end

/-! ### Rational variant -/

variable [Module ℚ A]

section
variable {L P : Type*} [AddCommGroup L] [AddCommGroup P] [Module ℚ P]
  {j : L →ₗ[ℤ] P} (h : IsBaseChange ℚ j)

omit [ExpTheory] in
/-- Pass from the integral to the rational lattice. -/
def latticeHomQ : (L →ₗ[ℤ] A) ≃+ (P →ₗ[ℚ] A) where
  toFun := h.lift
  invFun g := (g.restrictScalars ℤ).comp j
  left_inv g := h.lift_comp g
  right_inv _ := h.algHom_ext _ _ (h.lift_eq _)
  map_add' _ _ := h.algHom_ext _ _ fun x => by simp [IsBaseChange.lift_eq]

omit [ExpTheory] in
lemma latticeHomQ_apply (g : L →ₗ[ℤ] A) (x : L) : latticeHomQ h g (j x) = g x :=
  h.lift_eq g x

end

/-- Evaluate a class on the rational lattice. -/
def hBettiQ (G : AGp S) (s : S.pt ℂ) [PreconnectedSpace (G.pt s)] :
    cohom A (G.pt s) 1 ≃ₗ[ℚ] (G.latticeQ s →ₗ[ℚ] A) :=
  ((G.hBetti s).trans (latticeHomQ (G.incQ_baseChange s))).toLinearEquiv (map_rat_smul _)

variable [PreconnectedSpace (G.pt s)]

lemma hBettiQ_incQ (c : cohom A (G.pt s) 1) (v : G.lattice s) :
    G.hBettiQ s c (G.incQ s v) = G.hBetti s c v :=
  latticeHomQ_apply (G.incQ_baseChange s) (G.hBetti s c) v

lemma hBettiQ_loopLog (c : cohom A (G.pt s) 1) (p : Path x x) :
    G.hBettiQ s c (G.incQ s (loopLog p)) = loopValue p c := by
  rw [hBettiQ_incQ, hBetti_loopLog]

lemma loopValue_hBettiQ_symm (p : Path x x) (χ : G.latticeQ s →ₗ[ℚ] A) :
    loopValue p ((G.hBettiQ s).symm χ) = χ (G.incQ s (loopLog p)) := by
  rw [← hBettiQ_loopLog, LinearEquiv.apply_symm_apply]

lemma hBettiQ_smul [Module R A] (r : R) (c : cohom A (G.pt s) 1) :
    G.hBettiQ s (r • c) = r • G.hBettiQ s c :=
  (G.incQ_baseChange s).algHom_ext _ _ fun v => by
    rw [LinearMap.smul_apply, hBettiQ_incQ, hBettiQ_incQ, hBetti_smul, LinearMap.smul_apply]

lemma hBettiQ_post [Module ℚ B] (f : A →+ B) (c : cohom A (G.pt s) 1)
    (v : G.latticeQ s) :
    G.hBettiQ s ((post _ f).H 1 c) v = f (G.hBettiQ s c v) :=
  LinearMap.congr_fun ((G.incQ_baseChange s).algHom_ext _
    (f.toRatLinearMap.comp (G.hBettiQ s c)) fun v => by
      rw [LinearMap.comp_apply, hBettiQ_incQ, hBettiQ_incQ, hBetti_post]; rfl) v

lemma hBettiQ_pull_pt [PreconnectedSpace (H.pt s)] (f : G ⟶ H)
    (c : cohom A (H.pt s) 1) (v : G.latticeQ s) :
    G.hBettiQ s ((pull A ⟨_, continuous_pt f s⟩).H 1 c) v =
    H.hBettiQ s c (f.dQ s v) :=
  LinearMap.congr_fun ((G.incQ_baseChange s).algHom_ext _
    ((H.hBettiQ s c).comp (f.dQ s)) fun v => by
      rw [LinearMap.comp_apply, dQ_incQ, hBettiQ_incQ, hBettiQ_incQ, hBetti_pull_pt]) v

lemma finrank_cohom_one :
    Module.finrank ℚ (cohom ℚ (G.pt s) 1) = Module.finrank ℚ (G.latticeQ s) :=
  (G.hBettiQ s).finrank_eq.trans Subspace.dual_finrank_eq

end OAI.NumberTheory.Transcendence.AGp
