module

public import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.PathSpace
import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts

/-!
# Betti and comparison frames

Comparison matrices for marked paths `d → e` in the punctured line.
Marking specifies the paths to *both* endpoints from the basepoint,
not just their difference. Changing both markings simultaneously
changes both coordinates of the loop inserted at the basepoint.
The Betti matrix on a change is `rho1` (two-sided regular
representation in truncated free words).

We use Curves path bases and their linear extension theorem. Comparison
matrices act on the Betti word coordinates of loops at the basepoint,
returning the de Rham word-coordinates (dlog iterated integrals) of the
resulting paths between the two endpoints.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Holonomy

open Curves Matrix MatrixApprox

variable {ι : Type} {p : Pole}
variable {R S : Type*} [CommRing R] [CommRing S]
variable {μ : Type*} {n : ℕ}

namespace Pole
variable (p : Pole)

/-- dlog series on the punctured line. -/
def series (n : ℕ) : PathSeries p.C ℂ Bool n :=
  (holonomySeries n (poleForm p.punct)).pull p.equiv

lemma series_app (n : ℕ) {x y} (q : πpath x y) :
    (p.series n).app q = holonomy (.fin n) (poleForm p.punct) (q.map p.equiv) := rfl

lemma exists_basis :
    ∃ b : PathBasis p.C Bool, ∀ x i j,
       iteratedIntegral ((b.gen x j).map p.equiv) [poleForm p.punct i] =
         if i = j then tatePeriod else 0 := by
  have := Bipartite.assemblyStepFreeLine
  obtain ⟨b,h⟩ := exists_normal_pole_basis p.punct
  refine ⟨b.comapHomeo p.equiv, fun x i j => ?_⟩
  rw [b.map_comapHomeo_gen]
  exact h ..

/-- Normalized free path basis. -/
def basis := p.exists_basis.choose

lemma basis_norm (x i j) :
    iteratedIntegral ((p.basis.gen x j).map p.equiv) [poleForm p.punct i] =
      if i = j then tatePeriod else 0 :=
  p.exists_basis.choose_spec x i j

lemma basis_first (hn : 1 ≤ n) (x i j) :
    p.basis.firstMatrix (p.series n) x i j =
      if i = j then tatePeriod else 0 := by
  change (p.series n).app _ [i] = _
  rw [series_app, holonomy_apply _ _ (show (Bound.fin n).Allows [i].length from hn)]
  exact p.basis_norm ..

end Pole

/-- Loop inserted between markings as an endpoint path. -/
def thru (d e : Dot p) (g : Loop p) : πpath d.pt e.pt :=
  d.path.symm.trans (Path.Homotopic.Quotient.trans g e.path)

lemma thru_twist (d e : Dot p) (g h l : Loop p) :
    thru (d.twist g) (e.twist h) l = thru d e (h*l*g⁻¹) := by
  rw [FundamentalGroup.mul_def]
  simp only [thru, Dot.path_twist, FundamentalGroup.mul_def, FundamentalGroup.inv_def]
  simp

section
variable (p R n)

/-- Magnus expansion. -/
def bet : Loop p →* Words R n := (p.basis.bettiSeries R n).loopHom _

lemma bet_def (g : Loop p) : bet p R n g = p.basis.betti R n g := rfl

@[simp] lemma aug_bet (g : Loop p) : Series.aug (bet p R n g) = 1 :=
  PathBasis.aug_betti ..

def bettiUnit : Loop p →* Ones R n :=
  (bet p R n).codRestrict _ (aug_bet p R n)

lemma bettiUnit_val (g : Loop p) : (bettiUnit p R n g).val = bet p R n g := rfl

lemma span_bet :
    Submodule.span R (Set.range fun g => (bet p R n g).coeff) = ⊤ :=
  p.basis.span_betti_coeff ..

variable {R n}

lemma bet_test {A B : Matrix μ (W n) R}
    (h : ∀ g, A *ᵥ (bet p R n g).coeff = B *ᵥ (bet p R n g).coeff) : A = B :=
  p.basis.matrix_ext _ _ h

@[simp] lemma map_bet (φ : R →+* S) (g : Loop p) :
    Series.map φ (bet p R n g) = bet p S n g := PathBasis.map_betti ..

end

section
variable (n)
variable (g h : Loop p)

/-- Two-sided regular action (separate source and target). -/
def rho1 : GL (W n) ℤ := switch (bettiUnit p ℤ n g, bettiUnit p ℤ n h)

lemma rho1_one : rho1 n 1 (1 : Loop p) = 1 := by
  simp only [rho1, map_one, ← Prod.one_eq_mk]

lemma rho1_mul (g' h') : rho1 n (g*g') (h*h') = rho1 n g h * rho1 n g' h' := by
  simp only [rho1, map_mul, ← Prod.mk_mul_mk]

lemma gradedScaling_rho1 : GradedScaling len 1 (rho1 n g h).val := gradedScaling_switch _

lemma baseChange_rho1 (R : Type*) [CommRing R] :
    GeneralLinearGroup.map (Int.castRingHom R) (rho1 n g h) =
      switch (bettiUnit p R n g, bettiUnit p R n h) := by
  rw [rho1, map_switch]
  exact congrArg _ (Prod.ext (Subtype.ext (map_bet ..)) (Subtype.ext (map_bet ..)))

variable (R)

lemma rho1_bet (l) :
    (rho1 n g h).val.map (Int.castRingHom R) *ᵥ (bet p R n l).coeff =
      (bet p R n (h*l*g⁻¹)).coeff := by
  change (GeneralLinearGroup.map _ _).val *ᵥ _ = _
  rw [baseChange_rho1, switch_mulVec]
  simp only [← map_inv, bettiUnit_val, map_mul, mul_assoc]

end

section
variable (n)

/-- dlog holonomy, augmented. -/
def hol {x y : p.C} (q : πpath x y) : Ones ℂ n :=
  ⟨_, (p.series n).aug_app q⟩

variable {x y z : p.C} (q : πpath x y)

@[simp] lemma hol_refl : hol n (.refl x) = 1 :=
  Subtype.ext ((p.series n).app_refl x)

lemma hol_trans (r : πpath y z) : hol n (q.trans r) = hol n r * hol n q :=
  Subtype.ext ((p.series n).app_trans q r)

lemma hol_symm : hol n q.symm = (hol n q)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hol_trans]
  simp

variable (p)
def rootMat : Matrix (W n) (W n) ℂ :=
  Series.toMatrix (p.basis.lift (p.series n) p.one p.one)

lemma rootMat_bet (g : Loop p) :
    rootMat p n *ᵥ (bet p ℂ n g).coeff = (hol n g).val.coeff := by
  rw [rootMat, Series.toMatrix_mulVec, bet_def, PathBasis.lift_betti]
  rfl

lemma gradedScaling_rootMat : GradedScaling len tatePeriod (rootMat p n) := by
  intro v w hvw
  rw [rootMat, p.basis.tri_lift _ _ _ (fun hn => p.basis_first hn _) _ _ hvw]
  split
  · subst w; rfl
  · rfl

def rootGL : GL (W n) ℂ := ((gradedScaling_rootMat p n).isUnit tatePeriod_ne_zero).unit

lemma rootGL_val : (rootGL p n).val = rootMat p n := rfl

end

section
variable (n)
variable (d e : Dot p)

/-- Comparison matrix between endpoint dots. -/
def cmp1 : GL (W n) ℂ :=
  switch (hol n d.path, hol n e.path) * rootGL p n

lemma gradedScaling_cmp1 : GradedScaling len tatePeriod (cmp1 n d e).val := by
  rw [cmp1, Units.val_mul, rootGL_val]
  exact (one_mul tatePeriod) ▸ ((gradedScaling_switch _).mul (gradedScaling_rootMat p n))

lemma cmp1_bet (g : Loop p) :
    (cmp1 n d e).val *ᵥ (bet p ℂ n g).coeff = (hol n (thru d e g)).val.coeff := by
  rw [cmp1, Units.val_mul, ← mulVec_mulVec, rootGL_val, rootMat_bet, switch_mulVec]
  simp only [thru, hol_trans, hol_symm, Submonoid.coe_mul, mul_assoc]

lemma cmp1_twist (g h : Loop p) :
    cmp1 n (d.twist g) (e.twist h) =
      cmp1 n d e * GeneralLinearGroup.map (Int.castRingHom ℂ) (rho1 n g h) := by
  apply Units.ext
  change _ = _ * ((rho1 ..).val.map _)
  apply bet_test p
  intro l
  rw [cmp1_bet, thru_twist, ← mulVec_mulVec, rho1_bet, cmp1_bet]

lemma cmp1_move (d' e') :
    cmp1 n d' e' =
      switch (hol n (d.link d'), hol n (e.link e')) * cmp1 n d e := by
  unfold cmp1
  rw [← mul_assoc, ← map_mul]
  simp only [Dot.link, hol_trans, hol_symm, Prod.mk_mul_mk, inv_mul_cancel_right]

end

/-! ## Product frames -/

variable [Fintype ι]

section
variable (R n)

def bettiTensor (g : ι → Loop p) : Ix n ι → R :=
  piKVec (fun i => (bet p R n (g i)).coeff)

variable {R n}

lemma map_bettiTensor (φ : R →+* S) (g : ι → Loop p) :
    φ ∘ bettiTensor R n g = bettiTensor S n g := by
  rw [bettiTensor, ← piKVec_map, bettiTensor]
  simp_rw [← map_bet p φ]
  congr 1
  ext
  simp only [Function.comp_apply, Series.coeff_eq, Series.map_apply]

end

section
variable (ι p R n)
open PiTensorProduct

/-- Product basis of positive words. -/
def posMany : Module.Basis (Ix n ι) R (Ix n ι → R) :=
  (Basis.piTensorProduct (fun _ => (Series.positiveWordBasis R Bool n).map
    (Series.coeffEquivₗ R))).map piKVecEquiv

lemma posMany_eq (w : Ix n ι) :
    posMany ι R n w =
      bettiTensor R n (fun i => p.basis.wordPath p.one p.one (w i).val) := by
  simp only [posMany, Module.Basis.map_apply, Basis.piTensorProduct_apply, piKVecEquiv_tprod,
    bettiTensor, bet_def, p.basis.betti_wordPath_basis, Series.coeffEquivₗ_apply]

lemma span_bettiTensor :
    Submodule.span R (Set.range (bettiTensor (p := p) (ι := ι) R n)) = ⊤ := by
  apply top_unique
  rw [← (posMany ι R n).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨w,rfl⟩
  exact ⟨_, (posMany_eq ι p R n w).symm⟩

end

variable [DecidableEq ι]

lemma bettiTensor_test (p : Pole) {A B : Matrix μ (Ix n ι) R}
    (h : ∀ g : ι → Loop p, A *ᵥ bettiTensor R n g = B *ᵥ bettiTensor R n g) : A = B := by
  apply toLin'.injective
  apply LinearMap.ext_on (span_bettiTensor ι p R n)
  rintro _ ⟨g,rfl⟩; exact h g

variable (n)

/-- Deck group representation. -/
def rho : LoopFamily p ι →* GL (Ix n ι) ℤ where
  toFun g := tensorFamily (fun i => rho1 n (g (i,false)) (g (i,true)))
  map_one' := by
    simp only [Pi.one_apply, rho1_one]
    exact map_one tensorFamily
  map_mul' := by
    intro g h
    simp only [Pi.mul_apply, rho1_mul]
    exact tensorFamily_mul ..

lemma rho_apply (g : LoopFamily p ι) :
    rho n g = tensorFamily (fun i => rho1 n (g (i,false)) (g (i,true))) := rfl

lemma gradedScaling_rho (g : LoopFamily p ι) : GradedScaling deg 1 (rho n g).val :=
  GradedScaling.kron (fun _ => gradedScaling_rho1 n _ _)

lemma rho_bettiTensor (R : Type*) [CommRing R] (g : LoopFamily p ι) (l) :
    (rho n g).val.map (Int.castRingHom R) *ᵥ bettiTensor R n l =
      bettiTensor R n (fun i => g (i,true) * l i * (g (i,false))⁻¹) := by
  simp only [rho_apply, tensorFamily_val, ← piKronecker_map, bettiTensor, piKronecker_mulVec, rho1_bet]

/-- Product comparison matrix. -/
def cmp (t : Site p ι) : GL (Ix n ι) ℂ :=
  tensorFamily (fun i => cmp1 n (t (i,false)) (t (i,true)))

lemma gradedScaling_cmp (t : Site p ι) : GradedScaling deg tatePeriod (cmp n t).val :=
  GradedScaling.kron (fun _ => gradedScaling_cmp1 n _ _)

lemma cmp_twist (t : Site p ι) (g) :
    cmp n (t.twist g) =
      cmp n t * GeneralLinearGroup.map (Int.castRingHom ℂ) (rho n g) := by
  simp only [cmp, Site.twist, cmp1_twist, tensorFamily_mul, rho_apply, map_tensorFamily]

end OAI.NumberTheory.Transcendence.Schanuel.Holonomy
