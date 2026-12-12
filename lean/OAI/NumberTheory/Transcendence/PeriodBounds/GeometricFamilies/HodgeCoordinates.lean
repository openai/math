module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Fibers
public import OAI.NumberTheory.Transcendence.IteratedPeriods.CohomologyFamily
public import OAI.NumberTheory.Transcendence.Lefschetz.CoeffB

/-!
# Fiber MHS coordinates over arbitrary bases

Versions of FamilyCalibration machinery for arbitrary fibers (reusing
CohomologyFiber; nothing new here). Used to align MHS data through families
and changes of base, and to read limiting MHS into and out of cohomology.

Adapts earlier code throughout (especially OAI.NumberTheory.Transcendence.IteratedPeriods).
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Module

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open Groups OAI.NumberTheory.Transcendence.IteratedPeriods Cell

variable {S T : Scheme.{0}} {X : Cell (SFT S)} {Y : Cell (SFT T)}
  {s : S.pt ℂ} {t : T.pt ℂ} {i : ℤ}
  {n m : Type} [Fintype n] [Fintype m]

/-- As `betti`, on schemes. -/
def readout (b : Basis n ℚ (X.HB s ℚ i)) : (n → ℂ) →ₗ[ℂ] X.HB s ℂ i :=
  Fintype.linearCombination ℂ (fun j => X.castB s i ℚ ℂ (b j))

variable [DecidableEq n] [DecidableEq m]

structure Tags (s : S.pt ℂ) (b : Basis n ℚ (X.HB s ℚ i)) (M : MHS n) : Prop where
  W (w : ℤ) : M.W w = (CohomologyFiber.W X s i w).comap (readout b)
  F (p : ℤ) : M.F p = (CohomologyFiber.F X s i p).comap (readout b)

class Tagging : Prop where
  tags {S : Scheme.{0}} {X : Cell (SFT S)} {n : Type} [Fintype n] [DecidableEq n]
    {s : S.pt ℂ} {i : ℤ} (b : Basis n ℚ (X.HB s ℚ i)) : ∃ M, Tags s b M
  fits_iff {A : Type} [CommRing A] {X : Cell (SchFT A)} {n : Type}
    [Fintype n] [DecidableEq n] {s : (Sp A).pt ℂ} {i : ℤ} {b : Basis n ℚ (X.HB s ℚ i)}
    {M : MHS n} : FitsMHS s b M ↔ Tags s b M
  pull {S T : Scheme.{0}} {X : Cell (SFT S)} {Y : Cell (SFT T)}
    {s : S.pt ℂ} {t : T.pt ℂ} {u : T ⟶ S} (f : Along Y X u)
    (h : u.pt t = s) (i p : ℤ) :
    CohomologyFiber.W X s i p ≤ (CohomologyFiber.W Y t i p).comap (f.pullB ℂ i h) ∧
    CohomologyFiber.F X s i p ≤ (CohomologyFiber.F Y t i p).comap (f.pullB ℂ i h)

variable {u : T ⟶ S} {f : Along Y X u} {h : u.pt t = s}
  {b : Basis n ℚ (X.HB s ℚ i)} {c : Basis m ℚ (Y.HB t ℚ i)}
  {U : Matrix m n ℚ} {M : MHS n} {N : MHS m}

section
omit [DecidableEq n] [DecidableEq m]

lemma readout_bijective [HBFinite] (b : Basis n ℚ (X.HB s ℚ i)) :
    Function.Bijective (readout b) :=
  (((X.castBasis s i ℚ ℂ b).formsBasis).congr
    (X.castBasis_apply s i ℚ ℂ b)).bijective_linearCombination

lemma readout_apply (b : Basis n ℚ (X.HB s ℚ i)) (v : n → ℂ) :
    readout b v = ∑ j, v j • X.castB s i ℚ ℂ (b j) := rfl

lemma readout_pull (e : Expresses U (fun j => f.pullB ℚ i h (b j)) c) (v : n → ℂ) :
    readout c (U.map (algebraMap ℚ ℂ) *ᵥ v) =
    f.pullB ℂ i h (readout b v) := by
  have a := (e.mapₛₗ (Y.coeffB t i (algebraMap ℚ ℂ))).congr_left
    (fun j => f.coeffB_pullB i h _ (b j))
  rw [readout_apply, readout_apply, map_sum]
  simp_rw [map_smul]
  exact (a.mulVec v).symm

end

namespace Tags

lemma uniq (bM : Tags s b M) {M' : MHS n} (bM' : Tags s b M') : M = M' :=
  MHS.ext (funext fun j => by rw [bM.W,bM'.W]) (funext fun j => by rw [bM.F,bM'.F])

variable [Tagging]

lemma along (bM : Tags s b M) (cN : Tags t c N)
    (e : Expresses U (fun j => f.pullB ℚ i h (b j)) c) :
    M.IsHom N (U.map (algebraMap ℚ ℂ)) where
  rat _σ g := Matrix.ext fun _ _ => g _
  map_W j := by
    rw [bM.W,cN.W]
    rintro _ ⟨v,vw,rfl⟩
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, readout_pull e]
    exact Tagging.pull f h i j |>.1 vw
  map_F j := by
    rw [bM.F,cN.F]
    rintro _ ⟨v,vw,rfl⟩
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply, readout_pull e]
    exact Tagging.pull f h i j |>.2 vw

lemma shift {b' : Basis m ℚ (X.HB s ℚ i)}
    (bM : Tags s b M) (b'N : Tags s b' N) (e : Expresses U b b') :
    M.IsHom N (U.map (algebraMap ℚ ℂ)) := by
  apply bM.along (f := .id X) (h := _) b'N
  rw [Along.pullB_id]
  exact e

end Tags
end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
