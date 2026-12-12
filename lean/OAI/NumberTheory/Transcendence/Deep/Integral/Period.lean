module

public import OAI.NumberTheory.Transcendence.Deep.Integral.Et
public import OAI.NumberTheory.Transcendence.Deep.Et.Record
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PDAlg

/-!
# Recording periods as valuation-site cohomology classes

`PM.period` maps étale classes with period coefficients to valuation-site
cohomology with plus period coefficients, at finite precision. This feeds
the construction of the period map in that to give a class in integral
étale cohomology tensored up to period coefficients, it will suffice to
record its images under these `period` maps.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Deep

namespace PD

variable (p : ℕ) [Fact p.Prime]
variable (R : Type*) [CommRing R] [FontaineBase p R]

def zmod (L : ℕ∞) (n : ℕ) : ZMod (p^n) →+* PD p R L n := by
  let d := ringChar (PD p R L n)
  exact ZMod.castHom (show d ∣ p^n by rw [← CharP.cast_eq_zero_iff (PD p R L n) d,
    Nat.cast_pow, killed]) _

def φAlg (N : ℕ∞) : PD p R ⊤ N →ₐ[ℤ_[p]] PD p R ⊤ N where
  __ := φ
  commutes' := (whole _ _ _ _).map_zp _

@[simp] lemma φAlg_apply (N : ℕ∞) (x) : φAlg p R N x = φ x := rfl

end PD

namespace PM

attribute [local irreducible] tray TraySh.U TraySh.U.map TraySh.U.base
attribute [local irreducible] CxSh.Arrow.rg CxSh.sectionCx CxSh.god

variable (p : ℕ) [Fact p.Prime] (s : Cut) (n : ℕ)
variable {I J : Type*} [Category* I] [Category* J]
variable {G H : J ⥤ PairScheme} [Admissible p G] [Admissible p H]
variable {R A : Type} [CommRing R] [CommRing A] [FontaineBase p R] [FontaineBase p A]
variable (u : ValBase G R) (W : Cell J) (i : ℤ)

abbrev Periods (G : J ⥤ PairScheme) (R : Type) [CommRing R] [FontaineBase p R]
    (W : Cell J) (i : ℤ) :=
  PD p R s.len ⊤ ⊗[ℤ_[p]] W.ETZX (left G) p i

/-- Read a tensor via étale and valuation-site cohomology at finite precision. -/
def period : Periods p s G R W i →+ (vPlus p s n G).hcell W i :=
  (ét p s n u W i).comp (W.record (left G) i (PD.zmod p R s.len n)
    (PD.lower le_rfl le_top)).toAddMonoidHom

variable {W i}

lemma period_eq (x : Periods p s G R W i) :
    period p s n u W i x =
      ét p s n u W i (W.record (left G) i (PD.zmod p R s.len n)
        (PD.lower le_rfl le_top) x) := rfl

lemma period_tmul (a : PD p R s.len ⊤) (x : W.ETZX (left G) p i) :
    period p s n u W i (a ⊗ₜ[ℤ_[p]] x) =
      ét p s n u W i (PD.lower le_rfl (le_top : (n : ℕ∞) ≤ _) a •
        W.coeffEX (left G) i (PD.zmod p R s.len n) (x n)) := by
  rw [period_eq, Cell.record_tmul]

lemma period_one_tmul (x : W.ETZX (left G) p i) :
    period p s n u W i (1 ⊗ₜ[ℤ_[p]] x) =
      ((scalPlus p s n u).pre (PD.zmod p R s.len n)).fromEt (toEt G) W i (x n) := by
  rw [period_tmul, map_one, one_smul, CDGACoeffs.ConstMap.fromEt_pre,
    Cell.coeffEX_apply]
  rfl

lemma period_smul (a : PD p R s.len ⊤) (x : Periods p s G R W i) :
    period p s n u W i (a • x) =
      (scalPlus p s n u).act (PD.lower le_rfl le_top a) (period p s n u W i x) := by
  rw [period_eq, period_eq, Cell.record_smul, ét_smul]

lemma hpull_period {W' : Cell J} (f : W' ⟶ W) (x : Periods p s G R W i) :
    (vPlus p s n G).hpull f i (period p s n u W i x) =
      period p s n u W' i ((Cell.pullETZX (left G) p i f).baseChange _ x) := by
  rw [period_eq, period_eq, hpull_ét, Cell.pullEX_record]

lemma hpre_period (F : I ⥤ J) (X : Cell I) (x : Periods p s G R (X.map F) i) :
    (vPlus p s n G).hpre F X i (period p s n u _ i x) =
      period p s n (u.reindex F) X i
        ((X.mapETZX F (left G) p i).toLinearMap.baseChange _ x) := by
  rw [period_eq, period_eq, hpre_ét]
  exact congrArg (ét p s n (u.reindex F) X i)
    (Cell.mapEX_record (left G) i _ _ X F x)

lemma shift_period {d j : ℤ} (h : d + j = i)
    (x : Periods p s G R (W.shift d) i) :
    W.HShift (vPlus p s n G).cdga.cx.Rsections h (period p s n u _ i x) =
      period p s n u W j ((W.shiftETZX (left G) p h).toLinearMap.baseChange _ x) := by
  rw [period_eq, period_eq, shift_ét, Cell.shiftEX_record]

lemma period_pre (σ : A →+* R) (x : Periods p s G A W i) :
    period p s n (u.pre σ) W i x =
      period p s n u W i (tensorCoeff (PD.mapAlg p s.len ⊤ σ) x) := by
  rw [period_eq, period_eq, ét_pre,
    Cell.postEX_record _ _ _ _ _ (PD.zmod p R s.len n)
      (PD.lower le_rfl le_top) le_rfl _ (PD.mapAlg p s.len ⊤ σ)
      (fun _ => (PD.lower_map ..).symm)]

lemma pull_period' (η : H ⟶ G) (x : Periods p s G R W i) :
    (pullPlus p s n η).hcell W i (period p s n u W i x) =
      period p s n (u.pull η) W i ((W.natETZX p i (leftMap η)).baseChange _ x) := by
  rw [period_eq, period_eq, pull_ét', Cell.natEX_record]

lemma pull_period (η : G ⟶ H) (v : ValBase H A) (σ : A →+* R)
    (w : v.pull η = u.pre σ) (x : Periods p s H A W i) :
    (pullPlus p s n η).hcell W i (period p s n v W i x) =
      period p s n u W i (tensorCoeff (PD.mapAlg p s.len ⊤ σ)
        ((W.natETZX p i (leftMap η)).baseChange _ x)) := by
  rw [pull_period', w, period_pre]

variable {s n} in
lemma lower_period {t : Cut} {m : ℕ} (k : t ≤ s) (h : m ≤ n)
    (x : Periods p s G R W i) :
    (lowerPlus p G k h).hcell W i (period p s n u W i x) =
      period p t m u W i (tensorCoeff (PD.lowerAlg (Cut.len_mono k) le_rfl) x) := by
  rw [period_eq, period_eq, lower_ét,
    Cell.postEX_record _ _ _ _ _ (PD.zmod p R t.len m)
      (PD.lower le_rfl le_top) h _ (PD.lowerAlg (Cut.len_mono k) le_rfl)]
  intro a; rw [PD.lowerAlg_apply, PD.lower_lower, PD.lower_lower]

variable {n} in
lemma lower_period' {m : ℕ} (h : m ≤ n) (x : Periods p s G R W i) :
    (lowerPlus p G (le_refl s) h).hcell W i (period p s n u W i x) =
      period p s m u W i x := by
  have e : PD.lowerAlg (le_refl s.len) (le_refl ⊤) = AlgHom.id ℤ_[p] (PD p R s.len ⊤) :=
    AlgHom.ext (fun a => PD.lower_self a)
  rw [lower_period, e, tensorCoeff_id]

lemma φ_period (x : Periods p .coarse G R W i) :
    (φPlus p n G).hcell W i (period p .coarse n u W i x) =
      period p .coarse n u W i (tensorCoeff (PD.φAlg p R ⊤) x) := by
  rw [period_eq, period_eq, φ_ét,
    Cell.postEX_record _ _ _ _ _ (PD.zmod p R ⊤ n)
      (PD.lower le_rfl le_top) le_rfl _ (PD.φAlg p R ⊤) (fun _ => (PD.lower_φ ..).symm)]

end PM
end OAI.NumberTheory.Transcendence.Deep
