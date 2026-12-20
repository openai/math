module

public import Mathlib.RingTheory.Localization.Basic

/-!
# Frames for completed or weakly completed de Rham cohomology

Common parameter record for several models. No DVR or field hypothesis
at this layer. For an algebra `τ : O → A`, the prescription is:
weak p-adic completion over coefficients `F.S τ`, then invert `F.den`.
The result is a `K`-algebra. This subsumes:

* full p-adic completion, by letting coefficients range through all
  elements of A (flag `full`);
* weak completion with coefficients in a specified subring of O;
* the algebraic mode (`p = 0`), just localization.

Each can be used integrally (`den = ⊥`, `K = O`) or not.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

structure Frame (O K : Type) [CommRing O] [CommRing K] where
  p : ℕ
  coeff : Subring O
  full : Prop
  den : Submonoid O
  ι : O →+* K
  loc : letI := ι.toAlgebra; IsLocalization den K

namespace Frame

variable {O O' O'' K K' K'' A B : Type} [CommRing O] [CommRing O'] [CommRing O'']
  [CommRing K] [CommRing K'] [CommRing K''] [CommRing A] [CommRing B]
  (F : Frame O K) (G : Frame O' K')

lemma ι_unit (x : F.den) : IsUnit (F.ι x) := by
  let := F.ι.toAlgebra
  have : IsLocalization F.den K := F.loc
  exact IsLocalization.map_units K x

lemma ι_ext {f g : K →+* A} (h : f.comp F.ι = g.comp F.ι) : f = g := by
  let := F.ι.toAlgebra
  have : IsLocalization F.den K := F.loc
  exact IsLocalization.ringHom_ext F.den h

def ιLift (f : O →+* A) (h : ∀ x : F.den, IsUnit (f x)) : K →+* A :=
  letI := F.ι.toAlgebra
  have : IsLocalization F.den K := F.loc
  IsLocalization.lift h

@[simp] lemma ιLift_comp (f : O →+* A) (h : ∀ x : F.den, IsUnit (f x)) :
    (F.ιLift f h).comp F.ι = f := by
  let := F.ι.toAlgebra
  have : IsLocalization F.den K := F.loc
  exact RingHom.ext (IsLocalization.lift_eq h)

open Classical in
/-- Coefficient subring for weak completion. -/
def S (τ : O →+* A) : Subring A :=
  if F.full then ⊤ else F.coeff.map τ

lemma S_full (h : F.full) (τ : O →+* A) : F.S τ = ⊤ := by simp [S, h]
lemma S_weak (h : ¬ F.full) (τ : O →+* A) : F.S τ = F.coeff.map τ := by simp [S, h]

/-- A morphism of frames (compatibility conditions on the two scalar maps).
Contravariantly used traditional "maps of bases" in cohomology point the other way;
here scalar maps point forward, i.e. from the source of a map on cohomology.
-/
structure Compatible (σ : O →+* O') (μ : K →+* K') : Prop where
  comm : μ.comp F.ι = G.ι.comp σ
  dvd : G.p ∣ F.p
  full : F.full → G.full
  coeff : ¬ G.full → F.coeff.map σ ≤ G.coeff

lemma Compatible.id : F.Compatible F (.id _) (.id _) where
  comm := by simp
  dvd := dvd_refl _
  full h := h
  coeff _ := by simp

variable {F G} {σ : O →+* O'} {μ : K →+* K'}

lemma Compatible.comp {H : Frame O'' K''} {σ' μ'}
    (g : G.Compatible H σ' μ') (f : F.Compatible G σ μ) :
    F.Compatible H (σ'.comp σ) (μ'.comp μ) where
  comm := by
    rw [RingHom.comp_assoc, f.comm, ← RingHom.comp_assoc, g.comm, RingHom.comp_assoc]
  dvd := dvd_trans g.dvd f.dvd
  full h := g.full (f.full h)
  coeff h := by
    rw [← Subring.map_map, Subring.map_le_iff_le_comap]
    exact le_trans (f.coeff (mt g.full h)) (Subring.map_le_iff_le_comap.mp (g.coeff h))

lemma Compatible.map_le (c : F.Compatible G σ μ) {τ : O →+* A} {ν : O' →+* B}
    {f : A →+* B} (h : f.comp τ = ν.comp σ) :
    (F.S τ).map f ≤ G.S ν := by
  by_cases hb : G.full
  · rw [S_full _ hb]; exact le_top
  rw [S_weak _ hb, S_weak _ (mt c.full hb), Subring.map_map, h,
    ← Subring.map_map, Subring.map_le_iff_le_comap]
  exact le_trans (c.coeff hb) (Subring.map_le_iff_le_comap.mp le_rfl)

lemma Compatible.μ_unique {μ' : K →+* K'} (h : F.Compatible G σ μ)
    (h' : F.Compatible G σ μ') : μ = μ' :=
  F.ι_ext (h.comm.trans h'.comm.symm)

variable (F G)

/-- The associated algebraic frame, keeping localization. -/
def alg : Frame O K :=
  { F with p := 0, coeff := ⊥, full := False }

lemma alg_compatible (e : μ.comp F.ι = G.ι.comp σ) :
    F.alg.Compatible G σ μ where
  comm := e
  dvd := dvd_zero _
  full h := False.elim h
  coeff _ := by simp [alg]

lemma ofAlg : F.alg.Compatible F (.id _) (.id _) := F.alg_compatible F (by simp)

/-- Pass to full completion. -/
def completed : Frame O K := { F with full := True }

lemma compatible_completed (e : μ.comp F.ι = G.ι.comp σ) (d : G.p ∣ F.p) :
    F.Compatible G.completed σ μ where
  comm := e
  dvd := d
  full _ := trivial
  coeff h := (h trivial).elim

lemma toCompleted : F.Compatible F.completed (.id _) (.id _) :=
  F.compatible_completed F (by simp) (dvd_refl _)

/-- An integral frame. -/
def integral (p : ℕ) (coeff : Subring O) (full : Prop) : Frame O O where
  p := p
  coeff := coeff
  full := full
  den := ⊥
  ι := RingHom.id _
  loc := by
    let := (RingHom.id O).toAlgebra
    exact IsLocalization.of_le_isUnit_of_bijective (by simp [Algebra.algebraMapSubmonoid])
      Function.bijective_id

def unloc : Frame O O := integral F.p F.coeff F.full

lemma ofUnloc : F.unloc.Compatible F (.id _) F.ι where
  comm := by simp [unloc, integral]
  dvd := dvd_refl _
  full h := h
  coeff _ := by simp [unloc, integral]

variable {F G}

lemma Compatible.unloc (h : F.Compatible G σ μ) :
    F.unloc.Compatible G.unloc σ σ where
  comm := by simp [Frame.unloc, integral]
  dvd := h.dvd
  full := h.full
  coeff := h.coeff

lemma Compatible.alg (h : F.Compatible G σ μ) :
    F.alg.Compatible G.alg σ μ :=
  F.alg_compatible _ h.comm

lemma Compatible.completed (h : F.Compatible G σ μ) :
    F.completed.Compatible G.completed σ μ :=
  F.completed.compatible_completed _ h.comm h.dvd

end Frame
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
