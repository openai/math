module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Panels
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Expresses

/-!
# CohomologyFiberLaws: reading cohomology fibers

API used to construct and read geometric systems in §8.

* Fiber comparison functorial for Along and connecting morphisms.
* For a good family over a smooth affine: de Rham vector bundle
  with base change and actual period matrices.
* Flatness of the weight filtration (here, in a marking).

See also the log description and filtered connection elsewhere.

Uses/adapts the existing project throughout. E.g. as in `GeometricFamilies.Fiber`,
and IteratedPeriods for proper-cell variations, etc.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Module

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open Groups MarkedSystems

section

variable {A B : Type} [CommRing A] [CommRing B]
variable {X : Cell (SchFT A)} {Y : Cell (SchFT B)} {i j : ℤ}

/-- MHS and period compatibility of matrices, for use with maps
of Betti and de Rham cohomology.
No freeness hypothesis; periods apply whenever computed as specified
in both source and target. Here we test `f,g` only on basis vectors
(respectively the given `d`-vectors). Use with maps such as pullbacks,
not as a linearity specification on arbitrary functions. -/
structure Keeps (s : A →+* ℂ) (t : B →+* ℂ)
    (f : X.HB (Sp.pt s) ℚ i → Y.HB (Sp.pt t) ℚ j)
    (g : X.HN i → Y.HN j) : Prop where
  mhs {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
    {b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)} {b' : Basis l ℚ (Y.HB (Sp.pt t) ℚ j)}
    {M : MHS n} {M' : MHS l} {β : Matrix l n ℚ}
    (h : FitsMHS _ b M) (h' : FitsMHS _ b' M') :
    Expresses β (f ∘ b) b' → M.IsHom M' (β.map (algebraMap ℚ ℂ))
  period {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
    {b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)} {b' : Basis l ℚ (Y.HB (Sp.pt t) ℚ j)}
    {d : n → X.HN i} {d' : l → Y.HN j} {P : GL n ℂ} {P' : GL l ℂ}
    {β : Matrix l n ℚ} {D : Matrix l n B}
    (h : FitsPeriod _ b d P) (h' : FitsPeriod _ b' d' P') :
    Expresses β (f ∘ b) b' → Expresses D (g ∘ d) d' →
      P'.val * D.map t = β.map (algebraMap ℚ ℂ) * P.val

/-- Properties of a good-model de Rham vector bundle. -/
structure DRCoho (X : Cell (SchFT A)) (i : ℤ) : Prop where
  finite : Module.Finite A (X.HN i)
  projective : Projective A (X.HN i)
  bc {B : Type} [CommRing B] {t : A →+* B} {Y : Cell (SchFT B)}
    {u : Cell.Along Y X (Sp.map t)} (hu : u.IsCart) :
    IsBC t (u.pullN i)
  field {K : Type} [Field K] (s : K →+* ℂ)
    {t : A →+* K} {Y : Cell (SchFT K)}
    {u : Cell.Along Y X (Sp.map t)} (hu : u.IsCart) :
    Function.Bijective (Y.fromN i)
  period {n : Type} [DecidableEq n] [Fintype n]
    {pt : (Sp A).pt ℂ}
    (b : Basis n ℚ (X.HB pt ℚ i))
    (d : Basis n A (X.HN i)) :
    ∃! P, FitsPeriod pt b d P
  local_basis {n : Type} [Fintype n]
    (s : A →+* ℂ)
    (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)) :
    ∃ r, s r ≠ 0 ∧
      ∀ {B : Type} [CommRing B] {t : A →+* B} {Y : Cell (SchFT B)}
        {u : Cell.Along Y X (Sp.map t)} (_ : u.IsCart),
        IsUnit (t r) → Nonempty (Basis n B (Y.HN i))

end

/-- Packet: fibers, vector bundle, weight transport. -/
class CohomologyFiberLaws : Prop where
  mhs {A : Type} [CommRing A] {X : Cell (SchFT A)} {i : ℤ}
    {n : Type} [DecidableEq n] [Fintype n] {pt : (Sp A).pt ℂ}
    (b : Basis n ℚ (X.HB pt ℚ i)) :
    ∃! M, FitsMHS pt b M

  along {A B : Type} [CommRing A] [CommRing B]
    {X : Cell (SchFT A)} {Y : Cell (SchFT B)} (i : ℤ)
    (s : A →+* ℂ) (t : B →+* ℂ)
    {σ : A →+* B} (u : Cell.Along Y X (Sp.map σ))
    (e : (Sp.map σ).pt (Sp.pt t) = Sp.pt s) :
    Keeps s t (u.pullB ℚ i e) (u.pullN i)

  map {A : Type} [CommRing A]
    {X Y : Cell (SchFT A)} (i : ℤ)
    (s : A →+* ℂ) (u : Y ⟶ X) :
    Keeps s s (Cell.pullB _ ℚ i u) (Cell.pullN i u)

  delta {A : Type} [CommRing A]
    {X Y : Cell (SchFT A)} {i j : ℤ}
    (s : A →+* ℂ) (u : X ⟶ Y) (h : i + 1 = j) :
    Keeps s s (Cell.δB _ ℚ u h) (Cell.coneδ (Geo.N A) u h)

  bundle {k A : Type} [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (s : k →+* ℂ) {X : Cell (SchFT A)} (h : Compatible X) (i : ℤ) :
    DRCoho X i

  weight {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
    {X : Cell (SchFT H.A)} {i : ℤ}
    (hX : Compatible X)
    (m : Marking H n X i) (s t : H.Mark) {M M' : MHS n}
    (h : FitsMHS _ (m.b s) M) (h' : FitsMHS _ (m.b t) M') :
    M.W = M'.W

/-! ### Elementary compatibility -/

open Cell

section

variable {A B : Type} [CommRing A] [CommRing B]
    {X : Cell (SchFT A)} {Y : Cell (SchFT B)} {i : ℤ}
    {n : Type} [Fintype n] {x : (Sp A).pt ℂ} {y : (Sp B).pt ℂ}
    {b : Basis n ℚ (X.HB x ℚ i)} {b' : Basis n ℚ (Y.HB y ℚ i)}
    {σ : A →+* B} {u : Along Y X (Sp.map σ)}

lemma betti_along
    (e : (Sp.map σ).pt y = x)
    (hb : ∀ j, u.pullB ℚ i e (b j) = b' j)
    (v : n → ℂ) :
    u.pullB ℂ i e (betti b v) = betti b' v := by
  simp only [betti, Fintype.linearCombination_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg (_ • ·) ?_
  rw [← hb]
  exact (u.postS_pullB i e (algebraMap ℚ ℂ).toAddMonoidHom (b j)).symm

variable [DecidableEq n]

lemma FitsMHS.pull {M : MHS n}
    (h : FitsMHS x b M) (hu : u.IsCart)
    (e : (Sp.map σ).pt y = x)
    (hb : ∀ j, u.pullB ℚ i e (b j) = b' j) :
    FitsMHS y b' M := by
  intro k _ s t Z f p hf
  have g := (Sp.map_comp t σ).symm
  have z :
      (f.comp' u _ g).pullB ℂ i (Along.pt_comp' p e g) ∘ₗ betti b =
        f.pullB ℂ i p ∘ₗ betti b' := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Along.pullB_comp' ℂ i p e, betti_along e hb]
  rw [← z]
  exact h s _ (Along.pt_comp' p e g) (hf.comp' hu _ g)

lemma FitsPeriod.pull {P : GL n ℂ} {d : n → X.HN i} {d' : n → Y.HN i}
    (h : FitsPeriod x b d P) (hu : u.IsCart)
    (e : (Sp.map σ).pt y = x)
    (hb : ∀ j, u.pullB ℚ i e (b j) = b' j)
    (hd : ∀ j, u.pullN i (d j) = d' j) :
    FitsPeriod y b' d' P := by
  intro k _ s t Z f p hf j
  have g := (Sp.map_comp t σ).symm
  have h0 := h s _ (Along.pt_comp' p e g) (hf.comp' hu _ g) j
  rwa [Along.pullB_comp' ℂ i p e, Along.pullN_comp', hd, betti_along e hb] at h0

end

lemma CohomologyFiberLaws.remark [CohomologyFiberLaws] {H : Hall} {X : Cell (SchFT H.A)}
    (i : ℤ) {x y : H.Pt} (e : x = y) :
    Keeps (i := i) (j := i) (X := X) (Y := X)
      x.toRingHom y.toRingHom (Marking.remark e) id := by
  subst y
  have h := CohomologyFiberLaws.map i x.toRingHom (𝟙 X)
  have hx : Cell.pullN i (𝟙 X) = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    change ((Cell.pull (Geo.N H.A) (𝟙 X)).H i) v = v
    simp
  rw [pullB, pullS_id, hx] at h
  exact h

lemma Compatible.bundle [CohomologyFiberLaws] {H : Hall} {X : Cell (SchFT H.A)}
    (h : Compatible X) (i : ℤ) :
    DRCoho X i :=
  CohomologyFiberLaws.bundle (algebraMap H.E ℂ) h i

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
