module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology
public import OAI.NumberTheory.Transcendence.Cell.RelativePeriods
import OAI.NumberTheory.Transcendence.Geo.QC.SpreadBasis

/-!
# Period calculations

Uses/adapts the existing project throughout. In particular:
* `OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.TestCharts.DeRham.PeriodN` (core)
* `Geo.Deligne.PeriodOps`
* Frame readings as in `IteratedPeriods.FrameComparison`
* `OAI.NumberTheory.Transcendence.IteratedPeriods.Legendre.GlobalProof` for vertical pullback
* `OAI.NumberTheory.Transcendence.IteratedPeriods.KGlobal.Frames` for connecting.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Module

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open Cell Geo

variable {A B : Type} [CommRing A] [CommRing B]
    {X : Cell (SchFT A)} {Y : Cell (SchFT B)} {i j : ℤ}
    {n l : Type}
    {s : A →+* ℂ} {t : B →+* ℂ}

lemma cast_basis [HBFinite] {pt : (Sp A).pt ℂ} (b : Basis n ℚ (X.HB pt ℚ i)) :
    FormsBasis ℂ (X.castB pt i ℚ ℂ ∘ b) :=
  ⟨X.castBasis pt i ℚ ℂ b, funext (X.castBasis_apply pt i ℚ ℂ b)⟩

variable [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]

lemma FitsPeriod.expresses {b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)}
    {d : n → X.HN i} {P : GL n ℂ}
    (h : FitsPeriod _ b d P) :
    Expresses P.val (X.periodN s i ∘ d) (X.castB (Sp.pt s) i ℚ ℂ ∘ b) := by
  constructor
  intro k
  have u := h (.id ℂ) _ (hol_pt_comp (RingHom.id_comp s)) (X.isCart_bc (Sp.map s)) k
  rw [← pullB_periodN_bc] at u
  exact ((X.isCart_bc _).bijective_pullB _ _ _).injective u.symm

lemma period_along [Comparison] {σ : A →+* B}
    (u : Along Y X (Sp.map σ))
    (e : (Sp.map σ).pt (Sp.pt t) = Sp.pt s) (v : X.HN i) :
    Y.periodN t i (u.pullN i v) = u.pullB ℂ i e (X.periodN s i v) := by
  have h : t.comp σ = s := Sp.ptEquiv.symm.injective ((hol_pt_comp rfl).symm.trans e)
  exact u.periodN_pullN h v

lemma FitsPeriod.of_expresses [Comparison]
    {b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)}
    {d : n → X.HN i} {P : GL n ℂ}
    (h : Expresses P.val (X.periodN s i ∘ d) (X.castB (Sp.pt s) i ℚ ℂ ∘ b)) :
    FitsPeriod _ b d P := by
  intro K _ t σ Y u e _ k
  rw [← periodN_field, period_along _ e]
  exact congrArg _ (h.eq k).symm

lemma FitsPeriod.unique [HBFinite] {pt : (Sp A).pt ℂ}
    {b : Basis n ℚ (X.HB pt ℚ i)}
    {d : n → X.HN i} {P Q : GL n ℂ}
    (h : FitsPeriod pt b d P) (k : FitsPeriod pt b d Q) :
    P = Q := by
  obtain ⟨s, rfl⟩ : ∃ s, Sp.pt s = pt := ⟨_, Sp.pt_toRingHom pt⟩
  exact Units.ext (h.expresses.unique k.expresses (cast_basis _).linearIndependent)

lemma period_exists [Comparison]
    (hs : IsBC s (X.periodN s i))
    (b : Basis n ℚ (X.HB (Sp.pt s) ℚ i))
    (d : Basis n A (X.HN i)) :
    ∃! P, FitsPeriod _ b d P := by
  have h := (d.formsBasis.map_bc hs).expresses (cast_basis b)
  exact existsUnique_of_exists_of_unique ⟨_, FitsPeriod.of_expresses h⟩ fun _ _ => FitsPeriod.unique

lemma FitsPeriod.frames [HBFinite] [Frames.PeriodBC]
    {pt : (Sp A).pt ℂ}
    {b : Basis n ℚ (X.HB pt ℚ i)}
    {d : n → X.HN i} {P : GL n ℂ}
    (h : FitsPeriod pt b d P)
    {K : Type} [Field K] {t : K →+* ℂ} {σ : A →+* K}
    {Y : Cell (SchFT K)} {u : Along Y X (Sp.map σ)}
    (hu : u.IsCart) (e : (Sp.map σ).pt (Sp.pt t) = pt)
    (r : Y.Frames t i n)
    (hb : ∀ k, u.pullB ℚ i e (b k) = r.b k)
    (hd : ∀ k, Y.fromN i (u.pullN i (d k)) = r.d k) :
    P = r.period⁻¹ := by
  have hm : Expresses P.val r.dc r.bc := by
    constructor
    intro k
    have f := h t u e hu k
    rw [betti_along e hb, hd] at f
    exact f.symm
  exact Units.ext (hm.unique r.expresses_period_inv r.formsBasis_bc.linearIndependent)

lemma FitsPeriod.square [HBFinite]
    {b : Basis n ℚ (X.HB (Sp.pt s) ℚ i)}
    {b' : Basis l ℚ (Y.HB (Sp.pt t) ℚ j)}
    {d : n → X.HN i} {d' : l → Y.HN j}
    {P : GL n ℂ} {P' : GL l ℂ}
    (h : FitsPeriod _ b d P)
    (h' : FitsPeriod _ b' d' P')
    {g : X.HB (Sp.pt s) ℚ i → Y.HB (Sp.pt t) ℚ j} {f : X.HN i → Y.HN j}
    {β : Matrix l n ℚ} {D : Matrix l n B}
    (hβ : Expresses β (g ∘ b) b') (hD : Expresses D (f ∘ d) d')
    (L : X.HB (Sp.pt s) ℂ i →ₗ[ℂ] Y.HB (Sp.pt t) ℂ j)
    (gL : ∀ v, Y.castB _ j ℚ ℂ (g v) = L (X.castB _ i ℚ ℂ v))
    (fL : ∀ v, Y.periodN t j (f v) = L (X.periodN s i v)) :
    P'.val * D.map t = β.map (algebraMap ℚ ℂ) * P.val :=
  (h.expresses.map L).square h'.expresses
    ((hD.mapₛₗ (Y.periodN t j)).congr_left fun _ => fL _)
    ((hβ.mapₛₗ (Y.coeffS _ j (algebraMap ℚ ℂ))).congr_left fun _ => gL _)
    (cast_basis _).linearIndependent

variable [Comparison]

lemma period_delta
    {Z : Cell (SchFT A)} (f : X ⟶ Z)
    (s : A →+* ℂ) (h : i + 1 = j) (v : X.HN i) :
    (cone f).periodN s j (coneδ (N A) f h v)
      = δB (Sp.pt s) ℂ f h (X.periodN s i v) := by
  have c := Along.comm_bc (Sp.map s) f
  apply (((X.isCart_bc _).cone (Z.isCart_bc _) c).bijective_pullB ℂ j
    (hol_pt_comp (RingHom.id_comp s))).injective
  rw [Along.pullB_periodN_complex, ← Along.δB_pullB, Along.pullB_periodN_complex,
    ← period_δD, δD_fromN]
  refine congrArg _ (congrArg _ ?_)
  exact (DFunLike.congr_fun ((Along.coneLES_pull (Nbase s) c).comm_δ h) v).symm

lemma period_pull {Z : Cell (SchFT A)} (f : Z ⟶ X) (s : A →+* ℂ) (v : X.HN i) :
    Z.periodN s i (pullN i f v) = pullB (Sp.pt s) ℂ i f (X.periodN s i v) := by
  rw [← Along.pullN_vert]
  exact (Along.periodN_pullN (RingHom.comp_id s) _ _).trans
    (by rw [Along.pullB_cast _ _ (Scheme.pt.pt_id _), Along.pullB_vert])

/-! ### Constructing DRCoho -/

-- As in Lift.Curve etc.
lemma period_bc
    (bc : IsBC s ((X.bc (Sp.map s)).pullN i))
    (field : Function.Bijective ((X.bch (Sp.map s)).fromN i)) :
    IsBC s (X.periodN s i) :=
  let t := ((X.isCart_bc _).pullBEquiv ℂ i (hol_pt_comp (RingHom.id_comp s))).symm
  ((IsBC.iff_bijective_id t.toLinearMap).mpr t.bijective).comp
    (((X.bch (Sp.map s)).isBC_period (.id ℂ) i).comp
      (((IsBC.iff_bijective_id _).mpr field).comp bc))

lemma DRCoho.period_bc (h : DRCoho X i) (s : A →+* ℂ) :
    IsBC s (X.periodN s i) :=
  GeometricFamilies.period_bc (h.bc (X.isCart_bc _)) (h.field (.id ℂ) (X.isCart_bc _))

open scoped TensorProduct

lemma drcoho
    (fin : Module.Finite A (X.HN i)) (proj : Projective A (X.HN i))
    (bc : ∀ {B : Type} [CommRing B] {t : A →+* B} {Y : Cell (SchFT B)}
      {u : Y.Along X (Sp.map t)}, u.IsCart → IsBC t (u.pullN i))
    (field : ∀ {K : Type} [Field K] (_ : K →+* ℂ) {t : A →+* K} {Y : Cell (SchFT K)}
      {u : Y.Along X (Sp.map t)}, u.IsCart → Function.Bijective (Y.fromN i)) :
    DRCoho X i := by
  have h (s : A →+* ℂ) : IsBC s (X.periodN s i) :=
    period_bc (bc (X.isCart_bc _)) (field (.id ℂ) (X.isCart_bc _))
  refine ⟨fin, proj, bc, field, ?_, ?_⟩
  · intro n _ _ pt b d
    obtain ⟨s, rfl⟩ : ∃ s, Sp.pt s = pt := ⟨_, Sp.pt_toRingHom pt⟩
    exact period_exists (h s) b d
  · intro n _ s b
    let p := RingHom.ker s
    have : p.IsPrime := RingHom.ker_isPrime s
    let R := Localization.AtPrime p
    have := Module.finitePresentation_of_projective A (X.HN i)
    have : Module.Free R (R ⊗[A] X.HN i) := Module.free_of_flat_of_isLocalRing
    have loc : Localizes (algebraMap A R) p.primeCompl := by
      unfold Localizes
      rw [toAlgebra_algebraMap]
      exact inferInstanceAs (IsLocalization p.primeCompl R)
    obtain ⟨r, hr, a⟩ := (IsBC.tensor A R (X.HN i)).spread_basis loc
      (Module.Free.chooseBasis R _)
    have ne : s r ≠ 0 := hr
    obtain ⟨v, -⟩ := a s (isUnit_iff_ne_zero.mpr ne) _ (h s)
    refine ⟨r, ne, ?_⟩
    intro B _ t Y u hu ht
    obtain ⟨w, -⟩ := a t ht _ (bc hu)
    exact ⟨w.reindex (v.indexEquiv (X.castBasis _ _ _ _ b))⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
