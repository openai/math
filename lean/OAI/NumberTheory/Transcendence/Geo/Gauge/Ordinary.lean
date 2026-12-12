module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Complex
public import OAI.NumberTheory.Transcendence.Geo.Betti.CoeffH

/-! # Action of a gauge on ordinary cohomology -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Module Function Cell Betti

variable {K : Type} [Field K] {s : K →+* ℂ} [HBFinite] {X Y : SchFT K}
  {i j k : ℤ} {n : Type}

namespace Cell

omit [HBFinite] in
section
variable {S : Scheme.{0}} {X Y : SFT S} (s : S.pt ℂ) (R : Type) [CommRing R]

lemma singleB_castB (A : Type) [CommRing A] [Algebra R A] (x) :
    singleB s A i X ((single X).castB s i R A x) =
      extendH R A _ i (singleB s R i X x) :=
  singleS_postS (SFT.anFunctor s) R (algebraMap R A).toAddMonoidHom x

lemma singleB_crossB (h : i+j=k) (x) (y) :
    singleB s R k (X ⊗ Y)
      (pullB s R (X := single (X ⊗ Y)) (Y := single X ⊗ single Y) k
        (tensorSingleIso (MonoidalCategory.tensor (SFT S)) X Y).inv
        (crossB s R h x y)) =
    cupH h
      (pullH R ((fst X Y).an s) i (singleB s R i X x))
      (pullH R ((snd X Y).an s) j (singleB s R j Y y)) :=
  singleS_crossS (SFT.anFunctor s) R h x y

end

def ordinaryBasis (X : SchFT K) (s : K →+* ℂ) (i : ℤ) (b : (single X).BBasis s i n) :
    Basis n ℂ (cohom ℂ (X.pt (Sp.pt s)) i) :=
  ((single X).castBasis (Sp.pt s) i ℚ ℂ b).map (singleB (Sp.pt s) ℂ i X)

lemma ordinaryBasis_apply (b : (single X).BBasis s i n) (j : n) :
    ordinaryBasis X s i b j =
      extendH ℚ ℂ _ i (singleB (Sp.pt s) ℚ i X (b j)) := by
  rw [ordinaryBasis, Basis.map_apply, castBasis_apply, singleB_castB]

end Cell

namespace BaseGauge

variable (g : BaseGauge s)

/-- Gauge action on singular cohomology, transported from the single cell. -/
def ordinary (X : SchFT K) (i : ℤ) :
    End ℂ (cohom ℂ (X.pt (Sp.pt s)) i) :=
  (singleB (Sp.pt s) ℂ i X).conj (g.actB (single X) i)

lemma ordinary_singleB (x) :
    g.ordinary X i (singleB (Sp.pt s) ℂ i X x) =
      singleB (Sp.pt s) ℂ i X (g.actB (single X) i x) := by
  simp [ordinary, LinearEquiv.conj_apply]

lemma ordinary_pull (f : X ⟶ Y) (x) :
    g.ordinary X i (pullH ℂ (f.an (Sp.pt s)) i x) =
      pullH ℂ (f.an (Sp.pt s)) i (g.ordinary Y i x) := by
  obtain ⟨x,rfl⟩ := (singleB (Sp.pt s) ℂ i Y).surjective x
  rw [← singleB_pullB, ordinary_singleB, actB_pull, singleB_pullB, ordinary_singleB]

lemma ordinary_cross (h : i+j=k) (x) (y) :
    g.ordinary (X ⊗ Y) k (cupH h
      (pullH ℂ ((fst X Y).an (Sp.pt s)) i x)
      (pullH ℂ ((snd X Y).an (Sp.pt s)) j y)) =
    cupH h
      (pullH ℂ ((fst X Y).an (Sp.pt s)) i (g.ordinary X i x))
      (pullH ℂ ((snd X Y).an (Sp.pt s)) j (g.ordinary Y j y)) := by
  obtain ⟨x,rfl⟩ := (singleB (Sp.pt s) ℂ i X).surjective x
  obtain ⟨y,rfl⟩ := (singleB (Sp.pt s) ℂ j Y).surjective y
  rw [← singleB_crossB, ordinary_singleB, actB_pull, actB_cross, singleB_crossB,
    ordinary_singleB, ordinary_singleB]

lemma ordinary_cup (h : i+j=k) (x) (y) :
    g.ordinary X k (cupH h x y) = cupH h (g.ordinary X i x) (g.ordinary X j y) := by
  have hxy := congrArg (pullH ℂ ((lift (𝟙 X) (𝟙 X)).an (Sp.pt s)) k)
    (g.ordinary_cross (X := X) (Y := X) h x y)
  simpa only [← ordinary_pull, pullH_cupH, ← pullH_comp_apply, ← SFT.comp_an, lift_fst,
    lift_snd, SFT.id_an, pullH_id, LinearMap.id_apply] using hxy

lemma ordinary_const (X : SchFT K) (c : ℂ) :
    g.ordinary X 0 (constClass _ c) = constClass _ c := by
  have hunit : g.ordinary (𝟙_ _) 0 = LinearMap.id := by
    unfold ordinary
    have : g.actB (single (𝟙_ _)) 0 = LinearMap.id := g.actB_unit
    ext x
    simp [LinearEquiv.conj_apply, this]
  rw [← pullH_constClass ℂ ((toUnit X).an (Sp.pt s)) c, ordinary_pull, hunit, LinearMap.id_apply]

lemma ordinary_Gm (x) :
    g.ordinary (Gm K) 1 x = g.chi • x := by
  obtain ⟨x,rfl⟩ := (singleB (Sp.pt s) ℂ 1 (Gm K)).surjective x
  rw [ordinary_singleB, actB_Gm, map_smul]

lemma toMatrix_ordinary [DecidableEq n] [Fintype n] (b : (single X).BBasis s i n) :
    LinearMap.toMatrix (ordinaryBasis X s i b) (ordinaryBasis X s i b) (g.ordinary X i) =
      g.matrix (single X) i b := by
  rw [← matrix_actB]
  ext j k
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ordinaryBasis,
    Basis.map_apply, ordinary_singleB, Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

lemma ordinary_bijective_iff :
    Bijective (g.ordinary X i) ↔ Bijective (g.act (single X) i) := by
  rw [← actB_bijective_iff]
  let e := singleB (Sp.pt s) ℂ i X
  rw [← Bijective.of_comp_iff _ e.bijective, ← e.bijective.of_comp_iff' (g.actB (single X) i)]
  exact iff_of_eq (congrArg Bijective (funext g.ordinary_singleB))

lemma one_ordinary :
    (1 : BaseGauge s).ordinary X i = LinearMap.id := by
  ext x
  obtain ⟨x,rfl⟩ := (singleB (Sp.pt s) ℂ i X).surjective x
  rw [ordinary_singleB, one_actB]
  rfl

lemma mul_ordinary (h : BaseGauge s) :
    (g*h).ordinary X i = g.ordinary X i ∘ₗ h.ordinary X i := by
  ext x
  obtain ⟨x,rfl⟩ := (singleB (Sp.pt s) ℂ i X).surjective x
  rw [LinearMap.comp_apply, ordinary_singleB, mul_actB, ordinary_singleB, ordinary_singleB]
  rfl

end BaseGauge

lemma Gauge.bijective_ordinary (g : Gauge s) (X : SchFT K) (i : ℤ) :
    Bijective (g.ordinary X i) :=
  g.ordinary_bijective_iff.mpr (g.bijective ..)

end OAI.NumberTheory.Transcendence
