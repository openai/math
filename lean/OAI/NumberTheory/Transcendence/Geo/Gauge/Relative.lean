module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Ordinary
public import OAI.NumberTheory.Transcendence.Geo.Betti.RelativeCoeff
public import OAI.NumberTheory.Transcendence.Geo.Betti.PairCross

/-! # Action of a gauge on relative cohomology -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry CategoryTheory MonoidalCategory
open Module Function Cell Betti

variable {i j k : ℤ}

namespace Cell

section
variable {S : Scheme.{0}} {D X : SFT S} (s : S.pt ℂ) (R : Type) [CommRing R]

lemma pairB_castB (A : Type) [CommRing A] [Algebra R A] (a : D ⟶ X) (x) :
    pairB s A i a ((pair a).castB s i R A x) =
      relExtendH R A _ i (pairB s R i a x) :=
  pairS_postS (SFT.anFunctor s) R a (algebraMap R A).toAddMonoidHom x

end

end Cell

variable {K : Type} [Field K] {s : K →+* ℂ} [HBFinite] {D E X Y : SchFT K}
  {a : D ⟶ X} {b : E ⟶ Y} {n : Type}

namespace Cell

def relativeBasis (a : D ⟶ X) (s : K →+* ℂ) (i : ℤ) (c : (pair a).BBasis s i n) :
    Basis n ℂ (relCohom ℂ (a.an (Sp.pt s)) i) :=
  ((pair a).castBasis (Sp.pt s) i ℚ ℂ c).map (pairB (Sp.pt s) ℂ i a)

lemma relativeBasis_apply (c : (pair a).BBasis s i n) (j : n) :
    relativeBasis a s i c j =
      relExtendH ℚ ℂ _ i (pairB (Sp.pt s) ℚ i a (c j)) := by
  rw [relativeBasis, Basis.map_apply, castBasis_apply, pairB_castB]

end Cell

namespace BaseGauge

variable (g : BaseGauge s)

/-- Gauge action on relative singular cohomology, transported from the pair cell. -/
def relative (a : D ⟶ X) (i : ℤ) :
    End ℂ (relCohom ℂ (a.an (Sp.pt s)) i) :=
  (pairB (Sp.pt s) ℂ i a).conj (g.actB (pair a) i)

lemma relative_pairB (x) :
    g.relative a i (pairB (Sp.pt s) ℂ i a x) =
      pairB (Sp.pt s) ℂ i a (g.actB (pair a) i x) := by
  simp [relative, LinearEquiv.conj_apply]

lemma relative_pull {f : X ⟶ Y} {f' : D ⟶ E} (w : a ≫ f = f' ≫ b) (x) :
    g.relative a i (relPullH ℂ _ _ _ _ (SFT.an_comm (Sp.pt s) w) i x) =
      relPullH ℂ _ _ _ _ (SFT.an_comm (Sp.pt s) w) i (g.relative b i x) := by
  obtain ⟨x,rfl⟩ := (pairB (Sp.pt s) ℂ i b).surjective x
  rw [← pairB_pullB _ _ _ _ _ _ _ w.symm, relative_pairB, actB_pull, pairB_pullB,
    relative_pairB]

lemma relative_δ (a : D ⟶ X) (h : i+1=j) (x) :
    g.relative a j (δH ℂ (a.an (Sp.pt s)) h x) =
      δH ℂ (a.an (Sp.pt s)) h (g.ordinary D i x) := by
  obtain ⟨x,rfl⟩ := (singleB (Sp.pt s) ℂ i D).surjective x
  rw [← pairB_δB, relative_pairB, actB_δ, pairB_δB, ordinary_singleB]

lemma ordinary_π (x) :
    g.ordinary X i (πH ℂ (a.an (Sp.pt s)) i x) =
      πH ℂ (a.an (Sp.pt s)) i (g.relative a i x) := by
  obtain ⟨x,rfl⟩ := (pairB (Sp.pt s) ℂ i a).surjective x
  rw [πH_pairB, ordinary_singleB, actB_pull, relative_pairB, πH_pairB]

attribute [local implicit_reducible] SFT.prodFunctor

lemma actB_pullIso {V W : Cell (SchFT K)} (e : V ≅ W) (x) :
    g.actB V i (pullBIso (Sp.pt s) ℂ i e x) =
      pullBIso (Sp.pt s) ℂ i e (g.actB W i x) :=
  g.actB_pull e.hom x

lemma relative_pairRightB (x) :
    g.relative (SFT.prodMap (𝟙 X) b) i (pairRightB (Sp.pt s) ℂ i X b x) =
      pairRightB (Sp.pt s) ℂ i X b (g.actB (single X ⊗ pair b) i x) := by
  unfold pairRightB
  rw [LinearEquiv.trans_apply, relative_pairB, LinearEquiv.trans_apply, actB_pullIso]

lemma relative_extCupBRight (h : i+j=k) (x) (y) :
    g.relative (SFT.prodMap (𝟙 X) b) k (extCupBRight (Sp.pt s) X b h x y) =
      extCupBRight (Sp.pt s) X b h (g.ordinary X i x) (g.relative b j y) := by
  obtain ⟨x,rfl⟩ := (singleB (Sp.pt s) ℂ i X).surjective x
  obtain ⟨y,rfl⟩ := (pairB (Sp.pt s) ℂ j b).surjective y
  rw [← pairRightB_crossB, relative_pairRightB, actB_cross, pairRightB_crossB,
    ordinary_singleB, relative_pairB]

lemma relative_relCupRightH (h : i+j=k) (x) (y) :
    g.relative a k (relCupRightH h x y) =
      relCupRightH h (g.ordinary X i x) (g.relative a j y) := by
  have w : a ≫ SFT.pair (𝟙 X) (𝟙 X) =
      SFT.pair a (𝟙 D) ≫ SFT.prodMap (𝟙 X) a := by
    apply SFT.prod_ext <;> simp
  have he := congrArg (relPullH ℂ _ _ _ _ (SFT.an_comm (Sp.pt s) w) k)
    (g.relative_extCupBRight (X := X) (b := a) h x y)
  rw [← relative_pull g w] at he
  simpa only [extCupBRight_apply, relPullH_relCupRightH, relPullH_comp_apply,
    ← pullH_comp_apply, ← SFT.comp_an, SFT.pair_fst, SFT.pair_snd, SFT.id_an,
    pullH_id, relPullH_id, LinearMap.id_apply] using he

lemma toMatrix_relative [DecidableEq n] [Fintype n] (b : (pair a).BBasis s i n) :
    LinearMap.toMatrix (relativeBasis a s i b) (relativeBasis a s i b) (g.relative a i) =
      g.matrix (pair a) i b := by
  rw [← matrix_actB]
  ext j k
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, relativeBasis,
    Basis.map_apply, relative_pairB, Basis.map_repr, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply]

lemma relative_bijective_iff :
    Bijective (g.relative a i) ↔ Bijective (g.act (pair a) i) := by
  rw [← actB_bijective_iff]
  let e := pairB (Sp.pt s) ℂ i a
  rw [← Bijective.of_comp_iff _ e.bijective, ← e.bijective.of_comp_iff' (g.actB (pair a) i)]
  exact iff_of_eq (congrArg Bijective (funext g.relative_pairB))

lemma one_relative :
    (1 : BaseGauge s).relative a i = LinearMap.id := by
  ext x
  obtain ⟨x,rfl⟩ := (pairB (Sp.pt s) ℂ i a).surjective x
  rw [relative_pairB, one_actB]
  rfl

lemma mul_relative (h : BaseGauge s) :
    (g*h).relative a i = g.relative a i ∘ₗ h.relative a i := by
  ext x
  obtain ⟨x,rfl⟩ := (pairB (Sp.pt s) ℂ i a).surjective x
  rw [LinearMap.comp_apply, relative_pairB, mul_actB, relative_pairB, relative_pairB]
  rfl

end BaseGauge

lemma Gauge.bijective_relative (g : Gauge s) (a : D ⟶ X) (i : ℤ) :
    Bijective (g.relative a i) :=
  g.relative_bijective_iff.mpr (g.bijective ..)

end OAI.NumberTheory.Transcendence
