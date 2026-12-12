module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Betti
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Pointed
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Tate
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Complex

/-!
# Betti cohomology: single, pair, reduced Gm, gauges
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.DAgm

variable {k : Type} [Field k] (s : k →+* ℂ) {M N P : DAgm k}
variable {A B : Cell (SmFT k)}

variable (R : Type) [Field R] {X Y X' Y' : SmFT k}

open Cell

abbrev stripSingleB (i : ℤ) (X : SmFT k) :
    ((Q k).obj (single X)).HB s R i ≃ₗ[R] (single X.toSFT).HB (Sp.pt s) R i :=
  stripB _ s R i (mapSingleIso (SmFT.forget k) X)

abbrev stripPairB (i : ℤ) (f : X ⟶ Y) :
    ((Q k).obj (pair f)).HB s R i ≃ₗ[R] (pair f.base).HB (Sp.pt s) R i :=
  stripB _ s R i (mapPairIso (SmFT.forget k) f)

section
variable [CharZero R] [BettiDescent]

lemma stripSingleB_pullB (i) (f : X ⟶ Y) (x) :
    stripSingleB s R i X (pullB s R i ((Q k).map (singleMap f)) x) =
      Cell.pullB (Sp.pt s) R i (singleMap f.base) (stripSingleB s R i Y x) :=
  stripB_pullB s R i _ _ _ _ (mapSingleIso_naturality (SmFT.forget k) f) _

lemma stripPairB_pullB (i) (f : X ⟶ Y) (f' : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : a ≫ f' = f ≫ b) (x) :
    stripPairB s R i f (pullB s R i ((Q k).map (pairMap f f' a b h)) x) =
      Cell.pullB (Sp.pt s) R i
        (pairMap f.base f'.base a.base b.base (congrArg SmFT.Hom.base h))
        (stripPairB s R i f' x) :=
  stripB_pullB s R i _ _ _ _ (mapPairIso_naturality (SmFT.forget k) f f' a b h) _

lemma stripSingleB_inCone (i) (f : X ⟶ Y) (x) :
    stripSingleB s R i Y (pullB s R i ((Q k).map (inCone (singleMap f))) x) =
      Cell.pullB (Sp.pt s) R i (inCone (singleMap f.base)) (stripPairB s R i f x) :=
  stripB_pullB s R i _ _ _ _
    (by rw [mapPairIso_hom, map_inCone_assoc, inCone_coneMap]; rfl) _

end

/-! ### Reduced Gm -/

lemma pureB_L : ((Q k).obj (L k)).PureB s R 1 := by
  intro j hj
  have : Subsingleton ((pair (SmFT.torusPt 1).base).HB (Sp.pt s) R j) :=
    hb_pair_Gm_subsingleton (Sp.pt s) R (Gm.sectionOf 1) hj
  exact (stripPairB s R j (SmFT.torusPt 1)).injective.subsingleton

/-- Passing from the reduced motive to the scheme. -/
def LToSingle :
    ((Q k).obj (L k)).HB s R 1 ≃ₗ[R] (single (Gm k)).HB (Sp.pt s) R 1 :=
  stripPairB s R 1 (SmFT.torusPt 1) ≪≫ₗ
    LinearEquiv.ofBijective _
      (bijective_pullB_inCone_point (Sp.pt s) R (Gm.sectionOf 1) one_ne_zero)

lemma LToSingle_apply (x) :
    LToSingle s R x =
      Cell.pullB (Sp.pt s) R 1 (inCone (singleMap (Gm.sectionOf 1)))
        (stripPairB s R 1 (SmFT.torusPt 1) x) := rfl

/-- Generator corresponding to the generator dual to the positive loop. -/
def unitBL : R ≃ₗ[R] ((Q k).obj (L k)).HB s R 1 :=
  ((LToSingle s R) ≪≫ₗ Gm.hbEquiv (Sp.pt s) R).symm

lemma unitBL_symm_apply (x) :
    (unitBL s R).symm x = Gm.hbEquiv (Sp.pt s) R (LToSingle s R x) := rfl

lemma LToSingle_unitBL (r) :
    LToSingle s R (unitBL s R r) = (Gm.hbEquiv (Sp.pt s) R).symm r :=
  LinearEquiv.apply_symm_apply _ _

lemma LToSingle_viaQ [CharZero R] [BettiDescent] (x) :
    LToSingle s R x =
      stripSingleB s R 1 (SmFT.torus k)
        (pullB s R 1 ((Q k).map (inCone (singleMap (SmFT.torusPt 1)))) x) :=
  (stripSingleB_inCone s R 1 (SmFT.torusPt 1) x).symm

lemma LToSingle_castB (S : Type) [Field S] [Algebra R S] (x) :
    LToSingle s S (((Q k).obj (L k)).castB s 1 R S x) =
      (single (Gm k)).castB (Sp.pt s) 1 R S (LToSingle s R x) := by
  rw [LToSingle_apply, LToSingle_apply]
  unfold stripPairB
  erw [stripB_castB]
  exact (postS_pullS _ _ (algebraMap R S).toAddMonoidHom _ _).symm

lemma castB_unitBL (S : Type) [Field S] [Algebra R S] (r) :
    ((Q k).obj (L k)).castB s 1 R S (unitBL s R r) =
      unitBL s S (algebraMap R S r) := by
  apply (unitBL s S).symm.injective
  rw [LinearEquiv.symm_apply_apply, unitBL_symm_apply, LToSingle_castB,
    Cell.castB_apply, Gm.hbEquiv_post, LToSingle_unitBL, LinearEquiv.apply_symm_apply]
  rfl

/-! ### Gauge action -/

variable [HBFinite] {s} (g : BaseGauge s)

/-- Action on Betti cohomology. -/
abbrev actB (g : BaseGauge s) (M : DAgm k) (i : ℤ) :
    Module.End ℂ (M.HB s ℂ i) :=
  g.actB M.stripped i

lemma actB_pullB [BettiDescent] (i) (f : M ⟶ N) (x) :
    actB g M i (pullB s ℂ i f x) =
      pullB s ℂ i f (actB g N i x) :=
  pullB_end s ℂ ℂ (fun M => actB g M i)
    (fun _ _ _ x => g.actB_pull _ x) f x

lemma stripB_actB {X : Cell (SchFT k)} (i) (e : M.stripped ≅ X) (x) :
    M.stripB s ℂ i e (actB g M i x) = g.actB X i (M.stripB s ℂ i e x) :=
  (g.actB_pull e.inv x).symm

lemma actB_L (x) :
    actB g ((Q k).obj (L k)) 1 x = g.chi • x := by
  apply (LToSingle s ℂ).injective
  rw [map_smul, ← g.actB_Gm, LToSingle_apply, LToSingle_apply]
  unfold stripPairB
  erw [stripB_actB]
  exact (g.actB_pull _ _).symm

end OAI.NumberTheory.Transcendence.DAgm
