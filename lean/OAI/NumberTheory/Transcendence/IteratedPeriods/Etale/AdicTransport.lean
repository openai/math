module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.Comparison
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTrans
public import OAI.NumberTheory.Transcendence.Deep.ATower.Finite
import OAI.NumberTheory.Transcendence.Deep.Et.FiniteCell

/-! # Integral and rational adic transport for lisse cohomology -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open CategoryTheory AlgebraicGeometry Cell Arch Deep

attribute [local irreducible] Along.pullHet Et.pull Et.post CxSh.sectionCx CxSh.god

variable {S T : Scheme.{0}} {A : Cell (SFT S)} {B : Cell (SFT T)}
namespace LisseCohomology

variable {x y z : S.GeomPt}

variable (h : LisseCohomology A) (p : ℕ) [Fact p.Prime] (i : ℤ)
  (l : A.Leg x) (m : A.Leg y) (n : A.Leg z)

/-- Transport, as a morphism of towers (.lim integral, .rat rational). -/
def transportTower (g : EtPath x y) : (l.cell.etTower p i).Hom (m.cell.etTower p i) where
  f j := (h.transportHet (p^j) i l m g).toLinearMap.toAddMonoidHom
  comm d := h.postEX_transportHet _ i l m g ((ATower.base p).map d)

theorem transportTower_f (g : EtPath x y) (j) (v) :
    (h.transportTower p i l m g).f j v = h.transportHet (p^j) i l m g v := rfl

theorem transportTower_refl : h.transportTower p i l l (.refl _) = .id _ := by
  refine ATower.Hom.ext fun j v => ?_
  rw [transportTower_f, transportHet_refl]
  rfl

theorem transportTower_trans (g : EtPath x y) (k : EtPath y z) :
    h.transportTower p i l n (g.trans k) = (h.transportTower p i m n k).comp (h.transportTower p i l m g) :=
  ATower.Hom.ext fun _ => h.transportHet_trans_apply _ i l m n g k

theorem transportTower_embedding (e : EtEmbedding x y)
    (k : Along m.cell l.cell (Sp.map e.hom))
    (hk : k.base ≫ l.arrow.base = m.arrow.base) :
    h.transportTower p i l m e.path = k.pullEtTower p i :=
  ATower.Hom.ext fun _ => h.transportHet_embedding _ i l m e k hk

/-- Naturality, in particular base change. -/
theorem transportTower_along (h' : LisseCohomology B) {u : T ⟶ S}
    (s : x.Lift u) (t : y.Lift u) (g : EtPath s.up t.up)
    (l' : B.Leg s.up) (m' : B.Leg t.up)
    (f : Along B A u)
    (j : Along l'.cell l.cell (𝟙 _)) (hj : j.base ≫ l.arrow.base = l'.arrow.base ≫ f.base)
    (k : Along m'.cell m.cell (𝟙 _)) (hk : k.base ≫ m.arrow.base = m'.arrow.base ≫ f.base) :
    (h'.transportTower p i l' m' g).comp (j.pullEtTower p i) =
      (k.pullEtTower p i).comp (h.transportTower p i l m (s.pushPath t g)) :=
  ATower.Hom.ext fun _ => h.transportHet_along _ i l m h' s t g l' m' f j hj k hk

include h

lemma finite (M : ℕ) [NeZero M] : Finite (l.cell.Het (ZMod M) i) :=
  have := (h.lisse M i).finite x
  Finite.of_equiv _ (l.stalk (ZMod M) i).symm.toEquiv

lemma strict : (l.cell.etTower p i).Strict := by
  have ff j : Finite (l.cell.etTowerX (SFT.forget _) p i j) := h.finite i l _
  exact l.cell.strict_etTowerX (SFT.forget _) p i

lemma finite_integral : Module.Finite ℤ_[p] (l.cell.ETZ p i) := by
  have : Finite (l.cell.etTower p i 1) := h.finite i l _
  exact (h.strict p i l).finite

theorem transportTower_congr (g k : EtPath x y) (j : ℕ)
    (e : h.transportHet (p^j) i l m g = h.transportHet (p^j) i l m k) (v : l.cell.ETZ p i) :
    ∃ t, p^j • t = (h.transportTower p i l m g).lim v - (h.transportTower p i l m k).lim v := by
  have he := sub_eq_zero.mpr (DFunLike.congr_fun e (v j))
  exact h.strict p i m j _ he

theorem trivial_transportTower (g : EtPath x x) (j : ℕ)
    (e : h.transportHet (p^j) i l l g = .refl _ _) (v : l.cell.ETZ p i) :
    ∃ t, p^j • t = (h.transportTower p i l l g).lim v - v := by
  simpa [transportTower_refl] using h.transportTower_congr p i l l g (.refl _) j (by rw [e,transportHet_refl]) v

open scoped Topology in
/-- Continuity, in congruence form. -/
theorem continuous_transportTower (g : EtPath x y) (j : ℕ) :
    ∀ᶠ k in 𝓝 g, ∀ v, ∃ t,
      p^j • t = (h.transportTower p i l m k).lim v - (h.transportTower p i l m g).lim v := by
  filter_upwards [(h.locallyConstant_transportHet (p^j) i l m).eventually_eq g]
    with k e using h.transportTower_congr p i l m k g j e

end LisseCohomology

variable {x y : S.pt ℂ} (p : ℕ) [Fact p.Prime] (i : ℤ)
  (l : A.Leg (toGeomPt x)) (m : A.Leg (toGeomPt y))

local notation "idC" => Sp.pt (RingHom.id ℂ)

/-- Integral version of etLift. -/
def etLiftZ : A.HB x ℤ i →ₗ[ℤ] l.cell.ETZ p i :=
  (l.cell.BETZ idC p i).comp (l.arrow.pullB ℤ i (pt_idC x))

lemma cast_leg (R : Type) [CommRing R] (v) :
    l.cell.castB idC i ℤ R (l.arrow.pullB ℤ i (pt_idC x) v) =
      l.arrow.pullB R i (pt_idC x) (A.castB x i ℤ R v) :=
  l.arrow.postS_pullB i _ (algebraMap ℤ R).toAddMonoidHom v

variable [ArtinKit]

lemma isBaseChange_etLiftZ : IsBaseChange ℤ_[p] (etLiftZ p i l) :=
  IsBaseChange.comp_equiv (.ofBijective _ (l.cart.bijective_pullB ℤ i (pt_idC x))) _
    (l.cell.isBaseChange_BETZ idC p i)

lemma cast_etLift (v) :
    l.arrow.etLift p i (pt_idC x) (A.castB x i ℤ ℚ v) =
      (l.cell.etTower p i).toRat (etLiftZ p i l v) := by
  rw [Along.etLift_apply, ← cast_leg, BET_castB]
  rfl

/-- Identify completed lattice with image of ETZ. -/
lemma lattice :
    Submodule.span ℤ_[p] (Set.range (l.arrow.etLift p i (pt_idC x) ∘ A.castB x i ℤ ℚ)) =
      LinearMap.range (l.cell.etTower p i).toRat := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v,rfl⟩
    exact ⟨_,(cast_etLift p i l v).symm⟩
  · rintro _ ⟨t,rfl⟩
    induction t using (isBaseChange_etLiftZ p i l).inductionOn with
    | add _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
    | smul r _ a => rw [map_smul]; exact Submodule.smul_mem _ r a
    | tmul v => exact Submodule.subset_span ⟨v,cast_etLift p i l v⟩

lemma relEB_etLiftZ (v) (j : ℕ) :
    A.relEB (ZMod (p^j)) i x (l.stalk (ZMod (p^j)) i (etLiftZ p i l v j)) =
      A.castB x i ℤ (ZMod (p^j)) v := by
  apply (l.cart.bijective_pullB _ i (pt_idC x)).injective
  exact (l.cart.relEB_stalk (s := x) _).trans
    ((EB_BETZ ..).trans (cast_leg ..))

open Curves

omit [ArtinKit] in
lemma cast_tr (solid : BettiStiff A) (R : Type) [CommRing R] (g : πpath x y) (v) :
    A.castB y i ℤ R (solid.tr ℤ i g v) = solid.tr R i g (A.castB x i ℤ R v) :=
  solid.postS_tr ℤ i (algebraMap ℤ R).toAddMonoidHom g v

theorem CompatibleCohomology.transportTower_etLiftZ (h : CompatibleCohomology A) (g : πpath x y) (v) :
    (h.transportTower p i l m (path (.id _) g)).lim (etLiftZ p i l v) =
      etLiftZ p i m (h.solid.tr ℤ i g v) := by
  refine ATower.Lim.ext fun j => (m.stalk (ZMod (p^j)) i).injective ?_
  change m.stalk _ _ (h.transportHet (p^j) i l m (path (.id _) g) (etLiftZ p i l v j)) = _
  let γ : EtPath (toGeomPt x) (toGeomPt y) := path (.id _) g
  refine (h.transport_stalk (p^j) i l m γ _).symm.trans ?_
  apply (bijective_relEB i (p^j) y).injective
  erw [h.walk, relEB_etLiftZ, relEB_etLiftZ, cast_tr]

theorem CompatibleCohomology.transportTower_etLift (h : CompatibleCohomology A) (g : πpath x y) (v) :
    (h.transportTower p i l m (path (.id _) g)).rat (l.arrow.etLift p i (pt_idC x) v) =
      m.arrow.etLift p i (pt_idC y) (h.solid.tr ℚ i g v) := by
  let tr : A.HB x ℚ i ≃ₗ[ℚ] A.HB y ℚ i := h.solid.tr ℚ i g
  change _ = m.arrow.etLift p i (pt_idC y) (tr v)
  induction v using (A.isBaseChange_castB x i ℤ ℚ).inductionOn with
  | add _ _ a b => simp only [map_add, a, b]
  | smul _ _ ih => rw [map_smul tr, map_smulₛₗ, map_smul, map_smulₛₗ, ih]
  | tmul v =>
    let γ : EtPath (toGeomPt x) (toGeomPt y) := path (.id _) g
    let u := h.transportTower p i l m γ
    let transported : A.HB y ℤ i := h.solid.tr ℤ i g v
    calc
      u.rat (l.arrow.etLift p i (pt_idC x) (A.castB x i ℤ ℚ v)) =
          u.rat ((l.cell.etTower p i).toRat (etLiftZ p i l v)) :=
        congrArg u.rat (cast_etLift p i l v)
      _ = (m.cell.etTower p i).toRat (u.lim (etLiftZ p i l v)) := by
        rw [ATower.Hom.rat_toRat]
      _ = (m.cell.etTower p i).toRat (etLiftZ p i m transported) :=
        congrArg (m.cell.etTower p i).toRat (h.transportTower_etLiftZ p i l m g v)
      _ = m.arrow.etLift p i (pt_idC y) (A.castB y i ℤ ℚ transported) :=
        (cast_etLift p i m transported).symm
      _ = m.arrow.etLift p i (pt_idC y) (tr (A.castB x i ℤ ℚ v)) :=
        congrArg (m.arrow.etLift p i (pt_idC y)) (cast_tr i h.solid ℚ g v)

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
