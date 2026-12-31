module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EigerTurn
import OAI.NumberTheory.Langlands.AG.WP.Representatives

/-!
# Special-fibre coordinate lemmas for a peak
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

namespace Ordnance.PeakBody
open AG.Space

variable {A : Ordnance S} {f : Fan S} (X : A.PeakBody f)

def stem (h : X.Dorsal) : EQC.unit X.G ⟶ X.L.sheaf :=
  ⟨X.monomial f.w.empty, fun e v => (h e f.w.empty v).symm⟩

def leaf (h : X.Dorsal) (j : S.Panel) : EQC.word X.E (f.w.power j).1 ⟶ X.L.sheaf :=
  ⟨(QC.pull X.sight).map (WP.edge f.w S.landForms j), by
    intro B x y a e v
    let i {z : X.farm.special.space B} (r : S.Panel) :
        (X.E r).val.obj z →ₗ[B] (X.blocks r).obj z := LinearMap.inr B _ _
    symm
    change X.L.sheaf.act e ((X.monomial (f.w.power j)).app x
      (WordTensor.map i _ v)) =
      (X.monomial (f.w.power j)).app y (WordTensor.map i _
        (WordTensor.map (fun r => (X.E r).act e) _ v))
    rw [h]
    refine congrArg _ ?_
    rw [← LinearMap.comp_apply, ← WordTensor.map_comp,
      ← LinearMap.comp_apply, ← WordTensor.map_comp]
    have : (fun r => (X.blockAct e r).comp (i r)) =
        fun r => (i r).comp ((X.E r).act e) := by
      funext
      exact LinearMap.ext fun _ => rfl
    rw [this]⟩

variable {X} {K : Type} [Field K] [Algebra R.k K]

private def φ : CommAlgCat.of R.k K ⟶ CommAlgCat.of R.k (AlgebraicClosure K) :=
  CommAlgCat.ofHom (IsScalarTower.toAlgHom ..)

lemma leaf_pure (h : X.Dorsal) (j) : Tangent.FiberPure (X.leaf h j) := by
  intro K _ _ x
  refine ⟨AlgebraicClosure K, inferInstance, inferInstance, φ, ?_⟩
  let Q := AlgebraicClosure K
  let y := X.sight.app (X.farm.special.space.map φ x)
  have : IsLocalRing (CommAlgCat.of R.k Q) := inferInstanceAs (IsLocalRing Q)
  obtain ⟨e⟩ := QC.Line.Frame.nonempty (WP.line ..) y
  obtain ⟨z,hz⟩ := WP.lift_field e
  exact ⟨z.v, e.vec, fun t => (e.coeff_smul_vec _).symm.trans
    (congrArg (· • e.vec) (hz.edge j t))⟩

private lemma covers [IsAlgClosed K] (h : X.Dorsal)
    (x : X.farm.special.space (CommAlgCat.of _ K)) :
    point x ⊥ ∈ QC.surjLocus (X.stem h).hom ∨
      ∃ j, point x ⊥ ∈ QC.surjLocus (X.leaf h j).hom := by
  have : IsLocalRing (CommAlgCat.of R.k K) := inferInstanceAs (IsLocalRing K)
  obtain ⟨e⟩ := QC.Line.Frame.nonempty (WP.line ..) (X.sight.app x)
  obtain ⟨z,hz⟩ := WP.lift_field e
  have aux {M} (m : M ⟶ X.L.sheaf.val) (t)
      (ht : IsUnit (e.coeff (m.app x t))) : point x ⊥ ∈ QC.surjLocus m := by
    rw [QC.surjLocus_field]
    intro y
    obtain ⟨a, ha⟩ := (ht.dvd : _ ∣ e.coeff y)
    refine ⟨a • t, ?_⟩
    refine ((m.appL x).map_smul ..).trans ?_
    exact e.coeff_injective ((e.coeff_smul ..).trans ((mul_comm ..).trans ha.symm))
  rcases WP.Vec.regular_iff.mp hz.regular with hu | ⟨j,a,ha⟩
  · left
    exact aux _ (1 : K) ((hz.boundary.symm ▸ hu.pow f.w.D) :
      IsUnit (e.coeff ((WP.boundary ..).eval _)))
  · right
    refine ⟨j, aux _ (WordTensor.power j a (f.w.mult j)) ?_⟩
    exact ((hz.edge_power j a).symm ▸ ha.pow (f.w.mult j) :
      IsUnit (e.coeff ((WP.edge _ _ _).app _ _)))

lemma Dorsal.coordinates (h : X.Dorsal) : X.Coordinates := by
  refine ⟨X.stem h, X.leaf h, leaf_pure h, fun x => ?_⟩
  induction x using Pt.inductionField with
  | point K x =>
    rw [show point x ⊥ = point (X.farm.special.space.map φ x) ⊥ by
      rw [point_map]
      congr 1
      exact Subsingleton.elim ..]
    exact covers h _

end Ordnance.PeakBody

/-! ## Obtaining a dorsal description -/

open scoped Matrix
namespace Shape.Actor
variable {A : R.Alg} {l : ℕ∞} {a : S.Actor l A}

def steering (hl : 0 < l) (ha : a.Fits 0) : S.Driver A where
  M := a.lead hl
  b := 0
  unit j := ⟨⟨a.lead hl j, a⁻¹.lead hl j, by rw [ha.mul_lead, mul_inv_cancel, lead_one],
    by rw [ha.inv.mul_lead, inv_mul_cancel, lead_one]⟩, rfl⟩

lemma driver_steering {hl : 0 < l} {u : S.Animator l A} (h : u.Okay hl 0 0) :
    Animator.driver h = steering hl h.1 := by
  refine Driver.ext (funext fun j => ?_) (funext fun j => ?_)
  · simp [Animator.driver, Animator.mat, Splice.fix, steering]
  · simp [Animator.driver, steering]

lemma steering_inv {hl : 0 < l} (ha : a.Fits 0) :
    (steering hl ha)⁻¹ = steering hl ha.inv := by
  apply inv_eq_of_mul_eq_one_right
  refine Driver.ext (funext fun j => ?_) (funext fun j => ?_)
  · rw [Driver.mul_M]; simp [steering, ha.mul_lead, lead_one]
  · rw [Driver.mul_b]; simp [steering]

lemma steering_vec (hl : 0 < l) (ha : a.Fits 0) (j) :
    (steering hl ha).vec j = 0 :=
  funext fun _ => map_zero (core.proj R.p A).hom

lemma steering_lower (ha : a.Fits 0) {m : ℕ∞} (h : m ≤ l) (hm : 0 < m)
    (hb : (lower h a).Fits 0) :
    steering hm hb = steering (hm.trans_le h) ha :=
  Driver.ext (lead_lower ..) rfl

lemma steering_mat (a : (S.gd 1).arr A) (j) :
    (steering zero_lt_one a.fits)⁻¹.mat j = ((S.cotangent j).mat a)ᵀ := by
  erw [steering_inv]
  ext i k
  let x := ((a.actor j.1).1 j.2).1
  let s := ((S.profile j.1).step j.2)
  let φ := JetRing.residue (show 0 < (1 : ℕ∞) from zero_lt_one)
    (p := R.p) (R := R.Coord A)
  rw [Matrix.transpose_apply, cotangent_mat]
  change ((s.rim (Gauge.map φ x⁻¹)).map (core.proj R.p A).hom.toRingHom) i k = _
  rw [Step.map_rim]
  change (s.rim (Gauge.map (R.res₁ A) x⁻¹)) i k = _
  rw [Step.rim, Matrix.of_apply, ← map_inv, inv_inv]
  rfl

end Shape.Actor

namespace Ordnance.PeakBody
open Actor
variable {A : Ordnance S} {f : Fan S} (X : A.PeakBody f)
variable {B : R.Alg} {x y : X.farm.special.space B} {a : X.G.arr B}

/-- Driver of a special edge. -/
def needlehead (a : X.G.arr B) := steering X.pos a.fits

set_option backward.isDefEq.respectTransparency.types false in
lemma head_block (e : X.G.Edge a x y) (j : S.Panel) :
    (X.needlehead a)⁻¹.blkL j = X.blockAct e j := by
  let b := X.one.arr.app a
  have : X.needlehead a = steering zero_lt_one b.fits :=
    (steering_lower a.fits X.level zero_lt_one b.fits).symm
  rw [this]
  apply LinearMap.ext
  intro v
  change B × (S.Seat j →₀ B) at v
  let d := steering zero_lt_one b.fits
  apply Prod.ext
  · change v.1 + v.2 ⬝ᵥ d⁻¹.vec j = v.1
    simp [d, steering_inv, steering_vec]
  · ext i
    change (v.2 ᵥ* d⁻¹.mat j) i = (((S.cotangent j).mat b) *ᵥ v.2) i
    rw [steering_mat, Matrix.vecMul_transpose]

def followed (x : X.farm.special.space B) :=
  X.P.dir.app (X.farm.spIncl.app x)

lemma dorsal_of_spin (h : ∀ {B} {x y : X.farm.special.space B} {a} (e : X.G.Edge a x y),
    ∃ he : f.turn (X.needlehead a) (X.followed x) = X.followed y,
    X.L.sheaf.act e = f.spin (X.needlehead a) he) :
    X.Dorsal := by
  intro B x y a e w z
  obtain ⟨he,hs⟩ := h e
  rw [hs]
  change f.spin _ he (f.q (X.followed x) ((WP.part _ S.landForms w).app () z)) = _
  erw [Fan.spin_q, Driver.coeff_part, funext (X.head_block e)]
  rfl

end Ordnance.PeakBody
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
