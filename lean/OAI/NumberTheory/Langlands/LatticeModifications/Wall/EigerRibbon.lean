module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Driver
public import OAI.NumberTheory.Langlands.AG.Arrow
public import OAI.NumberTheory.Langlands.AG.WP.Pullback
import OAI.NumberTheory.Langlands.AG.WP.Arrow.ArrowIso

/-!
# The driver action on forms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

open scoped Matrix
namespace Shape.Driver
variable {A B C : R.Alg}

variable (s t : S.Driver A) (j : S.Panel)

def blk (x : A × (S.Seat j →₀ A)) : A × (S.Seat j →₀ A) :=
  (x.1 + x.2 ⬝ᵥ s.vec j, Finsupp.equivFunOnFinite.symm (x.2 ᵥ* s.mat j))

lemma blk_add (x y) : s.blk j (x+y) = s.blk j x + s.blk j y := by
  ext
  · simp [blk, add_dotProduct]
    abel
  · simp [blk, Matrix.add_vecMul]

lemma blk_smul (a : A) (x) : s.blk j (a • x) = a • s.blk j x := by
  ext
  · simp [blk, smul_dotProduct, mul_add]
  · simp [blk, Matrix.smul_vecMul]

lemma one_blk (x) : (1:S.Driver A).blk j x = x := by ext <;> simp [blk]

lemma mul_blk (x) : (s*t).blk j x = t.blk j (s.blk j x) := by
  ext
  · simp [blk, vec_mul, dotProduct_add, Matrix.dotProduct_mulVec]
    abel
  · simp [blk, mat_mul, Matrix.vecMul_vecMul]

lemma blk_fix (a) : s.blk j (a, 0) = (a, 0) := by ext <;> simp [blk]

abbrev source (S : Shape R) := WP.pulled S.drivers.toPt S.landForms

def blkHom : WP.block (source S j) ⟶ WP.block (source S j) where
  app s := blk s j
  app_add _ := blk_add _ _
  app_smul _ := blk_smul _ _
  naturality {A B s t} φ h v := by
    subst t
    change A × (S.Seat j →₀ A) at v
    change blk (map φ s) j _ = _
    apply Prod.ext
    · change _ + _ = φ.hom.toRingHom (v.1 + v.2 ⬝ᵥ vec s j)
      rw [map_add, RingHom.map_dotProduct,
        show (map φ s).vec j = _ from funext ((vec_map s φ j):_)]
      rfl
    · ext i
      change ((_ : _ → _) ᵥ* (map φ s).mat j) i = φ.hom.toRingHom ((v.2 ᵥ* mat s j) i)
      erw [mat_map, RingHom.map_vecMul]
      rfl

def arrow (S : Shape R) : WP.Arrow S.drivers.toPt (source S) S.landForms where
  part := blkHom
  fixes j _ s := blk_fix s j
  surj j _ s y := by
    change S.Driver _ at s
    refine ⟨s⁻¹.blk j y, ?_⟩
    change s.blk j _ = _
    erw [← mul_blk, inv_mul_cancel, one_blk]

def cell (j : S.Panel) (A : R.Alg) := (WP.block (S.landForms j)).obj (A := A) ()

def blkL : cell j A →ₗ[A] cell j A :=
  (blkHom j).appL s

end Shape.Driver
namespace Fan

variable (f : Fan S)

abbrev forms := WP.forms f.w S.landForms

def form (A : R.Alg) := f.forms.obj (A := A) ()

end Fan

namespace Shape.Driver
variable {A B C : R.Alg}
variable (s t : S.Driver A) (f : Fan S)

def coeff : f.form A →ₗ[A] f.form A := ((arrow S).coeff f.w).appL s

lemma one_coeff (v) : (1:S.Driver A).coeff f v = v := by
  funext w
  exact LinearMap.congr_fun
    (WordTensor.map_id (1:S.Driver A).blkL (fun _ _ => one_blk ..) w.val) (v w)

lemma mul_coeff (v) : (s*t).coeff f v = t.coeff f (s.coeff f v) := by
  funext w
  change WordTensor.map (s*t).blkL w.val _ = _
  have h : (s*t).blkL = (fun j => (t.blkL j).comp (s.blkL j)) :=
    funext fun j => LinearMap.ext (mul_blk s t j)
  rw [h, WordTensor.map_comp]
  rfl

def liftVec (z : S.LandVec A) : WP.Vec (source S) s := ⟨z.u, z.v⟩

lemma atVec (z : S.LandVec A) (j) (v : S.Seat j →₀ A) :
    z.v j v = v ⬝ᵥ landCoord z j := by
  let e : (S.Seat j →₀ A) →ₗ[A] A := z.v j
  change e v = _
  nth_rw 1 [show v = ∑ i, v i • Finsupp.single i 1 by
    ext
    simp]
  rw [map_sum]
  simp only [map_smul]
  rfl

lemma blk_eval (z : S.LandVec A) (j i) :
    z.u ^ (f.b j:ℕ) * (s.blk j (0, Finsupp.single i 1)).1 +
      z.v j (s.blk j (0, Finsupp.single i 1)).2 =
        (s.mat j *ᵥ landCoord z j + z.u ^ (f.b j:ℕ) • s.vec j) i := by
  rw [atVec]
  rw [add_comm]
  classical
  simp [blk, Matrix.mulVec, Finsupp.single_eq_pi_single]
  rfl

lemma arrow_vec (z : S.LandVec A) :
    (arrow S).vec f.w (s.liftVec z) = s.turn f z := by
  refine land_ext rfl ?_
  intro j i
  rw [turn_landCoord]
  exact blk_eval s f z j i

def liftWP (x : f.wp A) : WP.space f.w (source S) A :=
  ⟨⟨s, x.1.pt⟩, (WP.locus_base ..).mp x.2⟩

lemma map_liftWP (φ : A ⟶ B) (x : f.wp A) :
    (WP.space f.w _).map φ (s.liftWP f x) = (s.map φ).liftWP f (f.wp.map φ x) := rfl

def turnWP (x : f.wp A) : f.wp A :=
  ((arrow S).map f.w).app (s.liftWP f x)

lemma map_turnWP (φ : A ⟶ B) (x : f.wp A) :
    f.wp.map φ (s.turnWP f x) = (s.map φ).turnWP f (f.wp.map φ x) :=
  (((arrow S).map f.w).naturality ..).symm

lemma rep_turnWP {z : S.LandVec A} {x : f.wp A} (h : WP.Rep f.w x.val z) :
    WP.Rep f.w (s.turnWP f x).val (s.turn f z) := by
  erw [← arrow_vec]
  exact (arrow S).rep f.w (p := (s.liftWP f x).val) (z := s.liftVec z) h

def ker (x : f.wp A) : Submodule A (f.form A) := x.1.pt.kernel

lemma ker_turnWP (x : f.wp A) :
    ker f (s.turnWP f x) = (ker f x).comap (s.coeff f) :=
  (arrow S).ambient_ker f.w (s.liftWP f x).val

lemma wp_ext {x y : f.wp A} (h : ker f x = ker f y) : x = y :=
  Subtype.ext (congrArg (Grass.Point.mk _) (QuotientPoint.ext h))

lemma one_turnWP (x : f.wp A) : (1:S.Driver A).turnWP f x = x := by
  apply wp_ext
  rw [ker_turnWP]
  ext
  simp only [Submodule.mem_comap, one_coeff]

lemma mul_turnWP (x : f.wp A) : (s*t).turnWP f x = s.turnWP f (t.turnWP f x) := by
  apply wp_ext
  rw [ker_turnWP, ker_turnWP, ker_turnWP]
  ext
  simp only [Submodule.mem_comap, mul_coeff]

lemma coeff_natural (φ : A ⟶ B) (a : f.form A) :
    f.forms.map φ (x := ()) rfl (s.coeff f a) =
      (s.map φ).coeff f (f.forms.map φ (x := ()) rfl a) :=
  (((arrow S).coeff f.w).naturality (x := s) φ rfl a).symm

lemma coeff_part (w : f.w.Word) (a) :
    s.coeff f ((WP.part f.w S.landForms w).app () a) =
      (WP.part f.w S.landForms w).app () (WordTensor.map s.blkL w.val a) :=
  (arrow S).coeff_part f.w (x := s) w a

lemma coeff_U (a : A) : s.coeff f ((WP.U f.w S.landForms).app () a) =
    (WP.U f.w S.landForms).app () a :=
  coeff_part s f f.w.empty a

lemma left_coeff (a) : s⁻¹.coeff f (s.coeff f a) = a := by
  rw [← mul_coeff, mul_inv_cancel, one_coeff]
lemma right_coeff (a) : s.coeff f (s⁻¹.coeff f a) = a := by
  rw [← mul_coeff, inv_mul_cancel, one_coeff]

end Shape.Driver
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
