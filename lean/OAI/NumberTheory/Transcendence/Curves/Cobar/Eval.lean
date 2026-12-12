module

public import OAI.NumberTheory.Transcendence.Curves.Cobar.Raw
public import OAI.NumberTheory.Transcendence.Geo.Betti.Times
public import OAI.NumberTheory.Transcendence.Geo.An.SFT
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.SFT
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti

/-!
# A path gives a Betti functional

Evaluation of the raw cell. Functoriality in curves, length,
coefficients, and compatibility with extension of base.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Cobar

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open Cell
open Betti hiding face

variable {S T : Scheme.{0}} {s : S.pt ℂ} {t : T.pt ℂ}
variable {U V : SFT S} {Z : SFT T}
variable {k n : ℕ}


def pwPoint : ∀ {k}, (Fin k → U.pt s) → (pw U k).pt s
  | 0, _ => SFT.basePt s
  | k+1, f => SFT.pairPt (pwPoint (f ∘ Fin.castSucc)) (f (Fin.last k))

lemma get_pwPoint (f : Fin k → U.pt s) (i : Fin k) :
    (get U i).pt (pwPoint f) = f i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.lastCases with
    | last =>
      rw [get_last, pwPoint]
      exact SFT.snd_pairPt ..
    | cast i =>
      erw [get_castSucc, pwPoint, SFT.pt_comp, SFT.fst_pairPt]
      exact ih ..

lemma continuous_pwPoint (k : ℕ) : Continuous (pwPoint (U := U) (s := s) (k := k)) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp_rw [pwPoint]
    exact SFT.continuous_pairPt (ih.comp (continuous_pi fun i => continuous_apply _))
      (continuous_apply _)

lemma pwPoint_ext {a b : (pw U k).pt s}
    (h : ∀ i, (get U i).pt a = (get U i).pt b) : a = b := by
  induction k with
  | zero => exact (SFT.basePt_unique a).trans (SFT.basePt_unique b).symm
  | succ k ih =>
    apply SFT.prod_pt_ext
    · apply ih
      intro i
      have e := h i.castSucc
      erw [get_castSucc, SFT.pt_comp, SFT.pt_comp] at e
      exact e
    · have e := h (Fin.last k)
      erw [get_last] at e
      exact e

lemma extendCast (t : Fin k → ℝ) (i : Fin (k+1)) :
    extend 0 1 t i.castSucc = hi t i := by
  cases i using Fin.cases with
  | zero => simp
  | succ i => exact (extend_pos 0 1 t i).trans (hi_succ t i).symm

lemma extendSucc (t : Fin k → ℝ) (i : Fin (k+1)) :
    extend 0 1 t i.succ = lo t i := by
  cases i using Fin.lastCases with
  | last => exact (extend_last 0 1 t).trans (lo_last t).symm
  | cast i => exact (extend_pos 0 1 t i).trans (lo_cast t i).symm

lemma extendTimeFace (a : Fin (k+2)) (b : simplex k) (i : Fin (k+1)) :
    extend 0 1 (times b) (a.predAbove (pos i)) = times (Betti.face a b) i := by
  rw [times_face, faceTM_coord, pos]
  split
  · rw [Fin.predAbove_succ_of_lt _ _ ‹_›]
    exact extendSucc (times b) i
  · rw [Fin.predAbove_succ_of_le _ _ (le_of_not_gt ‹_›), extendCast]

/-- Paths between sections in the analytic fiber over s. -/
abbrev PathAt (s : S.pt ℂ) (x y : 𝟙_ (SFT S) ⟶ U) :=
  Path (x.pt (SFT.basePt s)) (y.pt (SFT.basePt s))

namespace Raw

variable {x y : 𝟙_ (SFT S) ⟶ U} (p : PathAt s x y)

/-- The simplex associated to a path. -/
def simplexOfPath (k : ℕ) : C(simplex k, (pw U k).pt s) :=
  ⟨fun b => pwPoint (p.extend ∘ times b), (continuous_pwPoint k).comp
    (continuous_pi (fun i => p.continuous_extend.comp (by fun_prop)))⟩

lemma get_simplex (i : Fin k) (b : simplex k) :
    (get U i).pt (simplexOfPath p k b) = p.extend (times b i) :=
  get_pwPoint _ _

lemma coord_simplex (i : Fin (k+2)) (b : simplex k) :
    (coord x y i).pt (simplexOfPath p k b) = p.extend (extend 0 1 (times b) i) := by
  cases i using pos_cases
  · rw [coord_zero, extend_zero, SFT.pt_comp, Path.extend_one]
    exact congrArg _ (SFT.basePt_unique _)
  · rw [coord_last, extend_last, SFT.pt_comp, Path.extend_zero]
    exact congrArg _ (SFT.basePt_unique _)
  · rw [coord_pos, extend_pos, get_simplex]

lemma face_simplex (a : Fin (k+2)) (b : simplex k) :
    (face x y a).pt (simplexOfPath p k b) = simplexOfPath p (k+1) (Betti.face a b) :=
  pwPoint_ext (by intro i; rw [← SFT.pt_comp, face_get, coord_simplex, extendTimeFace, get_simplex])

def sectionOfPath (n : ℕ) : (data x y n).Section (singDiagram (SFT.anFunctor s)) where
  atSimplex {_} _ := simplexOfPath p _
  compat _ a := ContinuousMap.ext (face_simplex p a)

def eval (p : PathAt s x y) {R : Type} [Ring R] :
    (cell x y n).HB s R 0 →ₗ[R] R :=
  (sectionOfPath p n).evalHL R

variable {R : Type} [Ring R]

lemma eval_post {D : Type} [Ring D] (a : R →+ D) (v : (cell x y n).HB s R 0) :
    eval p ((cell x y n).postS (SFT.anFunctor s) 0 a v) = a (eval p v) :=
  (sectionOfPath p n).evalH_post a v

lemma eval_proj {m : ℕ} (h : m ≤ n) (v : (cell x y m).HB s R 0) :
    eval p (pullB s R 0 (proj x y h) v) = eval p v := by
  rw [← projData_cellHom]
  refine (projData x y h).evalH_pull (sectionOfPath p n) (sectionOfPath p m) ?_ v
  intro k i
  exact ContinuousMap.ext (fun _ => SFT.pt_id _)

lemma eval_cl {c : ((cell x y n).CB s R).E 0} (hc : ((cell x y n).CB s R).Cycle c) :
    eval p (((cell x y n).CB s R).cl c) =
      ∑ i : Idx n, FaceData.weight i.1 • Betti.eval i.1 rfl (c.val i i.1) (simplexOfPath p i.1) :=
  (sectionOfPath p n).evalH_cl hc

variable {x' y' : 𝟙_ (SFT S) ⟶ V}

open scoped unitInterval

lemma map_simplex (p' : PathAt s x' y') (f : U ⟶ V) (hp : ∀ u : I, f.pt (p u) = p' u)
    (k : ℕ) :
    ((pwMap f k).an s).comp (simplexOfPath p k) = simplexOfPath p' k := ContinuousMap.ext fun b =>
  pwPoint_ext (by
    intro i
    erw [← SFT.pt_comp, pwMap_get, SFT.pt_comp, get_simplex, get_simplex]
    exact hp _)

lemma eval_map (p' : PathAt s x' y') (f : U ⟶ V) (hx : x ≫ f = x') (hy : y ≫ f = y')
    (hp : ∀ u : I, f.pt (p u) = p' u) (v : (cell x' y' n).HB s R 0) :
    eval p (pullB s R 0 (map n f hx hy) v) = eval p' v := by
  obtain ⟨c, hc, rfl⟩ := Cx.cl_surj v
  erw [pullS_apply, Cx.Hom.H_cl _ hc, eval_cl p (hc.map _), eval_cl p' hc]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  erw [(map_spot n f hx hy i).val_pull, ZArrow.act_of, ← map_simplex p p' f hp]
  rfl

lemma base_inv_row (x y : 𝟙_ (SFT S) ⟶ U) :
    (baseIso x y).inv.Row () (idx 0 le_rfl) (FreeAbelianGroup.of (𝟙 _)) := by
  have e : (baseIso x y).inv.mat = slot x y 0 0 := (frame x y 0).baseIso_inv
  refine ⟨(congrArg (fun a => a.f () (idx 0 le_rfl)) e).trans (ZArrow.delta_self (pw U) 0),
    fun j h => (h ((idxEquiv 0).injective (@Subsingleton.elim (Fin 1) _ _ _))).elim⟩

lemma eval_base (v : (cell x y 0).HB s R 0) :
    eval p v =
      value (SFT.basePt s) (singleB s R 0 _ (pullB s R 0 (baseIso x y).inv v)) := by
  obtain ⟨c, hc, rfl⟩ := Cx.cl_surj v
  erw [pullS_apply, Cx.Hom.H_cl _ hc, singleS_apply, Cx.Hom.H_cl _ (hc.map _),
    eval_cl p hc, Fintype.sum_eq_single (idx 0 le_rfl),
    value_cl _ ((hc.map _).map _)]
  swap
  · intro j h; exact (h ((idxEquiv 0).injective (@Subsingleton.elim (Fin 1) _ _ _))).elim
  rw [show FaceData.weight (idx (n := 0) 0 le_rfl).1 = 1 from rfl, one_smul]
  change _ = evalZero (((Cell.pull (via (SFT.anFunctor s) R) (baseIso x y).inv).f 0 c).val () 0) (SFT.basePt s)
  erw [(base_inv_row x y).val_pull, ZArrow.act_of, op_id, CategoryTheory.Functor.map_id]
  rfl

lemma eval_unit (r : R) : eval p (pullB s R 0 (baseIso x y).hom (unitB s R r)) = r := by
  erw [eval_base, ← LinearMap.comp_apply (pullB s R 0 (baseIso x y).inv), ← pullS_comp, Iso.inv_hom_id, pullS_id]
  change value _ (singleB s R 0 _ (unitB s R r)) = r
  rw [singleB_unitB, value_constClass]

/-! ## Base change -/

variable {a b : 𝟙_ (SFT T) ⟶ Z}
variable {u : S ⟶ T} (c : SFT.Cart u U Z)

def cartPower : (k : ℕ) → SFT.Cart u (pw U k) (pw Z k)
  | 0 => SFT.Cart.base u
  | k+1 => (cartPower k).prod c

lemma cart_get (i : Fin k) : (cartPower c k).Comm c (get U i) (get Z i) := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.lastCases with
    | last =>
      rw [get_last, get_last]
      exact (cartPower c k).comm_snd c
    | cast i =>
      rw [get_castSucc, get_castSucc]
      exact ((cartPower c k).comm_fst c).comp (ih _)

lemma cart_ext {W : SFT T} (d : SFT.Cart u V W) (f : V ⟶ pw U k) (g : W ⟶ pw Z k)
    (h : ∀ i, d.Comm c (f ≫ get U i) (g ≫ get Z i)) :
    d.Comm (cartPower c k) f g := by
  have hd := d.comm_liftMap (cartPower c k) g
  have : f = _ := pw_ext (fun i => (h i).unique (hd.comp (cart_get c i)))
  rw [this]
  exact hd

variable (hx : (SFT.Cart.base u).Comm c x a) (hy : (SFT.Cart.base u).Comm c y b)

include hx hy

lemma cart_coord (i : Fin (k+2)) :
    (cartPower c k).Comm c (coord x y i) (coord a b i) := by
  have e : (cartPower c k).Comm (SFT.Cart.base u) (toUnit _) (toUnit _) := by
    erw [SFT.hom_base (toUnit (pw U k)), SFT.hom_base (toUnit (pw Z k))]
    exact (cartPower c k).comm_toBase
  cases i using pos_cases
  · exact e.comp hy
  · rw [coord_last, coord_last]
    exact e.comp hx
  · rw [coord_pos, coord_pos]
    exact cart_get ..

lemma cart_face (i : Fin (k+2)) :
    (cartPower c k).Comm (cartPower c (k+1)) (face x y i) (face a b i) :=
  cart_ext _ _ _ _ (by intro j; rw [face_get, face_get]; exact cart_coord c hx hy _)

lemma cart_d (i j : Idx n) :
    (cartPower c i.1).CommZ (cartPower c j.1) ((cell x y n).d i j) ((cell a b n).d i j) := by
  by_cases h : i.1 + 1 = j.1
  · obtain ⟨k, hi⟩ := i
    obtain ⟨l, hj⟩ := j
    change k + 1 = l at h
    subst l
    erw [cell_d_next _ _ _ k hi.down hj.down, cell_d_next _ _ _ k hi.down hj.down,
      d_f, d_f]
    exact SFT.Cart.commZ_sum (fun _ _ => (cart_face c hx hy _).commZ.zsmul _)
  · rw [cell_d_zero _ _ _ _ _ h, cell_d_zero _ _ _ _ _ h]
    exact SFT.Cart.commZ_zero ..

/-- Base change of the cell. The section conditions amount to
`x.hom ≫ c.hom = u ≫ a.hom` etc. -/
def cart (hx : (SFT.Cart.base u).Comm c x a) (hy : (SFT.Cart.base u).Comm c y b)
    (n : ℕ) : Along (cell x y n) (cell a b n) u :=
  Along.diagCart (Equiv.refl (Idx n)) (fun i => cartPower c i.1) (fun _ => rfl) (cart_d c hx hy)

lemma isCart_cart : (cart c hx hy n).IsCart := Along.isCart_diagCart ..

lemma cart_spot (i : Idx n) :
    (cart c hx hy n).hom.Spot i i (FreeAbelianGroup.of
      (((cartPower c i.1).iso ((pw Z i.1).cart u)).hom)) :=
  Along.diagCart_hom_spot (A := cell x y n) (B := cell a b n)
    (Equiv.refl (Idx n)) (fun i => cartPower c i.1) (fun _ => rfl) (cart_d c hx hy) i

variable (q : PathAt t a b) (h : u.pt s = t) (hp : ∀ r : I, c.an h (p r) = q r)

include hp

omit hx hy in
lemma cart_simplex (k : ℕ) :
    ((cartPower c k).an h).comp (simplexOfPath p k) = simplexOfPath q k :=
  ContinuousMap.ext fun b => pwPoint_ext (by
    intro i
    refine (DFunLike.congr_fun ((cart_get c i).an h).symm (simplexOfPath p k b)).trans ?_
    change c.an h ((get U i).pt (simplexOfPath p k b)) = _
    erw [get_simplex, get_simplex]
    exact hp _)

lemma eval_cart (v : (cell a b n).HB t R 0) :
    eval p ((cart c hx hy n).pullB R 0 h v) = eval q v := by
  obtain ⟨z, hz, rfl⟩ := Cx.cl_surj v
  erw [Along.pullB_apply, Cx.Hom.H_cl _ hz, eval_cl p (hz.map _), eval_cl q hz]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  erw [Along.val_pull_row_of _ (cart_spot c hx hy i).toRow, ← cart_simplex p c q h hp]
  have e : (cartPower c i.1).an h = _ :=
    congrArg TopCat.Hom.hom ((cartPower c i.1).iso_anBC h).symm
  rw [e]
  rfl

end Raw
end OAI.NumberTheory.Transcendence.Curves.Cobar
