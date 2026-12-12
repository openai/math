module

public import OAI.NumberTheory.Transcendence.Geo.Along.Cross
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Complex

/-! # Restriction of gauges under base change -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence

open Cell

variable {k l : Type} [Field k] [Field l]
  {s : k →+* ℂ} {t : l →+* ℂ} {u : k →+* l}
  {X X' : Cell (SchFT l)} {Y Y' : Cell (SchFT k)} {i j n : ℤ}

namespace Cell.Along


open Cell -- recall Cell.pullC

lemma change_pt (hu : t.comp u = s) :
    (Sp.map u).pt (Sp.pt t) = Sp.pt s := by
  simp [hu]

abbrev pullHC (f : Along X Y (Sp.map u)) (hu : t.comp u = s) (i : ℤ) :
    Y.HC s i →ₗ[ℂ] X.HC t i :=
  (f.pullB ℚ i (change_pt hu)).baseChange ℂ

variable (hu : t.comp u = s)

abbrev IsCart.pullHEquiv {f : Along X Y (Sp.map u)} (hf : f.IsCart) (i : ℤ) :
    Y.HC s i ≃ₗ[ℂ] X.HC t i :=
  (hf.pullBEquiv ℚ i (change_pt hu)).baseChange ℚ ℂ _ _

lemma IsCart.pullHC_bijective {f : Along X Y (Sp.map u)} (hf : f.IsCart) (i : ℤ) :
    Function.Bijective (f.pullHC hu i) :=
  (hf.pullHEquiv hu i).bijective

lemma pullHC_lcomp (f : Along X Y (Sp.map u)) (a : X' ⟶ X) (i : ℤ) (x) :
    (f.lcomp a).pullHC hu i x = pullC t i a (f.pullHC hu i x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul => simp only [pullHC,pullC,LinearMap.baseChange_tmul,pullB_lcomp]

lemma pullHC_rcomp (f : Along X Y (Sp.map u)) (a : Y ⟶ Y') (i : ℤ) (x) :
    (f.rcomp a).pullHC hu i x = f.pullHC hu i (pullC s i a x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul => simp only [pullHC,pullC,LinearMap.baseChange_tmul,pullB_rcomp]

lemma pullHC_fac (f : Along X Y (Sp.map u)) (i : ℤ) (x) :
    f.pullHC hu i x = pullC t i f.hom ((Y.bc _).pullHC hu i x) := by
  rw [← pullHC_lcomp, bc_fac]

lemma pullHC_shiftC (f : Along X Y (Sp.map u)) (e : j+i=n) (x) :
    f.pullHC hu i (Y.shiftC s e x) =
      X.shiftC t e ((f.shift j).pullHC hu n x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul => simp [shiftC,pullHC,shiftB_pullB]

abbrev tensor (f : Along X Y (Sp.map u)) (g : Along X' Y' (Sp.map u)) :
    Along (X ⊗ X') (Y ⊗ Y') (Sp.map u) := f.prod g

lemma IsCart.tensor {f : Along X Y (Sp.map u)} {g : Along X' Y' (Sp.map u)}
    (hf : f.IsCart) (hg : g.IsCart) : (f.tensor g).IsCart := hf.prod hg

lemma pullHC_crossC (f : Along X Y (Sp.map u)) (g : Along X' Y' (Sp.map u))
    (e : i+j=n) (x : Y.HC s i) (y : Y'.HC s j) :
    (f.tensor g).pullHC hu n (crossC s e x y) =
      crossC t e (f.pullHC hu i x) (g.pullHC hu j y) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, LinearMap.add_apply,hx,hy]
  | tmul =>
    induction y using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add,hx,hy]
    | tmul =>
      simp only [pullHC, crossC, LinearMap.baseChange₂_tmul, LinearMap.baseChange_tmul]
      exact congrArg _ (pullB_crossB ℚ e _ f g _ _)

lemma pullHC_oneC :
    (singleCart (SFT.Cart.base (Sp.map u))).pullHC hu 0 (oneC s) = oneC t := by
  simp [oneC,pullHC,pullB_unitB]

end Cell.Along

namespace Gauge
variable (hu : t.comp u = s) (g : Gauge t)

def resAct (hu : t.comp u = s) (g : Gauge t) (Y : Cell (SchFT k)) (i : ℤ) : Y.HC s i ≃ₗ[ℂ] Y.HC s i :=
  let e := (Y.isCart_bc _).pullHEquiv hu i
  e ≪≫ₗ g.equiv _ i ≪≫ₗ e.symm

lemma pull_resAct (f : Along X Y (Sp.map u)) (i : ℤ) (x) :
    f.pullHC hu i (resAct hu g Y i x) = g.act X i (f.pullHC hu i x) := by
  rw [f.pullHC_fac, f.pullHC_fac hu i x, g.pull]
  exact congrArg _ (((Y.isCart_bc _).pullHEquiv hu i).apply_symm_apply _)

def restrictAux (hu : t.comp u = s) (g : Gauge t) : Gauge s where
  act Y i := (resAct hu g Y i).toLinearMap
  pull {Y Y'} a i x := by
    simp only [LinearEquiv.coe_coe]
    apply ((Y.isCart_bc _).pullHC_bijective hu i).injective
    rw [pull_resAct, ← Along.pullHC_rcomp, ← Along.pullHC_rcomp, pull_resAct]
  shift Y d j i e x := by
    simp only [LinearEquiv.coe_coe]
    apply ((Y.isCart_bc _).pullHC_bijective hu j).injective
    rw [pull_resAct, Along.pullHC_shiftC, Along.pullHC_shiftC, pull_resAct, g.shift]
  cross {Y Y' i j n} e x y := by
    simp only [LinearEquiv.coe_coe]
    apply (((Y.isCart_bc _).tensor (Y'.isCart_bc _)).pullHC_bijective hu n).injective
    rw [pull_resAct, Along.pullHC_crossC, Along.pullHC_crossC, pull_resAct, pull_resAct, g.cross]
  unit := by
    simp only [LinearEquiv.coe_coe]
    apply ((Along.isCart_singleCart (SFT.Cart.base _)).pullHC_bijective hu 0).injective
    erw [pull_resAct, Along.pullHC_oneC, g.unit]
  bijective Y i := (resAct hu g Y i).bijective

def res (u : k →+* l) (hu : t.comp u = s) : Gauge t →* Gauge s where
  toFun := restrictAux hu
  map_one' := Gauge.ext (funext fun Y => funext fun i => LinearMap.ext
    (((Y.isCart_bc _).pullHEquiv hu i).symm_apply_apply))
  map_mul' g h := Gauge.ext (funext fun Y => funext fun i => LinearMap.ext fun x => by
    change resAct hu (g*h) Y i x = resAct hu g Y i (resAct hu h Y i x)
    apply ((Y.isCart_bc _).pullHC_bijective hu i).injective
    rw [pull_resAct, pull_resAct, pull_resAct]; rfl)

lemma pull_res (f : Along X Y (Sp.map u)) (i : ℤ) (x) :
    f.pullHC hu i ((res u hu g).act Y i x) = g.act X i (f.pullHC hu i x) :=
  pull_resAct ..

lemma res_chi : (res u hu g).chi = g.chi := by
  let f := Along.singleCart (Gm.cart (Sp.map u))
  have hi := ((Along.isCart_singleCart (Gm.cart (Sp.map u))).pullHC_bijective hu 1).1
  let b := (Gm.hbBasis (Sp.pt s) ℚ).baseChange ℂ
  have he := pull_res hu g f 1 (b ())
  erw [BaseGauge.act_Gm, map_smul, BaseGauge.act_Gm] at he
  exact smul_left_injective ℂ ((map_ne_zero_iff _ hi).mpr (b.ne_zero ())) he

open Groups

lemma res_gsys {a b : Type} [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    (f : Along X Y (Sp.map u)) (i : ℤ) (c : Y.BBasis s i a) (d : X.BBasis t i b) :
    ((Y.gsys s i c).restrict ⊤ (res u hu)).IsHom (X.gsys t i d)
      (LinearMap.toMatrixOver (algebraMap ℚ ℂ) c d
        (f.pullB ℚ i (Along.change_pt hu))) := by
  rw [GSys.isHom_iff]
  refine ⟨GSys.rational_map _, fun g => ?_⟩
  rw [RSys.restrict_T, gsys_T, gsys_T, val_gl, val_gl,
    ← LinearMap.toMatrix_bc]
  unfold BaseGauge.matrix
  rw [LinearMap.toMatrix_square_iff]
  exact pull_res hu g f i


section comp
variable {m : Type} [Field m] {r : m →+* ℂ} {v : l →+* m}

lemma _root_.OAI.NumberTheory.Transcendence.Cell.Along.pullHC_comp' (hv : r.comp v = t)
    {w : k →+* m} (hw : r.comp w = s) (e : Sp.map v ≫ Sp.map u = Sp.map w)
    {Z : Cell (SchFT m)} (h : Along Z X (Sp.map v)) (f : Along X Y (Sp.map u))
    (i : ℤ) (x) :
    (h.comp' f _ e).pullHC hw i x = h.pullHC hv i (f.pullHC hu i x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul =>
    simp only [Along.pullHC, LinearMap.baseChange_tmul]
    rw [Along.pullB_comp' ℚ i (Along.change_pt hv) (Along.change_pt hu)]

lemma res_res (hv : r.comp v = t) {w : k →+* m} (hw : r.comp w = s)
    (e : Sp.map v ≫ Sp.map u = Sp.map w) (g : Gauge r) :
    res u hu (res v hv g) = res w hw g := by
  refine Gauge.ext (funext fun Y => funext fun i => LinearMap.ext fun x => ?_)
  apply ((((Y.bch _).isCart_bc _).comp' (Y.isCart_bc _) _ e).pullHC_bijective hw i).injective
  rw [pull_res hw, Along.pullHC_comp' hu hv, Along.pullHC_comp' hu hv, pull_res, pull_res]
end comp

end Gauge

variable (hu : t.comp u = s)

namespace Gauge

/-- Every cell cohomology upstairs is a quotient of one downstairs. -/
def Quotients (hu : t.comp u = s) : Prop :=
  ∀ (X : Cell (SchFT l)) (i : ℤ), ∃ (Y : Cell (SchFT k)) (f : Along X Y (Sp.map u)),
    Function.Surjective (f.pullHC hu i)

/-- Gauge downstairs takes any pair with equal pullbacks upstairs to such a pair. -/
def Consistent (hu : t.comp u = s) (g : Gauge s) : Prop :=
  ∀ {X : Cell (SchFT l)} {Y Y' : Cell (SchFT k)}
    (f : Along X Y (Sp.map u)) (f' : Along X Y' (Sp.map u))
    (i : ℤ) (x : Y.HC s i) (x' : Y'.HC s i),
    f.pullHC hu i x = f'.pullHC hu i x' →
    f.pullHC hu i (g.act Y i x) = f'.pullHC hu i (g.act Y' i x')

lemma consistent_res (g : Gauge t) : Consistent hu (res u hu g) := by
  intro X Y Y' f f' i x x' h
  rw [pull_res, pull_res, h]

lemma res_injective (hq : Quotients hu) : Function.Injective (res u hu) := by
  intro g h e
  refine Gauge.ext (funext fun X => funext fun i => LinearMap.ext fun x => ?_)
  obtain ⟨Y,f,hf⟩ := hq X i
  obtain ⟨x,rfl⟩ := hf x
  rw [← pull_res, ← pull_res, e]

variable [HBFinite]

theorem exists_res_of_consistent (hq : Quotients hu) {g : Gauge s} (hc : Consistent hu g) :
    ∃ h : Gauge t, res u hu h = g := by
  have each (X : Cell (SchFT l)) (i : ℤ) :
      ∃ a : Module.End ℂ (X.HC t i),
        ∀ {Y : Cell (SchFT k)} (f : Along X Y (Sp.map u)) (x),
          a (f.pullHC hu i x) = f.pullHC hu i (g.act Y i x) := by
    obtain ⟨Y,f,hf⟩ := hq X i
    obtain ⟨r,hr⟩ := (f.pullHC hu i).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr hf)
    exact ⟨f.pullHC hu i ∘ₗ g.act Y i ∘ₗ r, fun f' x =>
      hc f f' i _ _ (DFunLike.congr_fun hr _)⟩
  choose a ha using each
  refine ⟨⟨⟨a, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro X X' p i x
    obtain ⟨Y,f,hf⟩ := hq X' i
    obtain ⟨x,rfl⟩ := hf x
    rw [ha, ← Along.pullHC_lcomp, ← Along.pullHC_lcomp, ha]
  · intro X d j i e x
    obtain ⟨Y,f,hf⟩ := hq X j
    obtain ⟨y,hy⟩ := hf (X.shiftC t e x)
    obtain ⟨y,rfl⟩ := (Y.shiftC s e).surjective y
    rw [Along.pullHC_shiftC] at hy
    rw [← (X.shiftC t e).injective hy, ha,
      ← Along.pullHC_shiftC, ← Along.pullHC_shiftC, ha, g.shift]
  · intro X X' i j n e x y
    obtain ⟨Y,f,hf⟩ := hq X i
    obtain ⟨Y',f',hf'⟩ := hq X' j
    obtain ⟨x,rfl⟩ := hf x
    obtain ⟨y,rfl⟩ := hf' y
    rw [ha, ha, ← Along.pullHC_crossC, ← Along.pullHC_crossC, ha, g.cross]
  · erw [← Along.pullHC_oneC hu, ha, g.unit]
  · intro X i
    have : Module.Finite ℂ (X.HC t i) := Module.Finite.equiv (X.toBC t i).symm
    rw [Function.Bijective, LinearMap.injective_iff_surjective, and_self]
    intro x
    obtain ⟨Y,f,hf⟩ := hq X i
    obtain ⟨x,rfl⟩ := hf x
    obtain ⟨x,rfl⟩ := (g.bijective Y i).surjective x
    exact ⟨_, ha X i f x⟩
  · refine Gauge.ext (funext fun Y => funext fun i => LinearMap.ext fun x => ?_)
    apply ((Y.isCart_bc _).pullHC_bijective hu i).injective
    rw [pull_res]
    exact ha _ _ _ _

lemma _root_.OAI.NumberTheory.Transcendence.Cell.Along.toBC_pullHC
    (f : Along X Y (Sp.map u)) (i : ℤ) (x) :
    X.toBC t i (f.pullHC hu i x) =
      f.pullB ℂ i (Along.change_pt hu) (Y.toBC s i x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add,hx,hy]
  | tmul => simp [Along.pullHC,toBC_tmul,Along.postS_pullB]

lemma res_pullB (g : Gauge t) (f : Along X Y (Sp.map u)) (i : ℤ) (x) :
    g.actB X i (f.pullB ℂ i (Along.change_pt hu) x) =
      f.pullB ℂ i (Along.change_pt hu) ((res u hu g).actB Y i x) := by
  obtain ⟨x,rfl⟩ := (Y.toBC s i).surjective x
  rw [← Along.toBC_pullHC, g.actB_toBC, BaseGauge.actB_toBC,
    ← pull_res, Along.toBC_pullHC]

theorem consistent_of_actB {g : Gauge s}
    (h : ∀ {X : Cell (SchFT l)} {Y Y' : Cell (SchFT k)}
      (f : Along X Y (Sp.map u)) (f' : Along X Y' (Sp.map u)) (i : ℤ) (x x'),
      f.pullB ℂ i (Along.change_pt hu) x = f'.pullB ℂ i (Along.change_pt hu) x' →
      f.pullB ℂ i (Along.change_pt hu) (g.actB Y i x) =
        f'.pullB ℂ i (Along.change_pt hu) (g.actB Y' i x')) :
    Consistent hu g := by
  intro X Y Y' f f' i x x' he
  apply (X.toBC t i).injective
  rw [Along.toBC_pullHC, Along.toBC_pullHC, ← g.actB_toBC, ← g.actB_toBC]
  exact h f f' i _ _ (by rw [← Along.toBC_pullHC hu,
      ← Along.toBC_pullHC hu, he])

end Gauge

end OAI.NumberTheory.Transcendence
