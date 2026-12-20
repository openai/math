/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Shade

public import OAI.NumberTheory.RankCircuits.MW.Stage.Height
public import OAI.NumberTheory.RankCircuits.Flags.VolView
public import OAI.NumberTheory.RankCircuits.Flags.Loss
public import OAI.NumberTheory.RankCircuits.WFlags.Lift

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Stage

open NSA Growth HX HX.Obj Square
open scoped Square.CastFees Bounds

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {z : Station} (S : Stage z)

theorem volume : S.V.volumeUnit = S.V.dim :=
  S.V.volumeUnit_eq (by rw [S.dim]; rtrop)

def K := 4*S.D.slope/S.D.unit

namespace Bounds
attribute [scoped trop_unfold] K
end Bounds

theorem rate_lip (U V) :
    |S.levy.rate U - S.levy.rate V| ≤ S.K * (U.leak V + V.leak U) := by
  rw [K,div_mul_eq_mul_div,mul_div_assoc]
  exact S.base.rate_lip S.len U V

theorem height_lip (X Y) : |S.height X - S.height Y| ≤ S.K * X.d₁ Y :=
  X.lift_lip Y _ _ S.rate_lip

@[simp] theorem height_zero : S.height 0 = 0 := by simp [height,Levy.cost]

/-- Precision for seeing height as a loss. -/
def Lens (g : Scale) := S.k.f ≤ g ∧ g ≤ z.h

theorem lens_u : S.Lens z.u := by unfold Lens; trop

namespace Lens
variable {S} {g : Scale} (h : S.Lens g)

include h

theorem below : g < z.G := by trop only [h.2]

/-- Volume view. -/
abbrev view := S.V.volView g h.below.le

theorem spec : LiftSpec g (fun U => -S.levy.rate U) S.K where
  mono := h.below.le
  legal_f := by legal
  super U V := by
    change -S.base.rate U + -S.base.rate V ≤ₐ[_] -S.base.rate _ + -S.base.rate _
    rtrop only [S.base.rate_submod U V,h.2]
  lip U V := by cash only [S.rate_lip U V]
  nonneg := by rtrop
  bound := by rw [S.dim]; rtrop only [h.1,h.2]

variable {X Y : S.V.Flag}

theorem unit : h.view.unit = S.D.unit := S.volume.trans S.dim

theorem small (x : X.Fits g) : g.Mod (S.height X).val := by
  rtrop only [h.view.small_d₁ x Flag.fits_zero,S.height_lip X 0,
    S.height_zero,h.unit,h.1,h.2]

theorem same (x : X.Fits g) (y : Y.Fits g)
    (e : h.view.project X x = h.view.project Y y) :
    g.res (S.height X) = g.res (S.height Y) := by
  rtrop only [h.view.project_eq.mp e,S.height_lip X Y,h.small x,h.small y,h.unit,h.1,h.2]

theorem sort (x : X.Fits g) (y : Y.Fits g) :
    S.height (X ⊓ Y) + S.height (X ⊔ Y) ≤ₐ[z.G.res g.v] S.height X + S.height Y := by
  have := h.spec.sort x y
  simp only [Flag.lift_neg _ S.levy.rate] at this
  unfold height Levy.cost; trop only [this]


theorem convex (x : X.Fits g) (y : Y.Fits g) {t} (l : 0 ≤ t) (r : t ≤ 1) :
    S.height (X.seg Y t) ≤ₐ[z.G.res g.v]
      (1 - z.G.res t) * S.height X + z.G.res t * S.height Y := by
  have := h.spec.seg x y l r
  simp only [Flag.lift_neg _ S.levy.rate] at this
  unfold height Levy.cost; trop +ring only [this]

def reading (p : h.view.Pt) := g.res (S.height (h.view.exists_project p).choose)

theorem reading_project (x : X.Fits g) :
    h.reading (h.view.project X x) = g.res (S.height X) :=
  let ⟨_,e⟩ := (h.view.exists_project _).choose_spec
  h.same _ x e

theorem legal_reading : Legal h.reading := by
  legal_intro I p lp
  obtain ⟨x,l,b,rfl⟩ := Arena.Obj.projects lp.asLegal
  obtain ⟨f,e⟩ := (show Legal (fun i => S.height (x i)) by legal).approxRes
  simp -index only [h.reading_project]
  rw [show (fun i => g.res (S.height (x i))) = (fun i => g.res (f i)) from funext fun i =>
    by rtrop only [h.small (b i),e i,h.below]]
  exact plot_iff_legal.mpr (g.legal_res_of_mod (by legal) fun i => by rtrop only [h.small (b i),e i,h.below])

/-- Clipped height as a loss. -/
def loss : Arena.Loss h.view where
  toFun := h.reading
  legal_to := h.legal_reading
  penalty J x hx := by
    obtain ⟨F,hF,b,rfl⟩ := Arena.Obj.rich_projects hx
    simp -index only [h.reading_project]
    exact (S.penalty_height hF).coarsen h.below.le (fun i => by rtrop only [h.small (b i),h.below])
  convex p q t l r := by
    obtain ⟨X,x,rfl⟩ := h.view.exists_project p
    obtain ⟨Y,y,rfl⟩ := h.view.exists_project q
    let a : ℝˢ := min 1 (max 0 t.val)
    have b : 0 ≤ a ∧ a ≤ 1 := by unfold a; exact ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩
    rw [show t = g.res a by unfold a; rtrop only [l,r],
      ← h.view.project_seg x y (show g.Mod a from by trop only [b])]
    simp -index only [h.reading_project]
    have k := Shade.res h.below.le (show g.Mod a from by trop only [b])
    have f {Z : S.V.Flag} (z : Z.Fits g) := Shade.read h.below.le (h.small z)
    exact ((f (x.seg y a)).le ((((Shade.one h.below.le).sub k).mul (f x)).add
      (k.mul (f y)))).mpr (h.convex x y b.1 b.2)
  shift p t := by
    obtain ⟨X,x,rfl⟩ := h.view.exists_project p
    rw [← g.res_val t,
      ← h.view.project_shift x (ma:=h.view.up t.mod) t.mod,
      reading_project,reading_project]
    rw [height,Levy.shift]
  sort p q := by
    obtain ⟨X,x,rfl⟩ := h.view.exists_project p
    obtain ⟨Y,y,rfl⟩ := h.view.exists_project q
    rw [← h.view.project_inf,← h.view.project_sup]
    simp -index only [h.reading_project]
    rtrop only [h.sort x y,h.below,h.small x,h.small y,h.small (x.inf y),h.small (x.sup y)]
  nonneg p := by
    obtain ⟨X,x,rfl⟩ := h.view.exists_project p
    rw [reading_project]
    rtrop only [S.height_nn X,h.below,h.small x]
  zero := by
    rw [← h.view.project_zero,reading_project,height_zero]
    rtrop

theorem loss_project (x : X.Fits g) :
    h.loss (h.view.project X x) = g.res (S.height X) := h.reading_project x

theorem shade (x : X.Fits g) :
    Shade (S.height X) (h.loss (h.view.project X x)) := by
  rw [loss_project]; exact Shade.read h.below.le (h.small x)
