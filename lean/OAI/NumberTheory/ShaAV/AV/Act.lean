module

public import OAI.NumberTheory.ShaAV.AV.Basic

set_option backward.isDefEq.respectTransparency false

/-!
# Galois action on coordinates and sections
-/

@[expose] public section
noncomputable section

namespace SAV
namespace PV
open OAI.NumberTheory.ShaFiniteness
open MvPolynomial hiding X

variable {X Y : PV} {g h : AutC} {F : Amb}

theorem Normalized.act {ι : Type} [LinearOrder ι] {u : ι → ℂ} (hu : Normalized u)
    (g : AutC) : Normalized (g ∘ u) := by
  obtain ⟨i,hi,hj⟩ := hu
  exact ⟨i, by simp [hi], fun j h => by simp [hj _ h]⟩

theorem Stable.lead_act (hg : X.Stable g) (x : X) :
    X.lead (X.act g x) = X.lead x := by
  apply Normalized.unique (u := X.coord (X.act g x))
  · exact ⟨X.coord_lead _, fun _ => X.coord_before _⟩
  · exact ⟨by simp [hg.coord_act], fun j h => by simp [hg.coord_act, X.coord_before _ h]⟩

private theorem prod_coord_act (hx : X.Stable g) (hy : Y.Stable g) (z : X × Y) :
    (X.prod Y).coord (X.act g z.1, Y.act g z.2) = g ∘ (X.prod Y).coord z := by
  funext k
  obtain ⟨⟨i,j⟩,rfl⟩ := toLex.surjective k
  rw [prod_coord, Function.comp_apply, prod_coord]
  rw [map_mul]
  exact congrArg₂ (· * ·) (hx.coord_act _ i) (hy.coord_act _ j)

theorem Stable.prod (hx : X.Stable g) (hy : Y.Stable g) :
    (X.prod Y).Stable g :=
  stable_of_exists (fun z => ⟨_, prod_coord_act hx hy z⟩)
    (fun z => ⟨_, prod_coord_act hx.inv hy.inv z⟩)

theorem Stable.act_prod (hx : X.Stable g) (hy : Y.Stable g) (z : X × Y) :
    (X.prod Y).act g z = (X.act g z.1, Y.act g z.2) :=
  act_eq (prod_coord_act hx hy z)

theorem Defined.prod (hx : X.Defined F) (hy : Y.Defined F) :
    (X.prod Y).Defined F :=
  fun _ hg => (hx hg).prod (hy hg)

theorem rat_prod (X Y : PV) (F : Amb) (z : X × Y) :
    (X.prod Y).Rat F z ↔ X.Rat F z.1 ∧ Y.Rat F z.2 := by
  constructor
  · intro hz
    constructor
    · intro i
      have : X.coord z.1 i * Y.coord z.2 (Y.lead z.2) ∈ F := hz (toLex (i,Y.lead z.2))
      simpa using this
    · intro j
      have : X.coord z.1 (X.lead z.1) * Y.coord z.2 j ∈ F := hz (toLex (X.lead z.1,j))
      simpa using this
  · rintro ⟨hx,hy⟩ k
    exact F.mul_mem (hx _) (hy _)

/-- Conjugation of functions. -/
def gal (X : PV) (g : AutC) : (X → ℂ) →+* (X → ℂ) where
  toFun f x := g (f (X.act g⁻¹ x))
  map_one' := funext fun _ => map_one g
  map_mul' _ _ := funext fun _ => map_mul g _ _
  map_zero' := funext fun _ => map_zero g
  map_add' _ _ := funext fun _ => map_add g _ _

theorem gal_apply (X : PV) (g : AutC) (f : X → ℂ) (x : X) :
    X.gal g f x = g (f (X.act g⁻¹ x)) := rfl

theorem Stable.gal_act (hg : X.Stable g) (f : X → ℂ) (x : X) :
    X.gal g f (X.act g x) = g (f x) := by
  rw [gal_apply, hg.act_inv_act]

theorem Stable.gal_eq_iff (hg : X.Stable g) {f f' : X → ℂ} :
    X.gal g f = f' ↔ ∀ x, f' (X.act g x) = g (f x) := by
  constructor
  · rintro rfl
    exact hg.gal_act _
  · intro e
    funext y
    obtain ⟨x,rfl⟩ := hg.surjective y
    rw [hg.gal_act, e]

theorem gal_smul (X : PV) (g : AutC) (c : ℂ) (f : X → ℂ) :
    X.gal g (c • f) = g c • X.gal g f :=
  funext fun x => map_mul g c (f (X.act g⁻¹ x))

theorem Stable.gal_var (hg : X.Stable g) (i : X.ι) :
    X.gal g (X.var i) = X.var i :=
  hg.gal_eq_iff.mpr (fun x => hg.coord_act x i)

theorem Stable.gal_ev (hg : X.Stable g) (P : MvPolynomial X.ι ℂ) :
    X.gal g (X.ev P) = X.ev (P.map g.toRingHom) := by
  refine hg.gal_eq_iff.mpr fun x => ?_
  change aeval _ _ = g.toRingHom (aeval _ _)
  rw [aeval_eq_eval, aeval_eq_eval, map_eval]
  exact congrArg (fun v => eval v (P.map g.toRingHom)) (funext fun i => hg.coord_act x i)

theorem Stable.gal_mem (hg : X.Stable g) {d : ℕ} {f : X → ℂ} (hf : f ∈ X.forms d) :
    X.gal g f ∈ X.forms d := by
  obtain ⟨P,hP,rfl⟩ := hf
  change X.gal g (X.ev P) ∈ _
  rw [hg.gal_ev]
  exact ⟨_, IsHomogeneous.map hP _, rfl⟩

theorem Stable.gal_mul (hg : X.Stable g) (hh : X.Stable h) (f : X → ℂ) :
    X.gal (g*h) f = X.gal g (X.gal h f) := by
  refine (hg.mul hh).gal_eq_iff.mpr fun x => ?_
  rw [hg.act_mul hh, hg.gal_act, hh.gal_act]
  rfl

@[simp] theorem gal_one (X : PV) (f : X → ℂ) : X.gal 1 f = f := by
  funext x
  rw [gal_apply, inv_one, act_one]
  rfl

theorem Stable.gal_inv_gal (hg : X.Stable g) (f : X → ℂ) :
    X.gal g⁻¹ (X.gal g f) = f := by
  rw [← hg.inv.gal_mul hg, inv_mul_cancel, gal_one]

theorem Stable.gal_gal_inv (hg : X.Stable g) (f : X → ℂ) :
    X.gal g (X.gal g⁻¹ f) = f := by
  rw [← hg.gal_mul hg.inv, mul_inv_cancel, gal_one]

theorem Stable.continuous (hg : X.Stable g) :
    @Continuous X X X.top X.top (X.act g) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨d,f,hf,rfl⟩
  exact TopologicalSpace.GenerateOpen.basic _ ⟨d, _, hg.inv.gal_mem hf, by
    ext x
    change f (X.act g x) ≠ 0 ↔ X.gal g⁻¹ f x ≠ 0
    rw [gal_apply, inv_inv, map_ne_zero_iff _ (g⁻¹ : AutC).injective]⟩

def Stable.homeo (hg : X.Stable g) : @Homeomorph X X X.top X.top :=
  letI := X.top
  { toFun := X.act g
    invFun := X.act g⁻¹
    left_inv := hg.act_inv_act
    right_inv := hg.act_act_inv
    continuous_toFun := hg.continuous
    continuous_invFun := hg.inv.continuous }

theorem Stable.gal_regAt (hg : X.Stable g) {x : X} {f : X → ℂ} (hf : X.RegAt x f) :
    X.RegAt (X.act g x) (X.gal g f) := by
  obtain ⟨d,a,ha,hax,haf⟩ := hf
  refine ⟨d, _, hg.gal_mem ha, ?_, ?_⟩
  · rw [hg.gal_act]
    exact (map_ne_zero _).mpr hax
  · rw [← map_mul]
    exact hg.gal_mem haf

end PV
end SAV
