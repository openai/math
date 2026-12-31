module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Panes
public import OAI.NumberTheory.Langlands.ZeroCycle

/-!
# From bills to equivariant lines
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

open CategoryTheory AG

section Characters

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {A B : CommAlgCat.{0} k}

def uval (c : G.Char) (g : G.arr A) : Aˣ :=
  (c.unit g).unit

lemma uval_map (c : G.Char) (f : A ⟶ B) (g : G.arr A) :
    Units.map f.hom.toMonoidHom (uval c g) = uval c (G.arr.map f g) :=
  Units.ext (c.map _ _)

lemma uval_comp (c : G.Char) (g h : G.arr A) (e) :
    uval c (G.comp g h e) = uval c h * uval c g :=
  Units.ext (c.comp ..)

def mulChar (c d : G.Char) : G.Char where
  fn g := c.fn g * d.fn g
  map _ _ := by rw [map_mul, c.map, d.map]
  comp _ _ _ := by rw [c.comp, d.comp, mul_mul_mul_comm]
  unit _ := (c.unit _).mul (d.unit _)

def oneChar : G.Char where
  fn _ := 1
  map _ _ := map_one _
  comp _ _ _ := (mul_one _).symm
  unit _ := isUnit_one

def invChar (c : G.Char) : G.Char where
  fn g := ((uval c g)⁻¹).val
  map f g := congrArg Units.val ((map_inv _ _).trans (congrArg Inv.inv (uval_map c f g)))
  comp _ _ _ := by rw [uval_comp, mul_inv]; rfl
  unit _ := Units.isUnit _

@[implicit_reducible] def charGroup : CommGroup G.Char where
  mul := mulChar
  one := oneChar
  inv := invChar
  mul_assoc _ _ _ := GD.Char.ext fun _ => mul_assoc ..
  one_mul _ := GD.Char.ext fun _ => one_mul _
  mul_one _ := GD.Char.ext fun _ => mul_one _
  mul_comm _ _ := GD.Char.ext fun _ => mul_comm ..
  inv_mul_cancel c := GD.Char.ext fun g => (uval c g).inv_mul

attribute [local instance] charGroup

def eval (g : G.arr A) : G.Char →* Aˣ where
  toFun c := uval c g
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

def pic : G.Char →* Multiplicative (EPicR G) where
  toFun c := .ofAdd (EPicR.cls c.line)
  map_one' := by
    rw [EPicR.cls, GD.Char.cls_zero _ (fun _ => rfl), map_zero]
    rfl
  map_mul' c d := by
    rw [EPicR.cls, GD.Char.cls_add c d _ (fun _ => rfl), map_add]
    rfl

end Characters

attribute [local instance] charGroup

open Wall Wall.Shape

variable {R : Roster} (S : Shape R) (i : R.I) (j : (S.profile i).Leg)

abbrev step : Step R.n R.E := (S.profile i).step (.inl j)

def panelChar : (S.gd 1).Char :=
  (S.pane i (.inl j) (step S i j).factor).high.det

def hubChar (e : R.E) : (S.gd 1).Char :=
  (S.pane i (.inl j) e).src.det

lemma pic_hubChar (e : R.E) : pic (hubChar S i j e) = 1 :=
  congrArg Multiplicative.ofAdd (S.pane_src_clsR_zero i (.inl j) e)

variable (b : Bill R.E)

def Bill.char : (S.gd 1).Char :=
  panelChar S i j ^ (-b.rate) * ∏ e, hubChar S i j e ^ b.axle e

lemma Bill.price :
    EPicR.cls (b.char S i j).line = (b.rate : ℝ) • S.widthPart ⟨i,.inl j⟩ := by
  change (pic _).toAdd = _
  simp only [Bill.char, map_mul, map_prod, map_zpow, pic_hubChar, one_zpow, Finset.prod_const_one,
    mul_one, toAdd_zpow, Int.cast_smul_eq_zsmul, neg_smul]
  rw [widthPart, smul_neg]
  rfl

variable {A : R.Alg}

/-- Edge of an actor on the residual atlas. -/
def arrowEdge {l : ℕ∞} (g : (S.gd l).arr A) :
    (step S i j).Edge (R.tag l (0 : R.Coord A)) :=
  (Changes.Fit.actor g.fits i).edge (.inl j)

def residueEdge (g : (S.gd 1).arr A) : (step S i j).Edge (0 : A) :=
  Step.Edge.map (R.res₁ A) (by simp [Ground.tag]; exact ZeroCast.eq_zero ..) (arrowEdge S i j g)

lemma eval_panel (g : (S.gd 1).arr A) :
    eval g (panelChar S i j) = panel (step S i j) (residueEdge S i j g) :=
  Units.ext rfl

lemma eval_hub (g : (S.gd 1).arr A) (e : R.E) :
    eval g (hubChar S i j e) = hub (step S i j) e (residueEdge S i j g) :=
  Units.ext rfl

lemma Bill.voice_residue (g : (S.gd 1).arr A) :
    (b.voice (step S i j) (residueEdge S i j g)).val = (b.char S i j).fn g := by
  change _ = (eval g (b.char S i j)).val
  simp only [Bill.char, map_mul, map_prod, map_zpow, eval_panel, eval_hub, voice_apply]

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
