module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Down
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Comparison
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension.Maps

/-! # Equivariance data on a lift extension -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory FundamentalCurve.Sites HeckeLFunctions.Lift

variable {k : Type} [CommRing k] {X : Display k} {G : Type} [Group G] {S : Deck X G}

namespace FundamentalCurve.Sites.Deck.Down

universe u v
variable {F : X.Testᵒᵖ ⥤ ModuleCat.{u} ℝ} {H : X.Testᵒᵖ ⥤ ModuleCat.{v} ℝ}

/-- Descent data on pairs. -/
def prod (a : S.Down F) (b : S.Down H) : S.Down (vpProd F H) where
  res f := (a.res f).prodMap (b.res f)
  res_comp _ _ _ := Prod.ext (a.res_comp ..) (b.res_comp ..)
  res_unit _ _ := Prod.ext (a.res_unit ..) (b.res_unit ..)

/-- Induced descent data on a subobject. -/
def sub {F : VP X} (a : S.Down F) (T : VSub F)
    (h : ∀ {Y Z} (f : S.Arr Y Z) x, x ∈ T.on Z → a.res f x ∈ T.on Y) : S.Down T.pre where
  res f := (a.res f).restrict (h f)
  res_comp _ _ _ := Subtype.ext (a.res_comp ..)
  res_unit _ _ := Subtype.ext (a.res_unit ..)

/-- Move as a coefficient morphism. -/
def vmor {F : VP X} (a : S.Down F) (g : G) : VMor (S.move g) F F where
  app := a.move g
  natural _ _ := a.natural g

end FundamentalCurve.Sites.Deck.Down

namespace HeckeLFunctions.Lift.Extension

variable {P : Type} [AddCommGroup P] [Module ℝ P]

/-- Equivariance data on a lift extension. -/
@[ext]
structure Action (E : Extension X P) (S : Deck X G) where
  t : S.Down E.T
  d : S.Down E.D
  p : G → (P →ₗ[ℝ] P)
  p_one (x) : p 1 x = x
  p_mul (g h x) : p (g * h) x = p h (p g x)
  lifted_move (g : G) ⦃Y x a y⦄ :
    E.Lifted x a y → E.Lifted (t.move g Y x) (p g a) (d.move g Y y)
  lifts_move (g : G) ⦃Y x a⦄ :
    E.Lifts x a → E.Lifts (t.move g Y x) (p g a)

namespace Action

variable {E : Extension X P} (m : E.Action S)
variable {Y Z : X.Test}

/-- Pullback as a comparison morphism. -/
def comparison (g : G) : E.Comparison E (S.move g) where
  t := m.t.vmor g
  d := m.d.vmor g
  p := m.p g
  lifted := m.lifted_move g
  lifts := m.lifts_move g

theorem lifted (f : S.Arr Y Z) {x a y} (h : E.Lifted x a y) :
    E.Lifted (m.t.res f x) (m.p (S.tag' f) a) (m.d.res f y) := by
  obtain ⟨g,f,rfl⟩ := S.factor_arr f
  rw [m.t.move_factor, m.d.move_factor, S.tag_comp', S.tag_unit', one_mul, S.tag_shift']
  exact m.lifted_move g (h.res f)

theorem lifts (f : S.Arr Y Z) {x a} (h : E.Lifts x a) :
    E.Lifts (m.t.res f x) (m.p (S.tag' f) a) := by
  obtain ⟨g,f,rfl⟩ := S.factor_arr f
  rw [m.t.move_factor, S.tag_comp', S.tag_unit', one_mul, S.tag_shift']
  exact m.lifts_move g (h.res f)

/-- Action on profiles. -/
def profile : S.Down (vpConst X P) where
  res f := m.p (S.tag' f)
  res_comp f g x := by rw [S.tag_comp', m.p_mul]
  res_unit f x := by rw [S.tag_unit', m.p_one]; rfl

/-- Action on labels. -/
def label : S.Down E.Label := m.t.prod m.profile

/-- Action on the kernel. -/
def onA : S.Down E.A :=
  m.d.sub E.asub fun f _ hx => by
    have h := m.lifted f (E.mem_asub.mp hx)
    rw [map_zero, map_zero] at h
    exact E.mem_asub.mpr h

/-- Action on liftable labels. -/
def onB : S.Down E.B :=
  m.label.sub E.bsub fun f _ hx => E.mem_bsub.mpr (m.lifts f (E.mem_bsub.mp hx))

/-- Action on lifts. -/
def onC : S.Down E.C :=
  (m.label.prod m.d).sub E.csub fun f _ hx => E.mem_csub.mpr (m.lifted f (E.mem_csub.mp hx))

/-- Action on zero-profile lifts. -/
def onC₀ : S.Down E.C₀ :=
  (m.t.prod m.d).sub E.c₀sub fun f _ hx => by
    have h := m.lifted f (E.mem_c₀sub.mp hx)
    rw [map_zero] at h
    exact E.mem_c₀sub.mpr h

theorem label_res (f : S.Arr Y Z) (x) :
    m.label.res f x = (m.t.res f x.1, m.p (S.tag' f) x.2) := rfl

theorem onA_res (f : S.Arr Y Z) (x) :
    (m.onA.res f x).val = m.d.res f x.val := rfl

theorem onB_res (f : S.Arr Y Z) (x) :
    (m.onB.res f x).val = m.label.res f x.val := rfl

theorem onC_res (f : S.Arr Y Z) (x) :
    (m.onC.res f x).val = (m.label.res f x.val.1, m.d.res f x.val.2) := rfl

theorem onC₀_res (f : S.Arr Y Z) (x) :
    (m.onC₀.res f x).val = (m.t.res f x.val.1, m.d.res f x.val.2) := rfl

theorem label_move (g Y x) :
    m.label.move g Y x = (m.comparison g).label.app Y x := by
  rw [Deck.Down.move, label_res, S.tag_shift']
  rfl

theorem onA_move (g Y x) :
    m.onA.move g Y x = (m.comparison g).onA.app Y x := rfl

theorem onB_move (g Y x) :
    m.onB.move g Y x = (m.comparison g).onB.app Y x :=
  Subtype.ext (m.label_move g Y x.val)

theorem onC_move (g Y x) :
    m.onC.move g Y x = (m.comparison g).onC.app Y x :=
  Subtype.ext (Prod.ext (m.label_move g Y x.val.1) rfl)

theorem onC₀_move (g Y x) :
    m.onC₀.move g Y x = (m.comparison g).onC₀.app Y x := rfl

theorem maps_i : m.onA.Maps m.onC E.i :=
  fun _ _ f _ => Subtype.ext (Prod.ext (map_zero (m.label.res f)) rfl)

theorem maps_π : m.onC.Maps m.onB E.π :=
  fun _ _ _ _ => rfl

theorem maps_i₀ : m.onA.Maps m.onC₀ E.i₀ :=
  fun _ _ f _ => Subtype.ext (Prod.ext (map_zero (m.t.res f)) rfl)

theorem maps_π₀ : m.onC₀.Maps m.t E.π₀ :=
  fun _ _ _ _ => rfl

end Action
end HeckeLFunctions.Lift.Extension
end OAI.NumberTheory.Langlands
