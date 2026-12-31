module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EigerRibbon
public import OAI.NumberTheory.Langlands.AG.Space.Lift

/-!
# Turning land and lines
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Shape _root_.CategoryTheory
variable {R : Roster} {S : Shape R}

instance (f : Fan S) : Space.IsPerfect R.p f.land :=
  inferInstanceAs (Space.IsPerfect _ (f.wp.perfection _))

namespace Fan
open Space

theorem prodPerfect {X Y : Space R.k} [IsPerfect R.p X] [IsPerfect R.p Y] :
    IsPerfect R.p (X ×ₛ Y) where
  bijective _ := Function.Bijective.prodMap (IsPerfect.bijective ..) (IsPerfect.bijective ..)

variable (f : Fan S)
variable {A B C : R.Alg}

def raw : S.drivers ×ₛ f.land ⟶ f.wp where
  app z := Driver.turnWP z.1 f (f.γ.app z.2)
  naturality φ z := by erw [Driver.map_turnWP, ← f.γ.naturality]; rfl

def roll : S.drivers ×ₛ f.land ⟶ f.land :=
  letI := prodPerfect (X := S.drivers) (Y := f.land)
  perfection.homLift R.p f.raw

def turn (s : S.Driver A) (x : f.land A) := f.roll.app (s, x)

lemma γ_turn (s : S.Driver A) (x : f.land A) :
    f.γ.app (f.turn s x) = s.turnWP f (f.γ.app x) :=
  letI := prodPerfect (X := S.drivers) (Y := f.land)
  congrArg (fun h => h.app (s, x)) (perfection.homLift_proj R.p f.raw)

lemma map_turn (φ : A ⟶ B) (s : S.Driver A) (x : f.land A) :
    f.land.map φ (f.turn s x) = f.turn (s.map φ) (f.land.map φ x) :=
  (f.roll.naturality φ (s, x)).symm

lemma land_hom_ext {X : Space R.k} [IsPerfect R.p X] {g h : X ⟶ f.land}
    (e : ∀ {A} (x : X A), f.γ.app (g.app x) = f.γ.app (h.app x)) : g = h :=
  perfection.hom_ext R.p (Space.hom_ext (fun _ x => e x))

lemma one_turn (x : f.land A) : f.turn 1 x = x := by
  let g : f.land ⟶ f.land := {
    app := f.turn 1
    naturality := fun φ z => by rw [map_turn, Driver.one_map]
  }
  have : g = 𝟙 _ := f.land_hom_ext fun _ =>
    (f.γ_turn ..).trans (Driver.one_turnWP ..)
  exact congrArg (fun h => h.app x) this

set_option backward.isDefEq.respectTransparency.types false in
lemma mul_turn (s t : S.Driver A) (x : f.land A) :
    f.turn (s*t) x = f.turn s (f.turn t x) := by
  let X := S.drivers ×ₛ (S.drivers ×ₛ f.land)
  let g : X ⟶ f.land := {
    app z := f.turn ((show S.Driver _ from z.1)*(show S.Driver _ from z.2.1)) z.2.2
    naturality := fun φ z => by rw [map_turn, Driver.mul_map]; rfl
  }
  let h : X ⟶ f.land := {
    app z := f.turn z.1 (f.turn z.2.1 z.2.2)
    naturality := fun φ z => by rw [map_turn, map_turn]; rfl
  }
  let := prodPerfect (X := S.drivers) (Y := f.land)
  let : IsPerfect R.p X := prodPerfect
  have : g = h := f.land_hom_ext fun z => by
    simp only [g, h, γ_turn, Driver.mul_turnWP]
  exact congrArg (fun a => a.app (s, t, x)) this

lemma Represents.turn {f : Fan S} {z : S.LandVec A} {x}
    (h : f.Represents z x) (s : S.Driver A) :
    f.Represents (s.turn f z) (f.turn s x) := by
  have e : WP.Rep f.w (f.γ.app (f.turn s x)).val (s.turn f z) := by
    rw [γ_turn]
    apply Driver.rep_turnWP
    rw [← h.eq]
    exact ⟨h.regular, rfl⟩
  exact ⟨e.1, WP.Vec.pt_of_rep _ _ e⟩

def q (x : f.land A) : f.form A →ₗ[A] f.line.sheaf.obj x :=
  (WP.q f.w S.landForms).appL (f.γ.app x)

lemma q_surj (x : f.land A) : Function.Surjective (f.q x) :=
  WP.Arrow.qsurj f.w (f.γ.app x)
lemma q_ker (x : f.land A) : (f.q x).ker = Driver.ker f (f.γ.app x) :=
  WP.Arrow.qker f.w (f.γ.app x)
lemma q_natural {x : f.land A} {y : f.land B} (φ : A ⟶ B)
    (hx : f.land.map φ x = y) (a) :
    f.line.sheaf.map φ hx (f.q x a) = f.q y (f.forms.map φ (x := ()) rfl a) :=
  ((WP.q f.w S.landForms).naturality φ ((f.γ.naturality φ x).symm.trans
    (congrArg _ hx)) a).symm

private lemma lift_helper {k M N P : Type} [CommRing k]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module k M] [Module k N] [Module k P]
    (u : M →ₗ[k] N) (v : M →ₗ[k] P) (hu : Function.Surjective u)
    (h : u.ker ≤ v.ker) : ∃ a : N →ₗ[k] P, ∀ x, a (u x) = v x := by
  refine ⟨(u.ker.liftQ v h).comp (u.quotKerEquivOfSurjective hu).symm.toLinearMap,
    fun x => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
    show (u.quotKerEquivOfSurjective hu).symm (u x) = u.ker.mkQ x from
      (u.quotKerEquivOfSurjective hu).symm_apply_eq.mpr rfl]
  rfl

variable (s : S.Driver A) {x y : f.land A}

theorem spin_exists (h : f.turn s x = y) :
    ∃ g : f.line.sheaf.obj x →ₗ[A] f.line.sheaf.obj y,
      ∀ a, g (f.q x a) = f.q y (s⁻¹.coeff f a) := by
  apply lift_helper _ ((f.q y).comp (s⁻¹.coeff f)) (f.q_surj x)
  rw [LinearMap.ker_comp, q_ker, q_ker, ← h, γ_turn, Driver.ker_turnWP]
  intro v hv
  rwa [Submodule.mem_comap, Submodule.mem_comap, Driver.right_coeff]

def spin (h : f.turn s x = y) := (f.spin_exists s h).choose
lemma spin_q (h : f.turn s x = y) (a) :
    f.spin s h (f.q x a) = f.q y (s⁻¹.coeff f a) :=
  (f.spin_exists s h).choose_spec _

lemma spin_boundary (h : f.turn s x = y) :
    f.spin s h (f.boundary.eval x) = f.boundary.eval y := by
  change f.spin s h (f.q x ((WP.U f.w S.landForms).app () 1)) = _
  erw [spin_q, Driver.coeff_U]
  rfl

lemma spin_bij (h : f.turn s x = y) : Function.Bijective (f.spin s h) := by
  have e : f.turn s⁻¹ y = x := by
    rw [← h, ← mul_turn, inv_mul_cancel, one_turn]
  refine Function.bijective_iff_has_inverse.mpr ⟨f.spin s⁻¹ e, fun a => ?_, fun a => ?_⟩
  · obtain ⟨b, rfl⟩ := f.q_surj x a
    rw [spin_q, spin_q, inv_inv, Driver.right_coeff]
  · obtain ⟨b, rfl⟩ := f.q_surj y a
    rw [spin_q, spin_q, inv_inv, Driver.left_coeff]

lemma spin_natural (t : S.Driver B) {x' y' : f.land B}
    (φ : A ⟶ B)
    (h : f.turn s x = y) (h' : f.turn t x' = y')
    (hx : f.land.map φ x = x') (hy : f.land.map φ y = y')
    (he : s.map φ = t) (a) :
    f.line.sheaf.map φ hy (f.spin s h a) = f.spin t h' (f.line.sheaf.map φ hx a) := by
  obtain ⟨b, rfl⟩ := f.q_surj x a
  erw [spin_q, q_natural, q_natural, spin_q]
  erw [Driver.coeff_natural _ _ φ b, Driver.map_inv, he]

lemma spin_mul {z : f.land A} (t u : S.Driver A) (he : u = s * t)
    (i : f.turn s y = z) (j : f.turn t x = y) (h : f.turn u x = z) (a) :
    f.spin s i (f.spin t j a) = f.spin u h a := by
  obtain ⟨b, rfl⟩ := f.q_surj x a
  rw [spin_q, spin_q, spin_q, he, mul_inv_rev, Driver.mul_coeff]

end Fan
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
