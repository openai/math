module

public import Mathlib.RingTheory.Etale.Pi
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Torsor
import OAI.NumberTheory.Transcendence.Deep.Lisse.Affine

/-!
# Split torsors: labels

For constant Tate blocks (*Arithmetic estimates* H, §10). Reuses Lisse's
`solPi`: literally frames one for each group element.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Dummy

open MarkedSystems

variable {R G : Type} [CommRing R]
    {K L : Type*} [CommRing K] [CommRing L]

def frame (x : R →+* K) (g : G) : Sol x (G → R) :=
  ⟨x.comp (Pi.evalAlgHom R (fun _ => R) g), fun _ => rfl⟩

lemma frame_apply (x : R →+* K) (g : G) (t : G → R) :
    frame x g t = x (t g) := rfl

theorem frame_bijective [Finite G] [IsDomain K] (x : R →+* K) :
    Function.Bijective (frame (G := G) x) :=
  EtSite.solPi.bijective

variable [Group G]

def perm (R G : Type) [CommRing R] [Group G] :
    G →* ((G → R) ≃ₐ[R] (G → R)) where
  toFun g := AlgEquiv.piCongrLeft' R (fun _ => R) (Equiv.mulLeft g)
  map_one' := by
    ext f h
    change f (1⁻¹ * h) = f h
    simp
  map_mul' g h := by
    ext f j
    change f ((g * h)⁻¹ * j) = f (h⁻¹ * (g⁻¹ * j))
    rw [mul_inv_rev, mul_assoc]

lemma perm_apply (g : G) (t : G → R) (j) :
    perm R G g t j = t (g⁻¹ * j) := rfl

private lemma frame_perm (x : R →+* K) (g h : G) :
    (frame x g).comp (perm R G h⁻¹) = frame x (h * g) := Sol.ext fun t =>
  show x (t (h⁻¹⁻¹ * g)) = x (t (h * g)) from by rw [inv_inv]

/-- The trivial torsor. -/
def split (R G : Type) [CommRing R] [Group G] [Finite G] : Torsor R G where
  A := G → R
  act := perm R G
  nonempty x := ⟨frame x 1⟩
  unique x y z := by
    obtain ⟨g,rfl⟩ := (frame_bijective x).2 y
    obtain ⟨h,rfl⟩ := (frame_bijective x).2 z
    simp_rw [frame_perm, (frame_bijective x).1.eq_iff, ← eq_div_iff_mul_eq']
    exact existsUnique_eq

variable [Finite G]

def splitMap (R : Type) [CommRing R] {H : Type}
    [Group H] [Finite H] (u : G →* H) :
    TorsorMap u (split R G) (split R H) where
  ψ := AlgHom.pi fun g => Pi.evalAlgHom R (fun _ => R) (u g)
  comm g t := funext fun h => by
    change (t : H → R) (u (g⁻¹ * h)) = (t : H → R) ((u g)⁻¹ * u h)
    rw [map_mul, map_inv]

def eye (x : R →+* K) (g : G) : Sol x (split R G) := frame x g

theorem push_eye (x : R →+* K) (g h : G) :
    (split R G).pushSol h (eye x g) = eye x (h * g) :=
  frame_perm x g h

theorem eye_bijective [IsDomain K] (x : R →+* K) :
    Function.Bijective (eye (G := G) x) := frame_bijective x

variable [IsDomain K]

/-- Label also readable without specifying the base map. -/
def badge (y : split R G →+* K) : G :=
  (Equiv.ofBijective _ (eye_bijective (G := G)
    (y.comp (algebraMap R _)))).symm ⟨y, fun _ => rfl⟩

theorem eye_badge (y : split R G →+* K) :
    (eye (y.comp (algebraMap R _)) (badge y)).toRingHom = y :=
  congrArg Sol.toRingHom
    ((Equiv.ofBijective _ (eye_bijective (G := G)
      (y.comp (algebraMap R _)))).apply_symm_apply ⟨y, fun _ => rfl⟩)

theorem badge_eye (x : R →+* K) (g : G) :
    badge (eye x g).toRingHom = g := by
  let y := eye x g
  have e := eye_badge y.toRingHom
  rw [show y.toRingHom.comp (algebraMap R _) = x from RingHom.ext y.commutes] at e
  exact (eye_bijective x).1 (Sol.ext fun t => congrArg (·.toFun t) e)

theorem badge_push (y : split R G →+* K) (h : G) :
    badge ((split R G).push h y) = h * badge y := by
  conv_lhs => rw [← eye_badge y]
  rw [← Torsor.pushSol_toRingHom, push_eye, badge_eye]

theorem badge_comp [IsDomain L] (σ : K →+* L) (y : split R G →+* K) :
    badge (σ.comp y) = badge y := by
  conv_lhs => rw [← eye_badge y]
  exact badge_eye (σ.comp (y.comp (algebraMap R _))) _

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Dummy
