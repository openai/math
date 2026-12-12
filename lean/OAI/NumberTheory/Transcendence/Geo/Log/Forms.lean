module

public import OAI.NumberTheory.Transcendence.Geo.Log.Diff
public import OAI.NumberTheory.Transcendence.Deep.CDGA.Exterior
import OAI.NumberTheory.Transcendence.Deep.CDGA.Eps

/-!
# De Rham complex

For `D : Diff P` this constructs the differential on the exterior algebra of
`D.Omega` extending `D.dx` and killing `D.dlog`.

* `D.cdga : CDGA`
* Total ring `D.Forms`; generators `D.of`, `D.Dx`, `D.Dlog`.
* Degree 0 and 1 generators `D.base`, `D.dx₁`, `D.dlog₁`.
* Functoriality: `Allows.map`.
* Universal property maps to other CDGAs: `IsMap.lift`, `hom_ext`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff
open GA

variable {A : Type*} [CommRing A] {P : Prelog A} (D : Diff P)

/-! ## Building the differential -/

public abbrev rawGA := Exterior A D.Omega

private def delta : A →+ D.rawGA.Piece 1 :=
  (Exterior.gen _ _).toLinearMap.toAddMonoidHom.comp D.dx

private def tau (x : P.M) : D.rawGA.Piece 1 := Exterior.gen _ _ (D.dlog x)

private lemma deriv0 : D.IsDeriv (Exterior.base A D.Omega).toRingHom D.delta D.tau :=
  D.isDeriv.map (Exterior.genSL _ _)

private def jet : Jet A D.rawGA where
  base := (Exterior.base _ _).toRingHom
  δ := D.delta
  δ_mul := D.deriv0.mul

private lemma deriv_push : D.IsDeriv D.jet.push
    (fun x => Jet.up _ (D.delta x)) (fun x => Jet.up _ (D.tau x)) where
  add _ _ := by rw [map_add, map_add]
  mul := D.jet.push_mul
  log_mul _ _ := by rw [D.deriv0.log_mul, map_add]
  α x := D.jet.push_log (D.deriv0.α x)
  const h := by rw [D.deriv0.const h, map_zero]
  logConst h := by rw [D.deriv0.logConst h, map_zero]
  chain h := by
    obtain ⟨g, e, t⟩ := D.dd h
    exact D.jet.push_chain (D.deriv0.chain h) g e (fun i => D.deriv0.chain (t i))

private def theta : Hom D.rawGA D.rawGA.jet := Exterior.lift _ D.deriv_push.lift

private lemma theta_of (x) :
    D.theta.f (algebraMap A _ x) = D.jet.push x :=
  Exterior.lift_algebraMap ..

private lemma theta_dx (x) :
    D.theta.f (D.delta x) = Jet.up _ (D.delta x) :=
  (Exterior.lift_ι _ D.deriv_push.lift (D.dx x)).trans
    (congrArg Piece.val (D.deriv_push.lift_dx x))

private lemma theta_tau (x) :
    D.theta.f (D.tau x) = Jet.up _ (D.tau x) :=
  (Exterior.lift_ι _ D.deriv_push.lift (D.dlog x)).trans
    (congrArg Piece.val (D.deriv_push.lift_dlog x))

@[elab_as_elim]
private lemma raw_induction {p : D.rawGA → Prop} (w : D.rawGA)
    (of : ∀ x, p (algebraMap A _ x)) (Dx : ∀ x, p (D.delta x)) (Dlog : ∀ x, p (D.tau x))
    (mul : ∀ x y, p x → p y → p (x*y)) (add : ∀ x y, p x → p y → p (x+y)) : p w := by
  refine Exterior.induction w of ?_ mul add
  intro m
  refine omega_induction m Dx Dlog ?_ ?_
  · intro _ _ h k; rw [map_add]; exact add _ _ h k
  · intro _ _ h; rw [map_smul, Algebra.smul_def]; exact mul _ _ (of _) h

private lemma jet_sec (w : D.rawGA) : Eps.re (D.theta.f w) = w := by
  induction w using D.raw_induction with
  | of x => rw [theta_of]; rfl
  | Dx x => rw [theta_dx]; rfl
  | Dlog x => rw [theta_tau]; rfl
  | mul _ _ h k => rw [map_mul, Eps.re_mul, h, k]
  | add _ _ h k => rw [map_add, Eps.re_add, h, k]

public def wkD : D.rawGA →+ D.rawGA := D.theta.jetD

public lemma wkD_isD : D.rawGA.IsD D.wkD :=
  D.theta.jetD_isD D.jet_sec

private lemma wkD_of (x) : D.wkD (algebraMap A _ x) = D.delta x :=
  congrArg Eps.im (D.theta_of x)

private lemma wkD_Dx (x) : D.wkD (D.delta x) = 0 :=
  congrArg Eps.im (D.theta_dx x)

private lemma wkD_Dlog (x) : D.wkD (D.tau x) = 0 :=
  congrArg Eps.im (D.theta_tau x)

public lemma wkD_sq (w : D.rawGA) : D.wkD (D.wkD w) = 0 := by
  induction w using D.raw_induction with
  | of x => rw [wkD_of, wkD_Dx]
  | Dx x => rw [wkD_Dx, map_zero]
  | Dlog x => rw [wkD_Dlog, map_zero]
  | mul _ _ h k => rw [D.wkD_isD.d_d_mul, h, k, zero_mul, mul_zero, add_zero]
  | add _ _ h k => rw [map_add, map_add, h, k, add_zero]

@[expose] public section

/-- De Rham algebra. -/
@[implicit_reducible] def cdga := D.wkD_isD.cdga D.wkD_sq

instance : Algebra A D.cdga := inferInstanceAs (Algebra A D.rawGA)
instance {i} : Module A (D.cdga.Piece i) := inferInstanceAs (Module A (D.rawGA.Piece i))
instance : Algebra A D.cdga.deg0 := inferInstanceAs (Algebra A D.rawGA.deg0)

abbrev Forms := D.cdga.carrier

def of : A →+* D.Forms := algebraMap A _

def ι : D.Omega →ₗ[A] D.Forms := Exterior.ι A

def Dx : A →+ D.Forms := D.ι.toAddMonoidHom.comp D.dx

def Dlog (x : P.M) : D.Forms := D.ι (D.dlog x)

def base : A ≃+* D.cdga.deg0 := Exterior.base _ _

def gen : D.Omega ≃ₗ[A] D.cdga.Piece 1 := Exterior.gen _ _

def dx₁ : A →+ D.cdga.Piece 1 := D.gen.toLinearMap.toAddMonoidHom.comp D.dx

def dlog₁ (x : P.M) : D.cdga.Piece 1 := D.gen (D.dlog x)

@[simp, norm_cast] lemma coe_smul {i} (x : A) (w : D.cdga.Piece i) :
    (x • w : D.cdga.Piece i).val = x • w.val := rfl

@[simp] lemma algebraMap_of : algebraMap A D.cdga = D.of := rfl

@[simp] lemma algebraMap_base : algebraMap A D.cdga.deg0 = D.base.toRingHom := rfl

@[simp] lemma coe_base (x) : (D.base x : D.cdga) = D.of x := rfl
@[simp] lemma coe_gen (w) : (D.gen w : D.cdga) = D.ι w := rfl
@[simp] lemma coe_dx₁ (x) : (D.dx₁ x : D.cdga) = D.Dx x := rfl
@[simp] lemma coe_dlog₁ (x) : (D.dlog₁ x : D.cdga) = D.Dlog x := rfl

@[simp] lemma gen_dx (x) : D.gen (D.dx x) = D.dx₁ x := rfl
@[simp] lemma gen_dlog (x) : D.gen (D.dlog x) = D.dlog₁ x := rfl
@[simp] lemma ι_dx (x) : D.ι (D.dx x) = D.Dx x := rfl
@[simp] lemma ι_dlog (x) : D.ι (D.dlog x) = D.Dlog x := rfl

lemma smul_def (x : A) (w : D.Forms) : x • w = D.of x * w := Algebra.smul_def x w

@[simp] lemma base_smul (x) (w : D.Forms) : D.base x • w = x • w := (D.smul_def x w).symm

@[simp] lemma base_smul_piece (x) {i} (w : D.cdga.Piece i) : D.base x • w = x • w :=
  Piece.ext (D.base_smul x w.val)

lemma ι_injective : Function.Injective D.ι := Exterior.ι_injective ..

lemma of_injective : Function.Injective D.of :=
  Piece.val_injective.comp D.base.injective

lemma isDeriv₁ : D.IsDeriv D.base.toRingHom D.dx₁ D.dlog₁ :=
  D.isDeriv.map (Exterior.genSL _ _)

lemma Dx_mul (x y) : D.Dx (x * y) = D.of x * D.Dx y + D.of y * D.Dx x :=
  congrArg Piece.val (D.isDeriv₁.mul x y)

lemma Dlog_mul (x y) : D.Dlog (x * y) = D.Dlog x + D.Dlog y :=
  congrArg Piece.val (D.isDeriv₁.log_mul x y)

lemma Dx_α (x) : D.Dx (P.α x) = D.of (P.α x) * D.Dlog x :=
  congrArg Piece.val (D.isDeriv₁.α x)

@[elab_as_elim]
lemma forms_induction {p : D.Forms → Prop} (w : D.Forms)
    (of : ∀ x, p (D.of x)) (Dx : ∀ x, p (D.Dx x)) (Dlog : ∀ x, p (D.Dlog x))
    (mul : ∀ x y, p x → p y → p (x*y)) (add : ∀ x y, p x → p y → p (x+y)) : p w :=
  D.raw_induction w of Dx Dlog mul add

lemma ga_ext {T : GA} {φ ψ : Hom D.cdga T}
    (of : ∀ x, φ.f (D.of x) = ψ.f (D.of x))
    (Dx : ∀ x, φ.f (D.Dx x) = ψ.f (D.Dx x))
    (Dlog : ∀ x, φ.f (D.Dlog x) = ψ.f (D.Dlog x)) : φ = ψ :=
  Hom.ext fun w => D.forms_induction w of Dx Dlog
    (by intros; rw [map_mul, map_mul]; congr 1)
    (by intros; rw [map_add, map_add]; congr 1)

namespace IsDeriv

variable {D} {T : GA} {f : A →+* T.deg0} {δ : A → T.Piece 1} {τ : P.M → T.Piece 1}

/-- Extend to a graded algebra map. -/
def gaLift (h : D.IsDeriv f δ τ) : Hom D.cdga T := Exterior.lift f h.lift

@[simp] lemma gaLift_of (h : D.IsDeriv f δ τ) (x) :
    h.gaLift.f (D.of x) = f x :=
  Exterior.lift_algebraMap ..

@[simp] lemma gaLift_ι (h : D.IsDeriv f δ τ) (w) :
    h.gaLift.f (D.ι w) = h.lift w :=
  Exterior.lift_ι ..

@[simp] lemma gaLift_Dx (h : D.IsDeriv f δ τ) (x) :
    h.gaLift.f (D.Dx x) = δ x := by
  rw [← ι_dx, gaLift_ι, lift_dx]

@[simp] lemma gaLift_Dlog (h : D.IsDeriv f δ τ) (x) :
    h.gaLift.f (D.Dlog x) = τ x := by
  rw [← ι_dlog, gaLift_ι, lift_dlog]

end IsDeriv

@[simp] lemma d_of (x) : D.cdga.d (D.of x) = D.Dx x := D.wkD_of x
@[simp] lemma d_Dx (x) : D.cdga.d (D.Dx x) = 0 := D.wkD_Dx x
@[simp] lemma d_Dlog (x) : D.cdga.d (D.Dlog x) = 0 := D.wkD_Dlog x

@[simp] lemma of_mem (x) : D.of x ∈ D.cdga.deg 0 := (D.base x).property
@[simp] lemma ι_mem (w) : D.ι w ∈ D.cdga.deg 1 := (D.gen w).property
@[simp] lemma Dx_mem (x) : D.Dx x ∈ D.cdga.deg 1 := (D.dx₁ x).property
@[simp] lemma Dlog_mem (x) : D.Dlog x ∈ D.cdga.deg 1 := (D.dlog₁ x).property

lemma cdga_nonneg : D.cdga.Nonneg := Exterior.nonneg _ _

@[simp] lemma sign_of (x) : D.cdga.sign (D.of x) = D.of x :=
  D.cdga.sign_deg_zero (D.of_mem x)
@[simp] lemma sign_Dx (x) : D.cdga.sign (D.Dx x) = -D.Dx x :=
  D.cdga.sign_deg_one (D.Dx_mem x)
@[simp] lemma sign_Dlog (x) : D.cdga.sign (D.Dlog x) = -D.Dlog x :=
  D.cdga.sign_deg_one (D.Dlog_mem x)

lemma of_comm (x) (w : D.Forms) : D.of x * w = w * D.of x := Algebra.commutes x w

lemma d_smul (x : A) (w : D.Forms) :
    D.cdga.d (x • w) = D.Dx x * w + x • D.cdga.d w := by
  rw [D.smul_def, CDGA.d_mul, d_of, sign_of, D.smul_def]

@[simp] lemma diff_base (x) : D.cdga.diff (show (0 : ℤ) + 1 = 1 from rfl) (D.base x) = D.dx₁ x :=
  Piece.ext (D.d_of x)

@[simp] lemma Dx_eq_zero (x) : D.Dx x = 0 ↔ D.dx x = 0 := map_eq_zero_iff _ D.ι_injective
@[simp] lemma Dlog_eq_zero (x) : D.Dlog x = 0 ↔ D.dlog x = 0 := map_eq_zero_iff _ D.ι_injective

lemma Dx_chain {n u x du} (h : D.chain n u x du) :
    D.Dx u = ∑ i, D.of (du i) * D.Dx (x i) := by
  rw [← ι_dx, D.dx_chain h, map_sum]
  simp only [map_smul, D.smul_def, ι_dx]

/-! ## Universal property -/

variable {T : CDGA}

lemma hom_ext {φ ψ : D.cdga.Hom T}
    (of : ∀ x, φ.f (D.of x) = ψ.f (D.of x))
    (log : ∀ x, φ.f (D.Dlog x) = ψ.f (D.Dlog x)) : φ = ψ :=
  CDGA.Hom.toGA_injective (D.ga_ext of (by
    intro x
    rw [← d_of, φ.map_d, ψ.map_d, of]) log)

lemma map_d_of_gaHom (φ : Hom D.cdga T)
    (of : ∀ x, φ.f (D.Dx x) = T.d (φ.f (D.of x)))
    (log : ∀ x, T.d (φ.f (D.Dlog x)) = 0)
    (w : D.Forms) : φ.f (D.cdga.d w) = T.d (φ.f w) := by
  induction w using D.forms_induction with
  | of x => rw [d_of, of]
  | Dx x => rw [d_Dx, of, CDGA.d_d, map_zero]
  | Dlog x => rw [d_Dlog, map_zero, log]
  | mul _ _ h k =>
    rw [CDGA.d_mul, map_add, map_mul, map_mul, φ.map_sign, h, k, map_mul, CDGA.d_mul]
  | add _ _ h k => rw [map_add, map_add, h, k, map_add, map_add]

/-- Data defining a CDGA morphism. -/
structure IsMap (T : CDGA) (f : A →+* T) (τ : P.M → T) : Prop where
  mem x : f x ∈ T.deg 0
  log_mem x : τ x ∈ T.deg 1
  closed x : T.d (τ x) = 0
  log_mul (x y) : τ (x*y) = τ x + τ y
  α x : T.d (f (P.α x)) = f (P.α x) * τ x
  const {x} : D.const x → T.d (f x) = 0
  logConst {x} : D.logConst x → τ x = 0
  chain {n u x du} : D.chain n u x du → T.d (f u) = ∑ i, f (du i) * T.d (f (x i))

lemma isMap : D.IsMap D.cdga D.of D.Dlog where
  mem := D.of_mem
  log_mem := D.Dlog_mem
  closed := D.d_Dlog
  log_mul := D.Dlog_mul
  α _ := by rw [d_of, Dx_α]
  const h := by rw [d_of, Dx_eq_zero, D.dx_const h]
  logConst h := by rw [Dlog_eq_zero, D.dlog_const h]
  chain h := by simp only [d_of]; exact D.Dx_chain h

namespace IsMap

variable {D} {f : A →+* T} {τ : P.M → T}

lemma isDeriv (h : D.IsMap T f τ) :
    D.IsDeriv (T.toDeg0 f h.mem) (fun x => (⟨_, T.d_mem (h.mem x)⟩ : T.Piece 1))
      (fun x => ⟨_, h.log_mem x⟩) where
  add x y := Piece.ext (show T.d (f (x+y)) = _ by rw [map_add, map_add]; rfl)
  mul x y := by
    apply Piece.ext
    show T.d (f (x*y)) = f x * T.d (f y) + f y * T.d (f x)
    rw [map_mul, T.d_mul, T.sign_deg_zero (h.mem _), add_comm, T.comm_deg_zero (h.mem y)]
  log_mul _ _ := Piece.ext (h.log_mul ..)
  α _ := Piece.ext (h.α _)
  const c := Piece.ext (h.const c)
  logConst c := Piece.ext (h.logConst c)
  chain c := by apply Piece.ext; rw [Piece.val_sum]; exact h.chain c

/-- CDGA map by universal property. -/
def lift (h : D.IsMap T f τ) : D.cdga.Hom T where
  toGA := h.isDeriv.gaLift
  map_d := D.map_d_of_gaHom _ (fun x => by
      rw [IsDeriv.gaLift_Dx, IsDeriv.gaLift_of]
      rfl)
    (fun x => by rw [IsDeriv.gaLift_Dlog]; exact h.closed x)

@[simp] lemma lift_of (h : D.IsMap T f τ) (x) : h.lift.f (D.of x) = f x :=
  h.isDeriv.gaLift_of x

@[simp] lemma lift_Dx (h : D.IsMap T f τ) (x) : h.lift.f (D.Dx x) = T.d (f x) :=
  h.isDeriv.gaLift_Dx x

@[simp] lemma lift_Dlog (h : D.IsMap T f τ) (x) : h.lift.f (D.Dlog x) = τ x :=
  h.isDeriv.gaLift_Dlog x

lemma map {T' : CDGA} (h : D.IsMap T f τ) (φ : T.Hom T') :
    D.IsMap T' (φ.f.comp f) (fun x => φ.f (τ x)) where
  mem _ := φ.map_mem (h.mem _)
  log_mem _ := φ.map_mem (h.log_mem _)
  closed _ := by rw [← φ.map_d, h.closed, map_zero]
  log_mul _ _ := by rw [h.log_mul, map_add]
  α _ := by rw [RingHom.comp_apply, ← φ.map_d, h.α, map_mul]
  const c := by rw [RingHom.comp_apply, ← φ.map_d, h.const c, map_zero]
  logConst c := by rw [h.logConst c, map_zero]
  chain c := by
    rw [RingHom.comp_apply, ← φ.map_d, h.chain c]
    simp only [map_sum, map_mul, φ.map_d, RingHom.comp_apply]

end IsMap

lemma isMap_of_hom (φ : D.cdga.Hom T) :
    D.IsMap T (φ.f.comp D.of) (fun x => φ.f (D.Dlog x)) :=
  D.isMap.map φ

/-! ## Functoriality -/

variable {D} {B C : Type*} [CommRing B] [CommRing C]
variable {Q : Prelog B} {R : Prelog C} {E : Diff Q} {F : Diff R}
variable {f : A →+* B} {g : B →+* C} {φ : P.Hom Q f} {ψ : Q.Hom R g}

/-- Graded-algebra map given a semilinear map on 1-forms. -/
def gaMap (l : D.Omega →ₛₗ[f] E.Omega) : Hom D.cdga E.cdga := Exterior.map l

@[simp] lemma gaMap_of (l : D.Omega →ₛₗ[f] E.Omega) (x) :
    (gaMap l).f (D.of x) = E.of (f x) :=
  Exterior.map_algebraMap l x

@[simp] lemma gaMap_ι (l : D.Omega →ₛₗ[f] E.Omega) (w) :
    (gaMap l).f (D.ι w) = E.ι (l w) :=
  Exterior.map_ι l w

namespace Allows

def map (h : D.Allows E φ) : D.cdga.Hom E.cdga where
  toGA := gaMap h.omegaMap
  map_d := D.map_d_of_gaHom _
    (by intro; rw [gaMap_of, d_of, ← ι_dx, gaMap_ι, omegaMap_dx, ι_dx])
    (by intro; rw [← ι_dlog, gaMap_ι, omegaMap_dlog, ι_dlog, d_Dlog])

@[simp] lemma map_of (h : D.Allows E φ) (x) : h.map.f (D.of x) = E.of (f x) :=
  gaMap_of h.omegaMap x

@[simp] lemma map_ι (h : D.Allows E φ) (w) : h.map.f (D.ι w) = E.ι (h.omegaMap w) :=
  gaMap_ι h.omegaMap w

@[simp] lemma map_Dx (h : D.Allows E φ) (x) : h.map.f (D.Dx x) = E.Dx (f x) := by
  rw [← ι_dx, map_ι, omegaMap_dx, ι_dx]

@[simp] lemma map_Dlog (h : D.Allows E φ) (x) :
    h.map.f (D.Dlog x) = E.Dlog (φ.map x) := by
  rw [← ι_dlog, map_ι, omegaMap_dlog, ι_dlog]

@[simp] lemma map_base (h : D.Allows E φ) (x) :
    h.map.f0 (D.base x) = E.base (f x) :=
  Piece.ext (h.map_of x)

lemma map_smul (h : D.Allows E φ) (x : A) (w) : h.map.f (x • w) = f x • h.map.f w := by
  rw [D.smul_def, map_mul, map_of, E.smul_def]

def pieceMap (h : D.Allows E φ) (i) : D.cdga.Piece i →ₛₗ[f] E.cdga.Piece i :=
  Exterior.component h.omegaMap i

@[simp] lemma coe_pieceMap (h : D.Allows E φ) (i) (w) :
    (h.pieceMap i w : E.cdga) = h.map.f w := rfl

@[simp] lemma pieceMap_base (h : D.Allows E φ) (x) :
    h.pieceMap 0 (D.base x) = E.base (f x) :=
  h.map_base x

@[simp] lemma pieceMap_gen (h : D.Allows E φ) (w) :
    h.pieceMap 1 (D.gen w) = E.gen (h.omegaMap w) :=
  Piece.ext (h.map_ι w)

@[simp] lemma pieceMap_dx₁ (h : D.Allows E φ) (x) :
    h.pieceMap 1 (D.dx₁ x) = E.dx₁ (f x) :=
  Piece.ext (h.map_Dx x)

@[simp] lemma pieceMap_dlog₁ (h : D.Allows E φ) (x) :
    h.pieceMap 1 (D.dlog₁ x) = E.dlog₁ (φ.map x) :=
  Piece.ext (h.map_Dlog x)

@[simp] lemma map_id : (id D).map = .id _ :=
  D.hom_ext (fun _ => map_of ..) (fun _ => map_Dlog ..)

lemma map_comp (k : E.Allows F ψ) (h : D.Allows E φ) :
    (k.comp h).map = k.map.comp h.map :=
  D.hom_ext (by simp) (by simp)

lemma map_congr (h : D.Allows E φ) {f' : A →+* B} {φ' : P.Hom Q f'}
    (h' : D.Allows E φ') (e : f = f') (e' : φ.map = φ'.map) :
    h.map = h'.map := by
  cases e; cases Prelog.Hom.ext e'; rfl

lemma onto (h : D.Allows E φ) (hf : Function.Surjective f)
    (hh : Function.Surjective h.omegaMap) : h.map.Onto :=
  Exterior.map_onto hf hh

lemma bijective (h : D.Allows E φ) (hf : Function.Bijective f)
    (hh : Function.Bijective h.omegaMap) : h.map.Bijective :=
  Exterior.map_bijective hf hh

end Allows

end

end OAI.NumberTheory.Transcendence.Diff
