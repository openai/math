module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.ChangeOfTests
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.FamilyData
public import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Paths
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Spread

/-!
# Betti screen

A frame at the anchor fiber. Seat encoded by rational matrix J in
this frame. `Screening`: the entire relation "codes a valid seat"
is a step function of parameters. Moreover given any code, there
are tables (semialgebraic step functions) for monodromy and cusp marks,
in all scaled specializations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open AlgebraicGeometry CategoryTheory Matrix MumfordTate.M Curves Betti Groups Marked Tame

variable {n r : ℕ} {A B : Type} [CommRing A] [CommRing B]
variable {k : Type} [Field k]
variable {i j : Type}

namespace Rig

variable (Q : Rig n r B)

abbrev spot (b : B →+* ℂ) : Q.plane b := ⟨_,Q.clear_point b⟩
abbrev Spot (b : B →+* ℂ) (P : Shape) := Seat Q.toScene P b (Q.spot b)
abbrev FiberCell := Q.fiber Q.a
abbrev Mark (j : Type) := Frame Q.FiberCell r j

/-- The scaled pull of a seat. -/
def set {P : Shape} (s : k →+* ℂ) {t : B →+* k} {c : kˣ}
    {S : Scene n r k} (u : Q.toScene.Cart S t c) :
    Q.Spot (s.comp t) P → Seat S P s (Q.anchor s u) :=
  u.seat rfl (by change s c * s _ = _; rw [← map_mul,Q.here_spec]; rfl)

lemma set_surj {P : Shape} (s : k →+* ℂ) {t : B →+* k} {c : kˣ}
    {S : Scene n r k} (u : Q.toScene.Cart S t c) :
    Function.Surjective (Q.set (P := P) s u) :=
  u.seat_surjective _ _

lemma set_valid [StiffGeometry] [Flashes]
    (s : k →+* ℂ) {t : B →+* k} {c : kˣ} {S : Scene n r k}
    (u : Q.toScene.Cart S t c) {P : Shape} (D : Q.Spot (s.comp t) P) :
    (Q.set s u D).Valid ↔ D.Valid :=
  u.seat_valid ..

abbrev model {t : B →+* k} {c : kˣ}
    {S : Scene n r k} (u : Q.toScene.Cart S t c) :
    Fiber Q.FiberCell t where
  cell := S.fiber (Q.here t c)
  π := u.atFiber (Q.here_spec t c)
  cart := u.isCart_atFiber _

/-- Coordinates of the seat. -/
abbrev code (F : Mark Q j) {b : B →+* ℂ} {P : Shape}
    (D : Q.Spot b P) : Matrix j P.I ℚ :=
  (F.b (Sp.pt b)).toMatrix (D.atBasis Q.a rfl)

variable [StiffGeometry]

def Accepts (F : Mark Q j) (b : B →+* ℂ) (P : Shape)
    (J : Matrix j P.I ℚ) : Prop :=
  ∃ D : Q.Spot b P, Q.code F D = J ∧ D.Valid

end Rig

/-- Readout parameters, plus rational coordinates for the seat. -/
structure Key (i j : Type) extends Readout i where
  coord : Matrix j shape.I ℚ

/-- Panel minus the readout part. -/
structure Grid (B : Type) [CommRing B] (P : Shape) where
  mon (N M : ℕ) : (Sp B).pt ℂ × ℂ × Vertices N × Vertices M → GL P.I ℤ
  mark (N : ℕ) : (Sp B).pt ℂ × ℂ × Vertices N → (P.I → ℤ)
  mon_step (N M : ℕ) : Step (mon N M)
  mark_step (N : ℕ) : Step (mark N)

abbrev Key.panel (K : Key i j) (g : Grid B K.shape) : Panel B i :=
  ⟨K.toReadout,g.mon,g.mark,g.mon_step,g.mark_step⟩

section
variable [StiffGeometry] [DecidableEq j] [Fintype j]

structure Screen (Q : Rig n r B) (F : Q.Mark j) : Prop where
  step : Step (fun b : (Sp B).pt ℂ => Q.Accepts F b.toRingHom)
  tables {i : Type} (K : Key i j) :
    ∃ g : Grid B K.shape, ∀ {k : Type} [Field k] (s : k →+* ℂ)
      {t : B →+* k} {c : kˣ} {S : Scene n r k} (u : Q.toScene.Cart S t c)
      (D : Q.Spot (s.comp t) K.shape), Q.code F D = K.coord →
      (K.panel g).Verifies (Sp.pt (s.comp t)) (s c) (Q.set s u D)

/-- Geometry-only assembly node. -/
class Screening : Prop where
  screen [StiffGeometry] {B : Type} [CommRing B]
    [Algebra ℚ B] [Algebra.FiniteType ℚ B]
    {n r : ℕ} {j : Type} [DecidableEq j] [Fintype j]
    (Q : Rig n r B) (F : Q.Mark j) :
    Screen Q F

end

namespace Rig

open Module Cell

variable (Q : Rig n r B) (F : Q.Mark j)
variable (s : k →+* ℂ) {t : B →+* k} {c : kˣ} {S : Scene n r k}
variable (u : Q.toScene.Cart S t c) {P : Shape} (D : Q.Spot (s.comp t) P)

lemma code_set :
    (F.frames s (Q.model u)).b.toMatrix ((Q.set s u D).atBasis (Q.here t c) rfl) =
      Q.code F D := by
  have e (b : (Sp B).pt ℂ) (hb : (Sp.map t).pt (Sp.pt s) = b) :
      (F.frames s (Q.model u)).b =
        (F.b b).map ((Q.model u).cart.pullBEquiv ℚ r hb) := by subst b; rfl
  rw [code,e _ (Scene.Cart.pt_comp rfl)]
  ext a i
  rw [Basis.toMatrix_apply,Basis.toMatrix_apply,Basis.map_repr,LinearEquiv.trans_apply]
  congr 2
  exact LinearEquiv.symm_apply_eq _ |>.mpr (u.pull_atBasis (Q.here_spec t c) rfl rfl rfl _ D i).symm

local notation "ι" => algebraMap ℚ ℂ

variable [Fintype j] [DecidableEq j]

lemma gauge_code [Marked.Core] (g : Gauge s) (m : GL P.I ℂ) :
    let J := (Q.code F D).map ι
    J * m.val = (((Template.cell F).gsys s t).T g).val * J ↔
      m = ((Q.set s u D).universal (Q.here t c) rfl).T g := by
  dsimp only
  let a := (Q.set s u D).atBasis (Q.here t c) rfl
  let b := (F.frames s (Q.model u)).b
  let J := (Q.code F D).map ι
  rw [(Marked.Core.frame F).gsys_cell s (Q.model u)]
  change J * m.val = (g.gl _ _ b).val * J ↔ m = g.gl _ _ a
  have ej : (b.toMatrix a).map ι = J := congrArg (·.map ι) (Q.code_set F s u D)
  have e : J * (g.gl _ _ a).val = (g.gl _ _ b).val * J := by
    rw [← ej]
    have h := g.pull_matrix (𝟙 _) a b
    simp only [pullMat,pullB,pullS_id,LinearMap.toMatrixOver,
               LinearMap.toMatrix_eq_basisToMatrix] at h
    exact h
  have k : (a.toMatrix b).map ι * J = 1 := by
    rw [← ej, ← Matrix.map_mul, Basis.toMatrix_mul_toMatrix,
      Basis.toMatrix_self, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [← e]
  refine ⟨fun h => Units.ext ?_, fun h => by rw [h]⟩
  rw [← Matrix.one_mul m.val,← k, Matrix.mul_assoc,h,← Matrix.mul_assoc,k,Matrix.one_mul]

end Rig

/-! ## Visible gauges

A purely matrix predicate for the gauge image. It will be tested on
an upper envelope.
-/

variable [DecidableEq i] [Fintype i] [DecidableEq j] [Fintype j]

abbrev Combo (i j : Type) := j ⊕ i ⊕ Unit

abbrev Rig.combo (Q : Rig n r B) (F : Q.Mark j) (T : Template B i) :
    Template B (Combo i j) :=
  (Template.cell F).sum (T.sum .tate)

namespace Key

abbrev pack (x : GL j ℂ) (y : GL i ℂ) (v : GL Unit ℂ) : GL (Combo i j) ℂ :=
  glSum (x,glSum (y,v))

def Shows (K : Key i j) (r : ℕ) (M : Matrix (Combo i j) (Combo i j) ℂ) : Prop :=
  ∀ x y v, (pack x y v).val = M → ∀ m : GL K.shape.I ℂ,
    let J := K.coord.map (algebraMap ℚ ℂ)
    J * m.val = x.val * J →
      IsGood m.val K.shape.bC.val K.shape.bC.val
        ((gl1 v).val⁻¹ ^ r) (tblock m.val) ∧
      K.L.map (algebraMap ℤ ℂ) * (shadow m).val * K.R.map (algebraMap ℤ ℂ) =
        (K.den : ℂ) • ((gl1 v)^((K.twist : ℕ) : ℤ) • y).val

def Sharp (K : Key i j) (r : ℕ) (G : Set (Matrix (Combo i j) (Combo i j) ℂ)) : Prop :=
  ∀ m ∈ G, K.Shows r m

lemma pack_inj {x x' : GL j ℂ} {y y' : GL i ℂ} {v v' : GL Unit ℂ}
    (e : (pack x y v).val = (pack x' y' v').val) :
    x = x' ∧ y = y' ∧ v = v' := by
  rw [pack,glSum_val,glSum_val,pack,glSum_val,glSum_val] at e
  refine ⟨Units.ext ?_,Units.ext ?_,Units.ext ?_⟩
  · simpa using congrArg Matrix.toBlocks₁₁ e
  · simpa using congrArg (·.toBlocks₂₂.toBlocks₁₁) e
  · simpa using congrArg (·.toBlocks₂₂.toBlocks₂₂) e

variable [Marked.Core]

lemma sharp_iff (K : Key i j)
    (Q : Rig n r B) (F : Q.Mark j) (T : Template B i)
    (s : k →+* ℂ) {t : B →+* k} {c : kˣ} {S : Scene n r k}
    (u : Q.toScene.Cart S t c) (D : Q.Spot (s.comp t) K.shape)
    (e : Q.code F D = K.coord) :
    K.Sharp r ((Q.combo F T).image s t) ↔
      (Q.set s u D).Stable (Q.here t c) rfl ∧
      K.Sees ((Q.set s u D).univ (Q.here t c) rfl) (T.gsys s t) := by
  let m := ((Q.set s u D).universal (Q.here t c) rfl).T
  let x := ((Template.cell F).gsys s t).T
  let y := (T.gsys s t).T
  let v := (GSys.tate s).T
  have ev (g : Gauge s) : (gl1 (v g)).val⁻¹ = g.chi := by
    rw [show (gl1 (v g)).val = _ from GSys.tate_gl1 s g,inv_inv]
  have pack_eq (g : Gauge s) :
      ((Q.combo F T).gsys s t).T g = pack (x g) (y g) (v g) := by
    dsimp only [x]
    simp only [Template.gsys]
    rfl
  have conj (g : Gauge s) (p : GL K.shape.I ℂ) :
      let J := K.coord.map (algebraMap ℚ ℂ)
      J * p.val = (x g).val * J ↔ p = m g := by
    rw [← e]
    exact Q.gauge_code F s u D g p
  constructor
  · intro h
    have p (g : Gauge s) := h _ ⟨g,rfl⟩ (x g) (y g) (v g)
      (congrArg Units.val (pack_eq g)).symm (m g) ((conj g _).mpr rfl)
    refine ⟨fun g => ?_,fun g => ?_⟩
    · rw [← ev]
      exact (p g).1
    · rw [Seat.univ_T,RSys.tateTwist_T]
      exact (p g).2
  · rintro ⟨hs,hr⟩ _ ⟨g,rfl⟩ x' y' v' hp m' _ hm
    obtain ⟨rfl,rfl,rfl⟩ := pack_inj (hp.trans (congrArg Units.val (pack_eq g)))
    obtain rfl := (conj g m').mp hm
    rw [ev]
    refine ⟨hs g,?_⟩
    have h := hr g
    rw [Seat.univ_T,RSys.tateTwist_T] at h
    exact h

end Key

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
