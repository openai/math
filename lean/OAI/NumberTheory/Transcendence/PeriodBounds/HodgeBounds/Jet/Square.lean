module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Frame
public import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
public import OAI.NumberTheory.Transcendence.Curves.Cover.IsChange
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Transcendence.Curves.Cover.Frame


@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems Curves

variable {k G : Type} [Field k] [Group G]

def line (C : PuncturedLineData k) : Line k :=
  ⟨C.divisor, C.divisor_monic.ne_zero⟩

open Polynomial in
def opus {L : Line k} (T : Torsor L.R G) : Cover L :=
  letI := ((algebraMap L.R T).comp (algebraMap k[X] L.R)).toAlgebra
  letI := ((algebraMap L.R T).comp (algebraMap k L.R)).toAlgebra
  {carrier := T
   towerPoly := .of_algebraMap_eq fun _ => rfl
   tower := .of_algebraMap_eq fun _ => rfl}

/-- Torsor on a cage as a cover. -/
abbrev opus' (C : PuncturedLineData k) (T : Torsor C.B G) : Cover (line C) :=
  opus (L := line C) T

lemma opus_origin (C : PuncturedLineData k) (T : Torsor C.B G) :
    algebraMap k (opus' C T) = origin C T :=
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
end

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.SquareFrame

open MarkedSystems Curves
variable {k G : Type} [Field k] [Group G]

open Matrix Cover

variable [CharZero k]

section Adapt

variable {L : Line k} [Fintype G]
  (A : Cover L) (σ : G →* (A →ₐ[L.R] A))
  {x : k} (hx : L.d.eval x ≠ 0)

omit [CharZero k] [Fintype G] in
lemma eval_congr (g : G) {a b} (h : Eval.eval A hx a = Eval.eval A hx b) :
    Eval.eval A hx (σ g a) = Eval.eval A hx (σ g b) := by
  obtain ⟨c,hc⟩ := Eval.kernel A hx (a := a-b) (by rw [map_sub,h,sub_self])
  rw [← sub_eq_zero, ← map_sub, ← map_sub, hc,
    ← IsScalarTower.algebraMap_smul L.R, map_smul, IsScalarTower.algebraMap_smul, Eval.eval_poly_smul]
  simp

/-- Equivariant Reynolds lift. -/
lemma averaged (P : A →ₗ[k] A)
    (test : ∀ a, Eval.eval A hx (P a) = Eval.eval A hx a)
    (factors : ∀ a b, Eval.eval A hx a = Eval.eval A hx b → P a = P b)
    (fil : ∀ n : ℕ, ∀ a ∈ A.W n, P a ∈ A.W n) :
    ∃ Q : A →ₗ[k] A,
      (∀ a, Eval.eval A hx (Q a) = Eval.eval A hx a) ∧
      (∀ a b, Eval.eval A hx a = Eval.eval A hx b → Q a = Q b) ∧
      (∀ n : ℕ, ∀ a ∈ A.W n, Q a ∈ A.W n) ∧
      ∀ g a, σ g (Q a) = Q (σ g a) := by
  let s (g : G) := (σ g).toLinearMap.restrictScalars k
  let Q := (Fintype.card G : k)⁻¹ • ∑ g : G, (s g).comp (P.comp (s g⁻¹))
  have eq (a) : Q a = (Fintype.card G : k)⁻¹ • ∑ g, σ g (P (σ g⁻¹ a)) := by
    simp [Q, s]
  have mul (g h) (a) : σ g (σ h a) = σ (g*h) a := by rw [map_mul]; rfl
  refine ⟨Q, fun a => ?_, fun a b h => ?_, fun n a ha => ?_, fun h a => ?_⟩
  · have (g : G) : Eval.eval A hx (σ g (P (σ g⁻¹ a))) = Eval.eval A hx a := by
      rw [eval_congr A σ hx g (test _), mul, mul_inv_cancel, map_one]
      rfl
    simp_rw [eq, map_smul, map_sum, this]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k,
      inv_smul_smul₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]
  · simp_rw [eq, fun g => factors _ _ (eval_congr A σ hx g h)]
  · rw [eq]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ =>
      map_mem_W (σ g) (fil n _ (map_mem_W _ ha)))
  · have sc (c : k) (x : A) : σ h (c • x) = c • σ h x :=
      (s h).map_smul c x
    rw [eq, eq, sc, map_sum]
    refine congrArg _ (Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => ?_)
    simp only [Equiv.coe_mulLeft, mul, _root_.mul_inv_rev, inv_mul_cancel_right]

include hx in
lemma frame_right (hG : Fintype.card G = A.deg) :
    ∃ (F : A.Frame G) (S : G → Matrix G G k),
      ∀ g j, σ g (F j) = ∑ i, S g i j • F i := by
  classical
  -- As in exists_frame_adapted.
  let E := Eval.eval A hx
  have hall : Submodule.span k (⋃ n : ℕ, E '' (A.W n)) = ⊤ := by
    refine top_unique fun v _ => Submodule.subset_span ?_
    obtain ⟨n, a, ha, rfl⟩ := Eval.exists_lift A hx v
    exact Set.mem_iUnion.mpr ⟨n, a, ha, rfl⟩
  obtain ⟨b, w, hb, hmin⟩ := exists_basis_weighted (I := G) _ hall (by simpa)
  choose v hv he using hb
  -- Average to lift equivariantly.
  let P := (b.constr k v).comp E
  have eq (a) : P a = ∑ i, b.repr (E a) i • v i := by
    unfold P
    rw [LinearMap.comp_apply, b.constr_apply_fintype k]
    rfl
  have fil (n : ℕ) (a : A) (ha : a ∈ A.W n) : P a ∈ A.W n := by
    rw [eq]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hz : b.repr (E a) i = 0
    · rw [hz, zero_smul]; exact Submodule.zero_mem _
    have le : w i ≤ n := not_lt.mp fun h => hz (hmin n _ ⟨a, ha, rfl⟩ i h)
    exact Submodule.smul_mem _ _ (A.W_mono (by exact_mod_cast le) (hv i))
  obtain ⟨Q,test,factors,qfil,act⟩ := averaged A σ hx P
    (fun a => show E (P a) = E a by simp [eq, he])
    (fun _ _ h => congrArg (b.constr k v) h)
    fil
  have ee (i) : E (Q (v i)) = b i := (test _).trans (he i)
  obtain ⟨F, hF, -⟩ := frame_of_specialization hx _ w hG (fun i => qfil _ _ (hv i)) (by
    intro n a ha
    refine ⟨b.repr (E a), hmin n _ ⟨a, ha, rfl⟩, Eval.kernel A hx ?_⟩
    change E _ = _
    simp [ee])
  refine ⟨F, fun g => of fun i j => b.repr (E (σ g (v j))) i, fun g j => ?_⟩
  simp_rw [of_apply, hF, act, ← map_smul, ← map_sum]
  apply factors
  change E _ = E _
  simp [he]

end Adapt

/-! ### Constant right-equivariantizing matrix -/

section
variable {P : Type} [CommRing P] [Fintype G]

def sweep {K : Type} [CommRing K] (S : G → Matrix G G K) (v : G → K) :
    Matrix G G K :=
  of fun i j => (S j⁻¹ *ᵥ v) i

def Linked (S : G → Matrix G G P) (X : Matrix G G P) : Prop :=
  ∀ g i j, X (i*g) j = (X * S g) i j

lemma sweep_link {S : G → Matrix G G P} {X : Matrix G G P} (h : Linked S X) (v i j) :
    (X * sweep S v) i j = (X *ᵥ v) (i*j⁻¹) := by
  change (X *ᵥ (S j⁻¹ *ᵥ v)) i = _
  rw [mulVec_mulVec]
  exact congrArg (fun r => r ⬝ᵥ v) (funext fun k => (h _ _ k).symm)

lemma sweep_map {K R : Type} [CommRing K] [CommRing R] (S : G → Matrix G G K)
    (v) (f : K →+* R) :
    (sweep S v).map f = sweep (fun g => (S g).map f) (f ∘ v) := by
  ext
  simp [sweep, mulVec, dotProduct]

open MvPolynomial

variable [DecidableEq G]

lemma exists_right [Nontrivial P] (c : k →+* P) (S : G → Matrix G G k) (X₀ : GL G P)
    (h : Linked (fun g => (S g).map c) X₀.val) :
    ∃ Q : GL G k, ∀ X : Matrix G G P, Linked (fun g => (S g).map c) X →
      ∀ i j g, (X * Q.val.map c) (i*g) (j*g) = (X * Q.val.map c) i j := by
  let poly := (sweep (fun g => (S g).map MvPolynomial.C) MvPolynomial.X).det
  have mapP {R : Type} [CommRing R] (f : k →+* R) (v) :
      eval₂Hom f v poly = (sweep (fun g => (S g).map f) v).det := by
    unfold poly
    rw [RingHom.map_det]
    change ((sweep _ _).map (eval₂Hom f v)).det = _
    rw [sweep_map]
    congr 2
    · ext
      simp
    · ext
      simp
  obtain ⟨v,hv⟩ : ∃ v, (sweep S v).det ≠ 0 := by
    by_contra! z
    have zero : poly = 0 := MvPolynomial.funext fun v => by
      simpa [z] using mapP (RingHom.id _) v
    let v := X₀⁻¹.val *ᵥ (Pi.single 1 1)
    have hit : X₀.val * sweep (fun g => (S g).map c) v = 1 := by
      ext i j
      rw [sweep_link h]
      unfold v
      rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
      simp [Pi.single_apply, one_apply, mul_inv_eq_one]
    apply zero_ne_one (α := P)
    rw [← det_one (n := G), ← hit, det_mul, ← mapP, zero, map_zero, mul_zero]
  have hu : IsUnit (sweep S v) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hv)
  refine ⟨hu.unit, fun X hX i j g => ?_⟩
  rw [IsUnit.unit_spec, sweep_map, sweep_link hX, sweep_link hX]
  simp [mul_assoc]

end

section Matrices

variable {R : Type} [CommRing R] [Fintype G] [DecidableEq G]

lemma convolution {X Y : Matrix G G R} (m : X * Y = 1)
    {x y : G → R} (xr : ∀ i j, X i j = x (i * j⁻¹)) (yr : ∀ i j, Y i j = y (i * j⁻¹)) (h : G) :
    ∑ g, x g * y (g⁻¹ * h) = if h = 1 then 1 else 0 := by
  simpa [Matrix.mul_apply, xr, yr, Matrix.one_apply] using
    (Equiv.sum_comp (Equiv.inv G) (fun j ↦ X 1 j * Y j h⁻¹)).trans
      (congrArg (fun A => A 1 h⁻¹) m)

end Matrices

open Classical

variable [Fintype G]

lemma normalize {R : Type} [CommRing R] {T : Torsor R G}
    (x y : G → T)
    (u : ∀ h, ∑ g, x g * y (g⁻¹ * h) = if h = 1 then 1 else 0)
    (v : ∀ h, ∑ g, y g * x (g⁻¹ * h) = if h = 1 then 1 else 0)
    (a : ∀ g h, T.act g (x h) = x (g * h))
    (b : ∀ g h, T.act g⁻¹ (y h) = y (h * g)) :
    Nonempty (Square T) := by
  let c := ∑ g, x g
  let d := ∑ g, y g
  have norm : c * d = 1 := by
    calc
      _ = ∑ g, ∑ h, x g * y (g⁻¹ * h) := by
        rw [show c = ∑ g, x g from rfl, Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [← Finset.mul_sum, show d = ∑ h, y (g⁻¹ * h) from
          (Equiv.sum_comp (Equiv.mulLeft g⁻¹) y).symm]
      _ = 1 := by rw [Finset.sum_comm]; simp [u]
  have norm' : d * c = 1 := (mul_comm ..).trans norm
  have c_act (g) : T.act g c = c := by
    rw [show c = ∑ g, x g from rfl, map_sum]
    simp_rw [a]
    exact Equiv.sum_comp (Equiv.mulLeft g) x
  have d_act (g) : T.act g⁻¹ d = d := by
    rw [show d = ∑ g, y g from rfl, map_sum]
    simp_rw [b]
    exact Equiv.sum_comp (Equiv.mulRight g) y
  exact ⟨{
    F g := d * x g
    F' g := c * y g
    prod h := by simp_rw [mul_mul_mul_comm d _ c, norm', one_mul]; exact u h
    prod' h := by simp_rw [mul_mul_mul_comm c _ d, norm, one_mul]; exact v h
    aug := by rw [← Finset.mul_sum]; exact norm'
    aug' := by rw [← Finset.mul_sum]; exact norm
    deck g h := by rw [map_mul, d_act, a]
    deck' g h := by rw [map_mul, c_act, b] }⟩

variable {L : Line k} (T : Torsor L.R G)

/-- Action homomorphism. -/
def action : G →* (opus T →ₐ[L.R] opus T) :=
  (AlgEquiv.toAlgHomHom L.R T).comp T.act

omit [CharZero k] in
lemma card (x : L.R →+* ℂ) : Fintype.card G = (opus T).deg := by
  obtain ⟨p⟩ := T.nonempty x
  let e : G ≃ Sol x (opus T) := Equiv.ofBijective _ (T.bijective_pushSol p)
  let := Fintype.ofEquiv _ e
  exact (Fintype.card_congr e).trans (Sol.card x)

section Assemble

variable {T} (B : Module.Basis G L.R (opus T))

def X : Matrix G G (opus T) :=
  .of fun g j => action T g (B j)

omit [CharZero k] in
lemma x_unit (i : k →+* ℂ) : IsUnit (X B) := by
  let Y : Matrix G G (opus T) :=
    .of fun j g => action T g ((opus T).traceDual B j)
  suffices h : X B * Y = 1 from ⟨⟨_, _, h, _root_.mul_eq_one_comm.mp h⟩, rfl⟩
  ext a b
  refine (opus T).pt_ext i fun p => ?_
  suffices p.toRingHom.mapMatrix (X B * Y) = p.toRingHom.mapMatrix 1 from
    congrArg (fun M => M a b) this
  rw [map_mul, map_one]
  let x := ((opus T).res p).toRingHom
  let q : Sol x T := ⟨p.toRingHom, fun _ => rfl⟩
  have spl : Sol.IsSplitting (A := opus T) (fun g => q.comp (action T g)) := by
    refine .of_injective ?_ (card T x)
    intro g h e
    apply inv_injective
    apply (T.bijective_pushSol q).injective
    ext u
    rw [T.pushSol_apply, T.pushSol_apply, inv_inv, inv_inv]
    exact congrArg (fun r => r u) e
  exact spl.matrix_mul ((opus T).dual B)

end Assemble

omit [CharZero k] in
lemma of_matrix
    (U V : Matrix G G T) (uv : U * V = 1) (vu : V * U = 1)
    (shift : ∀ i j g, U (i*g) (j*g) = U i j)
    (act : ∀ g i j, T.act g (U i j) = U (g*i) j) :
    Nonempty (Square T) := by
  have shift' (i j g) : V (i*g) (j*g) = V i j := by
    let e := Equiv.mulRight g
    have : U.submatrix e e = U := Matrix.ext fun _ _ => shift _ _ _
    have h : U * V.submatrix e e = 1 := by
      rw [← this, submatrix_mul_equiv, uv, submatrix_one_equiv]
    exact congrArg (fun M => M i j) (left_inv_eq_right_inv vu h).symm
  have row (i j) : U i j = U (i * j⁻¹) 1 := by simpa using (shift i j j⁻¹).symm
  have row' (i j) : V i j = V (i * j⁻¹) 1 := by simpa using (shift' i j j⁻¹).symm
  let u := fun i => U i 1
  let v := fun i => V i 1
  refine normalize u v
    (convolution uv (x := u) (y := v) row row')
    (convolution vu (x := v) (y := u) row' row)
    (fun g h => act g h 1) ?_
  intro g h
  let e := Equiv.mulLeft g⁻¹
  let φ : Matrix G G T →+* Matrix G G T := (T.act g⁻¹).toRingHom.mapMatrix
  have l : φ V * φ U = 1 := by rw [← map_mul, vu, map_one]
  have r : φ U * V.submatrix id e = 1 := by
    have : φ U = U.submatrix e (Equiv.refl _) := Matrix.ext fun _ _ => act _ _ _
    rw [this, show id = ⇑(Equiv.refl G) from rfl, submatrix_mul_equiv, uv, submatrix_one_equiv]
  change φ V h 1 = _
  rw [left_inv_eq_right_inv l r]
  change V h (g⁻¹ * 1) = _
  rw [row', mul_one, inv_inv]

lemma finish {T : Torsor L.R G} [Nontrivial (opus T)]
    (B : Module.Basis G L.R (opus T)) (S : G → Matrix G G k)
    (act : ∀ g j, action T g (B j) = ∑ i, S g i j • B i)
    (ι : k →+* ℂ) : Nonempty (Square T) := by
  let c := algebraMap k (opus T)
  have link : Linked (fun g => (S g).map c) (X B) := by
    intro g i j
    change action T (i*g) (B j) = ∑ l, action T i (B l) * c (S g l j)
    rw [map_mul]
    change ((action T i).restrictScalars k) (action T g (B j)) = _
    rw [act, map_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_smul, Algebra.smul_def]; exact mul_comm ..
  obtain ⟨Q, q⟩ := exists_right c S (x_unit B ι).unit link
  obtain ⟨Y, h⟩ := isUnit_iff_exists_inv.mp ((x_unit B ι).mul (Q.isUnit.map c.mapMatrix))
  apply of_matrix T _ Y h (_root_.mul_eq_one_comm.mp h) (q _ link)
  intro g i j
  change ((action T g).restrictScalars k)
    (∑ l, action T i (B l) * (algebraMap k (opus T)) (Q.val l j)) =
    ∑ l, action T (g * i) (B l) * c (Q.val l j)
  rw [map_sum, map_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, AlgHom.commutes]; rfl

public lemma build (i : k →+* ℂ) : Nonempty (Square T) := by
  obtain ⟨x,hx⟩ : ∃ x, L.d.eval x ≠ 0 := by
    by_contra! h
    exact L.ne (Polynomial.funext fun x => by simp [h])
  let z : Sol (RingHom.id k) L.R := L.eval _ x (by simpa using Ne.isUnit hx)
  have c := card T (i.comp z.toRingHom)
  obtain ⟨B,S,act⟩ := frame_right (opus T) (action T) hx c
  obtain ⟨p⟩ := T.nonempty (i.comp z.toRingHom)
  have : Nontrivial (opus T) := p.toRingHom.domain_nontrivial
  exact finish B.toBasis S act i

public theorem of_prerequisites : SquareFrame :=
  fun i C _ _ _ T => build (L := line C) T i

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.SquareFrame
end

/-!
# Base change for cages

Specialize the torsor by a map on constants. Uses IsChange.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems Curves

variable {A A' R G : Type} [CommRing A] [CommRing A'] [CommRing R] [Group G]
variable (C : PuncturedLineData A) (T : Torsor C.B G) (b : A →+* A')

lemma change_cage : IsChange b (C.mapB b) := by
  refine ⟨C.mapB_base b, ?_⟩
  intro K _ g
  constructor
  · intro x y e
    have w := congrArg (fun z => z C.w) e
    change x.toRingHom (C.mapB b C.w) = y.toRingHom (C.mapB b C.w) at w
    rw [C.mapB_w] at w
    have h := (C.map b).hom_ext (fun _ ↦ (x.commutes' _).trans (y.commutes' _).symm) w
    apply Sol.ext; exact (DFunLike.congr_fun h :)
  · intro x
    have a : ∀ j ∈ (C.map b).holes, IsUnit (x C.w - g j) := by
      intro j hj
      obtain ⟨i,h,rfl⟩ := C.mem_map_iff.mp hj
      simpa using (C.w_clear i h).map x
    refine ⟨⟨(C.map b).ptHom g _ a, (C.map b).ptHom_base g _ a⟩, ?_⟩
    suffices h : ((C.map b).ptHom g _ a).comp (C.mapB b) = x.toRingHom by
      apply Sol.ext; exact (DFunLike.congr_fun h :)
    apply C.hom_ext <;> simp

/-- The base-changed torsor, with change-of-rings evidence. -/
structure Belt where
  S : Torsor (C.map b).B G
  inc : T →+* S
  vertical : IsChange (C.mapB b) inc
  deck (g : G) (t : T) : S.act g (inc t) = inc (T.act g t)

lemma belt_exists : Nonempty (Belt C T b) := by
  let := (C.mapB b).toAlgebra
  exact ⟨⟨T.baseChange _, Algebra.TensorProduct.includeRight.toRingHom,
    IsChange.tensor _ _ _, fun g t => T.baseAct_tmul _ g _ t⟩⟩

namespace Belt

variable {C T b} (z : Belt C T b)

/-- Base change property with respect to *constants*. -/
lemma change :
    letI := (origin C T).toAlgebra
    letI := (origin (C.map b) z.S).toAlgebra
    IsChange b z.inc := by
  let := (origin C T).toAlgebra
  let := (origin (C.map b) z.S).toAlgebra
  have : IsScalarTower A C.B T := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A' (C.map b).B z.S := .of_algebraMap_eq fun _ => rfl
  exact (change_cage C b).vertical z.vertical

abbrev root : A' →+* z.S := origin (C.map b) z.S

lemma base (u : A) :
    z.inc (origin C T u) = z.root (b u) := by
  let := (origin C T).toAlgebra
  let := (origin (C.map b) z.S).toAlgebra
  exact z.change.commutes u

lemma ind {P : z.S → Prop}
    (mul : ∀ s t, P (z.root s * z.inc t)) (add : ∀ x y, P x → P y → P (x+y)) (x) :
    P x := by
  let := (origin C T).toAlgebra
  let := (origin (C.map b) z.S).toAlgebra
  refine z.change.induction ?_ add x
  simpa [Algebra.smul_def]

lemma ext {x y : z.S →+* R} (a : x.comp z.root = y.comp z.root)
    (t : x.comp z.inc = y.comp z.inc) : x = y := by
  let := (origin C T).toAlgebra
  let := (origin (C.map b) z.S).toAlgebra
  exact z.change.hom_ext (DFunLike.congr_fun a :) (DFunLike.congr_fun t :)

lemma through (σ : A' →+* R) (x : T →+* R)
    (h : ∀ u, x (origin C T u) = σ (b u)) :
    ∃ y : z.S →+* R, y.comp z.root = σ ∧ y.comp z.inc = x := by
  let := (origin C T).toAlgebra
  let := (origin (C.map b) z.S).toAlgebra
  exact ⟨z.change.lift σ x h,
    RingHom.ext (z.change.lift_algebraMap σ x h),
    RingHom.ext (z.change.lift_apply σ x h)⟩

lemma coord_inc : z.inc (coord C T) = coord (C.map b) z.S := by
  rw [coord, z.vertical.commutes, C.mapB_w]; rfl

lemma push (g : G) (y : z.S →+* R) :
    T.push g (y.comp z.inc) = (z.S.push g y).comp z.inc := by
  ext; simp only [RingHom.comp_apply, Torsor.push_apply, z.deck]

end Belt

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
end
