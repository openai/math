module

public import OAI.NumberTheory.Transcendence.Curves.Conn.Spec

/-!
# Frame algebra

Gauge laws for connection matrices and their contracted equations.
Flatness passes to frames on tests in a smooth ambient.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Conn

open KaehlerDifferential Matrix CategoryTheory AlgebraicGeometry

variable {n : ℕ} {X Y : SchFT qbar}
variable {c : Connection X n}
variable {A B : Type} [CommRing A] [CommRing B] [Algebra qbar A] [Algebra qbar B]


variable {A' : Type} [CommRing A'] [Algebra qbar A']

namespace Form

theorem entry_pull (f : A →ₐ[qbar] B) (w : Form n A) (i j) :
    pull f w i j = omegaMap f (w i j) := rfl

@[simp]
theorem pull_id (w : Form n A) : pull (AlgHom.id qbar A) w = w := by
  ext; rw [entry_pull, omegaMap_id]

theorem pull_pull (g : B →ₐ[qbar] A') (f : A →ₐ[qbar] B) (w : Form n A) :
    pull g (pull f w) = pull (g.comp f) w := by
  ext; simp only [entry_pull, omegaMap_comp]

theorem _root_.OAI.NumberTheory.Transcendence.Curves.Conn.Strict.pull {w : Form n A} (s : Strict w)
    (f : A →ₐ[qbar] B) : Strict (pull f w) := by
  intro i j h; rw [entry_pull, s _ _ h, map_zero]

variable (g h : GLn n A) (w v : Form n A)

theorem left_add : left g (w + v) = left g w + left g v := by
  ext; simp [left, smul_add, Finset.sum_add_distrib]

theorem right_add : right (w + v) g = right w g + right v g := by
  ext; simp [right, smul_add, Finset.sum_add_distrib]

@[simp] theorem left_one : left 1 w = w := by
  ext; simp [left, one_apply, ite_smul]

@[simp] theorem right_one : right w 1 = w := by
  ext; simp [right, one_apply, ite_smul]

theorem left_left : left g (left h w) = left (g*h) w := by
  ext
  simp [left, mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

theorem right_right : right (right w g) h = right w (g*h) := by
  ext
  simp [right, mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

theorem left_right : left g (right w h) = right (left g w) h := by
  ext
  simp [left, right, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

@[simp] theorem grad_one : grad (1 : GLn n A) = 0 := by
  ext; simp [grad, one_apply, apply_ite (D qbar A)]

theorem grad_mul : grad (g*h) = left g (grad h) + right (grad g) h := by
  ext; simp [grad, left, right, mul_apply, Finset.sum_add_distrib]

@[simp] theorem gauge_one : gauge 1 w = w := by simp [gauge]

theorem gauge_gauge : gauge g (gauge h w) = gauge (g*h) w := by
  simp only [gauge, left_right, left_add, left_left, grad_mul, _root_.mul_inv_rev,
    right_add, right_right, mul_inv_cancel_left]
  abel

theorem pull_gauge (f : A →ₐ[qbar] B) :
    pull f (gauge g w) = gauge (glMap f g) (pull f w) := by
  simp only [gauge, ← map_inv]
  generalize g⁻¹ = u
  ext
  simp [left, right, grad, pull, glMap, omegaMap_smul]

theorem contract_gauge (d : Derivation qbar A A) :
    contract d (gauge g w) = (g.val.map d + g.val * contract d w) * (g⁻¹).val := by
  ext
  simp [contract, gauge, left, right, grad, mul_apply, -smul_add]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Form

/-! ### Base change and transition -/

theorem testMap_val (f : A →ₐ[qbar] B) (x : Test X A) :
    (testMap f x).val = x.val.map f.toRingHom := rfl

theorem testMap_testMap (g : B →ₐ[qbar] A') (f : A →ₐ[qbar] B) (x : Test X A) :
    testMap g (testMap f x) = testMap (g.comp f) x :=
  Subtype.ext (Scheme.pt.map_map ..)

@[simp] theorem testMap_id (x : Test X A) :
    testMap (AlgHom.id qbar A) x = x :=
  Subtype.ext (Scheme.pt.map_id ..)

@[simp] theorem Frame.pt_map (f : A →ₐ[qbar] B) (x : Frame c A) :
    (x.map f).pt = testMap f x.pt :=
  (testMap_testMap ..).symm

theorem Frame.map_map (g : B →ₐ[qbar] A') (f : A →ₐ[qbar] B) (x : Frame c A) :
    (x.map f).map g = x.map (g.comp f) := rfl

@[simp] theorem Frame.map_id (x : Frame c A) : x.map (AlgHom.id qbar A) = x := rfl

theorem Frame.form_map (f : A →ₐ[qbar] B) (x : Frame c A) :
    (x.map f).form = Form.pull f x.form := by
  simp [Frame.form, Frame.map, Tag.form, Tag.map, Form.pull_gauge, Form.pull_pull]
  rfl

variable {x y z : Frame c A}

theorem wire_map (f : A →ₐ[qbar] B) (h : x.pt = y.pt) :
    wire (x.map f) (y.map f) = glMap f (wire x y) := by
  simp [wire, Frame.map, c.natural f x.tag y.tag h]

theorem wire_comp (h : x.pt = y.pt) (k : y.pt = z.pt) :
    wire x y * wire y z = wire x z := by
  unfold wire
  rw [mul_assoc, ← mul_assoc y.g⁻¹, inv_mul_cancel_left,
    mul_assoc, ←mul_assoc (c.change ..), c.cocycle x.tag y.tag z.tag h k, ←mul_assoc]

@[simp] theorem wire_self (x : Frame c A) : wire x x = 1 :=
  mul_right_cancel (by rw [wire_comp (x:=x) rfl rfl, one_mul])

theorem wire_inv (h : x.pt = y.pt) : (wire x y)⁻¹ = wire y x :=
  (eq_inv_of_mul_eq_one_left ((wire_comp h.symm h).trans (wire_self _))).symm

theorem wire_form (h : x.pt = y.pt) :
    x.form = Form.gauge (wire x y) y.form := by
  unfold Frame.form wire
  rw [c.rule x.tag y.tag h, Form.gauge_gauge, Form.gauge_gauge,
    inv_mul_cancel_right]

/-! ### Covariant derivative and curvature -/

namespace Form

abbrev dmat (d : Derivation qbar A A) (a : Sq n A) : Sq n A :=
  a.map d

theorem dmat_mul (d : Derivation qbar A A) (a b : Sq n A) :
    dmat d (a * b) = a * dmat d b + dmat d a * b := by
  ext
  simp [dmat, mul_apply, Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem dmat_sub (d : Derivation qbar A A) (a b : Sq n A) :
    dmat d (a - b) = dmat d a - dmat d b := by
  ext; simp [dmat]

def nabla (w : Form n A) (d : Derivation qbar A A) (a : Sq n A) : Sq n A :=
  dmat d a - contract d w * a

variable (w : Form n A) (d e : Derivation qbar A A)

theorem nabla_gauge (g : GLn n A) (a) :
    nabla (gauge g w) d (g.val * a) = g.val * nabla w d a := by
  rw [nabla, dmat_mul, contract_gauge, mul_assoc, Units.inv_mul_cancel_left,
    nabla, mul_sub, add_mul, mul_assoc]; abel

def curvature : Sq n A :=
  dmat d (contract e w) - dmat e (contract d w) - contract ⁅d, e⁆ w -
    (contract d w * contract e w - contract e w * contract d w)

theorem nabla_bracket (a : Sq n A) :
    nabla w d (nabla w e a) - nabla w e (nabla w d a) =
    nabla w ⁅d, e⁆ a - curvature w d e * a := by
  unfold nabla curvature
  rw [dmat_sub, dmat_sub, dmat_mul, dmat_mul,
    show dmat ⁅d, e⁆ a = dmat d (dmat e a) - dmat e (dmat d a) from rfl]
  simp only [sub_mul, mul_sub, mul_assoc]
  abel

theorem flat_iff : Flat w ↔ ∀ d e, curvature w d e = 0 :=
  forall_congr' fun _ => forall_congr' fun _ => sub_eq_zero.symm

theorem flat_iff_nabla : Flat w ↔ ∀ d e a,
    nabla w d (nabla w e a) - nabla w e (nabla w d a) = nabla w ⁅d, e⁆ a := by
  rw [flat_iff]
  simp_rw [nabla_bracket, sub_eq_self]
  exact forall_congr' fun _ => forall_congr' fun _ =>
    ⟨fun h a => by rw [h, zero_mul], fun h => by simpa using h 1⟩

theorem Flat.gauge {w : Form n A} (h : Flat w) (g : GLn n A) :
    Flat (gauge g w) := by
  rw [flat_iff_nabla] at h ⊢
  intro d e a
  rw [← Units.mul_inv_cancel_left g a]
  simp_rw [nabla_gauge, ← mul_sub, h]

end Form

open scoped TensorProduct

open TensorProduct in
theorem tensor_zero_test {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Projective R M] [Module.Finite R M] (t : M ⊗[R] M)
    (h : ∀ f g : M →ₗ[R] R, TensorProduct.lid R R (TensorProduct.map f g t) = 0) :
    t = 0 := by
  obtain ⟨k, q, hq⟩ := Module.Finite.exists_fin' R M
  obtain ⟨a, ha⟩ := Module.projective_lifting_property q .id hq
  have zero : TensorProduct.map a a t = 0 := by
    apply (piLeft R _ _).injective
    funext i
    apply (piRight R R _ _).injective
    funext j
    have test (u : M ⊗[R] M) :
        piRight R R R (fun _ : Fin k => R)
            (piLeft R _ (fun _ : Fin k => R) (TensorProduct.map a a u) i) j =
          TensorProduct.map ((LinearMap.proj i).comp a) ((LinearMap.proj j).comp a) u := by
      induction u using TensorProduct.inductionOn with
      | tmul => simp
      | add _ _ ih jh => simp only [map_add, Pi.add_apply, ih, jh]
    apply (TensorProduct.lid R R).injective
    rw [test, h]; simp
  have := congrArg (TensorProduct.map q q) zero
  rw [map_zero, ← LinearMap.comp_apply, ← map_comp, ha] at this
  simpa using this

namespace Form

def alt (u v : Ω[A⁄qbar]) : Ω[A⁄qbar] ⊗[A] Ω[A⁄qbar] :=
  u ⊗ₜ[A] v - v ⊗ₜ[A] u

def exterior (l : List (A × A)) : Ω[A⁄qbar] ⊗[A] Ω[A⁄qbar] :=
  (l.map fun p => alt (D qbar A p.1) (D qbar A p.2)).sum

def tensorCurvature (l : Expressions n A) (i j : Fin n) : Ω[A⁄qbar] ⊗[A] Ω[A⁄qbar] :=
  exterior (l i j) - ∑ k, alt (expressed l i k) (expressed l k j)

def pair (d e : Derivation qbar A A) : Ω[A⁄qbar] ⊗[A] Ω[A⁄qbar] →ₗ[A] A :=
  (TensorProduct.lid A A).toLinearMap.comp
    (TensorProduct.map d.liftKaehlerDifferential e.liftKaehlerDifferential)

variable (d e : Derivation qbar A A)

theorem pair_alt (u v : Ω[A⁄qbar]) :
    pair d e (alt u v) =
      d.liftKaehlerDifferential u * e.liftKaehlerDifferential v -
      e.liftKaehlerDifferential u * d.liftKaehlerDifferential v := by
  simp [pair, alt, mul_comm]

theorem pair_exterior (l : List (A × A)) :
    pair d e (exterior l) =
      d (e.liftKaehlerDifferential (omegaExpr qbar l)) -
      e (d.liftKaehlerDifferential (omegaExpr qbar l)) -
      (⁅d, e⁆).liftKaehlerDifferential (omegaExpr qbar l) := by
  unfold exterior omegaExpr
  induction l with
  | nil => simp
  | cons p l ih =>
    have b (x) : ⁅d, e⁆ x = d (e x) - e (d x) := rfl
    simp [ih, pair_alt, b]
    ring

theorem pair_tensorCurvature (l : Expressions n A) (i j) :
    pair d e (tensorCurvature l i j) = curvature (expressed l) d e i j := by
  simp [tensorCurvature, pair_exterior, curvature, expressed, dmat, contract, mul_apply,
    pair_alt, Finset.sum_sub_distrib]

theorem flat_of_tensor (l : Expressions n A) (h : ∀ i j, tensorCurvature l i j = 0) :
    Flat (expressed l) := by
  rw [flat_iff]
  intro d e; ext i j
  rw [← pair_tensorCurvature, h, map_zero]; rfl

section
variable [Algebra.Smooth qbar A]

theorem pair_detect (u : Ω[A⁄qbar] ⊗[A] Ω[A⁄qbar])
    (h : ∀ d e : Derivation qbar A A, pair d e u = 0) : u = 0 := by
  apply tensor_zero_test
  intro f g
  specialize h (f.compDer (D qbar A)) (g.compDer (D qbar A))
  have eq (f : Ω[A⁄qbar] →ₗ[A] A) :
      (f.compDer (D qbar A)).liftKaehlerDifferential = f := by ext; simp
  simpa [pair, eq] using h

theorem Flat.tensor {l : Expressions n A} (h : Flat (expressed l)) (i j) :
    tensorCurvature l i j = 0 := by
  apply pair_detect
  intro d e
  rw [pair_tensorCurvature, (flat_iff _).mp h]; rfl

end

end Form

theorem exists_expressed (w : Form n A) : ∃ l, expressed l = w := by
  choose l h using fun i j => exists_omegaExpr (w i j)
  exact ⟨.of l, Matrix.ext fun i j => h i j⟩

def pushList (f : A →ₐ[qbar] B) (l : List (A × A)) : List (B × B) :=
  l.map (Prod.map f f)

def pushExpr (f : A →ₐ[qbar] B) (l : Expressions n A) : Expressions n B :=
  l.map (pushList f)

theorem omegaMap_list (f : A →ₐ[qbar] B) (l : List (A × A)) :
    omegaMap f (omegaExpr qbar l) = omegaExpr qbar (pushList f l) := by
  simp [omegaExpr, pushList, map_list_sum, List.map_map, Function.comp_def, omegaMap_smul]

theorem expressed_push (f : A →ₐ[qbar] B) (l : Expressions n A) :
    expressed (pushExpr f l) = Form.pull f (expressed l) :=
  Matrix.ext fun _ _ => (omegaMap_list ..).symm

namespace Form

variable (f : A →ₐ[qbar] B)

def tensorMap :
    Ω[A⁄qbar] ⊗[A] Ω[A⁄qbar] →ₛₗ[f.toRingHom] Ω[B⁄qbar] ⊗[B] Ω[B⁄qbar] :=
  let m : Ω[A⁄qbar] →ₛₗ[f.toRingHom] Ω[B⁄qbar] :=
    { omegaMap f with toFun := omegaMap f, map_smul' := omegaMap_smul f }
  TensorProduct.map m m

theorem tensorMap_alt (u v) :
    tensorMap f (alt u v) = alt (omegaMap f u) (omegaMap f v) := by
  rw [alt, tensorMap, map_sub, TensorProduct.map_tmul, TensorProduct.map_tmul]; rfl

theorem tensorMap_curvature (l : Expressions n A) (i j) :
    tensorMap f (tensorCurvature l i j) = tensorCurvature (pushExpr f l) i j := by
  rw [tensorCurvature, tensorCurvature, map_sub, map_sum, expressed_push]
  have hExt (t : List (A × A)) :
      tensorMap f (exterior t) = exterior (pushList f t) := by
    induction t with
    | nil => exact (tensorMap f).map_zero
    | cons p t ih =>
      change tensorMap f (alt (D qbar A p.1) (D qbar A p.2) + exterior t) =
        alt (D qbar B (f p.1)) (D qbar B (f p.2)) + exterior (pushList f t)
      rw [map_add, tensorMap_alt, ih]
      simp
  rw [hExt]
  exact congrArg₂ _ rfl (Finset.sum_congr rfl fun _ _ => tensorMap_alt ..)

theorem Flat.pull [Algebra.Smooth qbar A] {w : Form n A} (h : Flat w) :
    Flat (pull f w) := by
  obtain ⟨l, rfl⟩ := exists_expressed w
  rw [← expressed_push]
  exact flat_of_tensor _ fun i j => by rw [← tensorMap_curvature, h.tensor, map_zero]

end Form

-- Similar localization strategy as Mathlib's Module.Invertible.tensorProductComm_eq_refl.
open TensorProduct in
theorem tensor_comm_rank_one {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Flat R M] [Module.Finite R M]
    (h : Module.rankAtStalk (R := R) M = 1) (x y : M) :
    x ⊗ₜ[R] y = y ⊗ₜ[R] x := by
  let p (I : Ideal R) [I.IsMaximal] := LocalizedModule.mkLinearMap I.primeCompl M
  refine Module.eq_of_localization_maximal _ (fun I _ => TensorProduct.map (p I) (p I)) _ _
    (fun I hI => ?_)
  rw [TensorProduct.map_tmul, TensorProduct.map_tmul]
  let i : PrimeSpectrum R := ⟨I, hI.isPrime⟩
  let S := Localization.AtPrime I
  let N := LocalizedModule I.primeCompl M
  have : Module.Free S N := Module.mem_freeLocus (p := i) |>.mp (by rw [Module.freeLocus_eq_univ]; trivial)
  let b := Module.finBasisOfFinrankEq S N (n := 1) (congrFun h i)
  have multiples (u : N) : ∃ a : S, u = a • b 0 :=
    ⟨_, by simpa using (b.sum_repr u).symm⟩
  apply (equivOfCompatibleSMul S R R N N).injective
  change p I x ⊗ₜ[S] p I y = p I y ⊗ₜ[S] p I x
  obtain ⟨r, e⟩ := multiples (p I x)
  obtain ⟨s, k⟩ := multiples (p I y)
  rw [e, k, smul_tmul, smul_tmul s, smul_comm r s]

theorem Form.flat_curve [SmoothCurve qbar A] (w : Form n A) :
    Form.Flat w := by
  have eq (u v : Ω[A⁄qbar]) : alt u v = 0 :=
    sub_eq_zero.mpr (tensor_comm_rank_one SmoothCurve.rankAtStalk u v)
  obtain ⟨l, rfl⟩ := exists_expressed w
  exact flat_of_tensor l (fun i j => by simp [tensorCurvature, exterior, eq])

/-! ### Smooth charts -/

theorem Test.over (x : Test X A) :
    x.val.hom ≫ X.π = Sp.map (algebraMap qbar A) :=
  congrArg Scheme.pt.hom x.property

def Test.arr [Algebra.FiniteType qbar A] (x : Test X A) :
    SFT.aff qbar A ⟶ X :=
  ⟨x.val.hom, x.over⟩

theorem smooth_aff [Algebra.Smooth qbar A] : Smooth (SFT.aff qbar A).π :=
  (HasRingHomProperty.Spec_iff (P := @Smooth)).mpr
    (RingHom.smooth_algebraMap.mpr inferInstance)

theorem Test.smooth [Smooth X.π] (x : Test X A) [Smooth x.val.hom] :
    Algebra.Smooth qbar A :=
  RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth) (φ := CommRingCat.ofHom (algebraMap qbar A))).mp
      (show Smooth (Sp.map _) from x.over ▸ inferInstanceAs (Smooth (x.val.hom ≫ X.π))))

theorem Patch.smooth [Smooth X.π] (p : Patch X n) :
    Algebra.Smooth qbar p.Ring := by
  let := p.openImm
  exact p.pt.smooth

theorem Flat.frame [Smooth X.π] (h : Flat c) (e : Frame c A) :
    Form.Flat e.form := by
  let := (c.atlas.patch e.tag.idx).smooth
  exact ((h e.tag.idx).pull _).gauge _

theorem flat_curve [SmoothCurve qbar A] (c : Connection (SFT.aff qbar A) n) :
    Flat c := by
  let := smooth_aff (A := A)
  intro i
  let p := c.atlas.patch i
  let := p.smooth
  let f := SFT.affPre p.pt.arr
  let : Algebra A p.Ring := f.toAlgebra
  have : IsScalarTower qbar A p.Ring :=
    IsScalarTower.of_algebraMap_eq (fun z => (f.commutes z).symm)
  have : Etale (SFT.affMap f).hom := by
    rw [SFT.affMap_pre]
    change Etale p.pt.val.hom
    let := p.openImm; infer_instance
  have : Algebra.Etale A p.Ring :=
    RingHom.etale_algebraMap.mp
      ((HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom f.toRingHom)).mp
        (inferInstanceAs (Etale (SFT.affMap f).hom)))
  let := SmoothCurve.of_etale qbar A p.Ring
  exact p.form.flat_curve

/-! ### Frames exist -/

theorem Test.factor (i : Test X A) (p : Test X B) (f : Sp B ⟶ Sp A)
    (hf : f ≫ i.val.hom = p.val.hom) :
    ∃ g : A →ₐ[qbar] B, testMap g i = p := by
  have hg : (Sp.pre f).comp (algebraMap qbar A) = algebraMap qbar B :=
    by
      rw [← Sp.pre_map ((Sp.pre f).comp _), Sp.map_comp, Sp.map_pre,
        ← i.over, ← Category.assoc, hf, p.over, Sp.pre_map]
  refine ⟨{ Sp.pre f with commutes' := DFunLike.congr_fun hg },
    Subtype.ext (Scheme.pt.ext ?_)⟩
  change Sp.map (Sp.pre f) ≫ _ = _
  rwa [Sp.map_pre]

theorem Test.open_lift (i : Test X A) (p : Test X B)
    [IsOpenImmersion i.val.hom]
    (h : Set.range p.val.hom ⊆ Set.range i.val.hom) :
    ∃ g : A →ₐ[qbar] B, testMap g i = p :=
  i.factor p _ (IsOpenImmersion.lift_fac _ _ h)

theorem frame_exists (c : Connection X n) {F : Type} [Field F] [Algebra qbar F]
    (p : Test X F) :
    ∃ e : Frame c F, e.pt = p := by
  let t : Sp F := default
  obtain ⟨j, hj⟩ := c.atlas.cover (p.val.hom t)
  let := (c.atlas.patch j).openImm
  obtain ⟨g, hg⟩ := (c.atlas.patch j).pt.open_lift p (by
    rintro _ ⟨s, rfl⟩; rw [Subsingleton.elim s t]; exact hj)
  exact ⟨⟨⟨j, g⟩, 1⟩, hg⟩

theorem Test.map_inj (i : Test X A) [Mono i.val.hom] {f g : A →ₐ[qbar] B}
    (h : testMap f i = testMap g i) : f = g := by
  have e : Sp.map f.toRingHom = Sp.map g.toRingHom :=
    (cancel_mono i.val.hom).mp (congrArg (fun p : Test X B => p.val.hom) h)
  apply_fun Sp.pre at e
  rw [Sp.pre_map, Sp.pre_map] at e
  have k := DFunLike.congr_fun e
  exact AlgHom.ext k

/-! ### Single-chart example -/

variable [Algebra.FiniteType qbar A]

def identity (A : Type) [CommRing A] [Algebra qbar A] [Algebra.FiniteType qbar A] :
    Test (SFT.aff qbar A) A :=
  ⟨⟨𝟙 _⟩, Scheme.pt.ext (Category.id_comp _)⟩

variable (w : Form n A)

def single : Connection (SFT.aff qbar A) n where
  atlas := {
    Index := Unit
    patch := fun _ =>
      { Ring := A
        pt := identity A
        openImm := inferInstanceAs (IsOpenImmersion (𝟙 (Sp A)))
        form := w }
    cover := fun p => ⟨(), p, rfl⟩ }
  change := fun _ _ => 1
  cocycle := by intros; rw [mul_one]
  natural := by intros; rw [map_one]
  rule := by
    intro B _ _ x y h
    have : Mono (identity A).val.hom := inferInstanceAs (Mono (𝟙 (Sp A)))
    rw [Form.gauge_one]
    exact congrArg (fun f => Form.pull f w) ((identity A).map_inj (f:=x.coords) (g:=y.coords) h)

def globalFrame : Frame (single w) A :=
  ⟨⟨(), AlgHom.id _ _⟩, 1⟩

theorem globalFrame_pt : (globalFrame w).pt = identity A :=
  testMap_id _

theorem globalFrame_form : (globalFrame w).form = w :=
  (Form.gauge_one (Form.pull (AlgHom.id qbar A) w)).trans (Form.pull_id _)

theorem unipotent_single (hw : Strict w) : Unipotent (single w) := by
  let a : Adapter (single w) (𝟙 _) :=
    { Ring := A
      pt := identity A
      openImm := inferInstanceAs (IsOpenImmersion (𝟙 (Sp A)))
      frame := globalFrame w
      over := by rw [SFT.pt_id, globalFrame_pt]
      strict := by rwa [globalFrame_form] }
  refine ⟨{a}, fun p => ⟨a, rfl, p, rfl⟩, ?_⟩
  rintro i (rfl : i = a) j (rfl : j = a) B _ _ f g h
  let := a.openImm
  obtain rfl := a.pt.map_inj h
  rw [wire_self]
  intro _ _ _
  simp

end OAI.NumberTheory.Transcendence.Curves.Conn
