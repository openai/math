module

public import OAI.NumberTheory.Transcendence.Exponential.RR.KStatement
public import OAI.NumberTheory.Transcendence.Exponential.RR.FParallel
import OAI.NumberTheory.Transcendence.Curves.Connectivity

/-!
# Towers and application of the kernel kit

For an affine base given as a cover of an open line, we also view
the finite étale cover in the instruction theorem as a cover of
the same open line. It is rich in geometric automorphisms thanks to
the Galois cover hypothesis, and has rational sheet; we will apply
the kit to it. We also apply the field bound after a fixed base
extension for the convenience of having i available.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker

variable {k : Type} [Field k] {l : Line k} {A : Cover l}

/-- Tower of finite étale covers over an open line. -/
structure Tower (A : Cover l) where
  Z : Cover l
  [alg : Algebra A Z]
  [tower : IsScalarTower l.R A Z]
  [finite : Module.Finite A Z]
  [etale : Algebra.Etale A Z]

namespace Tower

attribute [instance] alg tower finite etale

variable (T : Tower A)

instance : IsScalarTower k A T.Z :=
  .to₁₃₄ _ l.R _ _

/-- Top member as a cover of the middle. -/
abbrev Y : FinEt k A where
  carrier := T.Z

open Polynomial in
/-- Make any finite étale cover into such a tower, retaining it
definitionally as the top arrow. -/
def of (Y : FinEt k A) : Tower A := by
  letI := Algebra.compHom Y (algebraMap l.R A)
  haveI : IsScalarTower l.R A Y := .of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower k l.R Y := .to₁₂₄ _ _ A _
  letI := Algebra.compHom Y (algebraMap k[X] l.R)
  let Z : Cover l :=
    { carrier := Y
      towerPoly := .of_algebraMap_eq (fun _ => rfl)
      finite := Module.Finite.trans A _
      etale := Algebra.Etale.comp _ A _ }
  exact @Tower.mk _ _ _ _ Z
    (inferInstanceAs (Algebra A Y))
    (inferInstanceAs (IsScalarTower l.R A Y))
    Y.finite Y.etale

@[simp] theorem of_Y (Y : FinEt k A) : (of Y).Y = Y := rfl

/-- In the particular case of a cover of an open line. -/
def line (Y : FinEt k l.R) : Tower (Cover.unit l) :=
  @Tower.mk _ _ _ _ (cover Y) Y.alg₀
    (inferInstanceAs (IsScalarTower l.R l.R Y))
    Y.finite Y.etale

@[simp] theorem line_Y (Y : FinEt k l.R) : (line Y).Y = Y := rfl

/-- Pull from Z to A. -/
def arrow : A →ₐ[l.R] T.Z := IsScalarTower.toAlgHom ..

section
variable {Ω : Type} [Field Ω] {σ : k →+* Ω}

lemma z_restrict (x : Sol σ T.Z) : A.z (x.restrict A) = T.Z.z x :=
  Cover.z_pull T.arrow x

def overFiber {z : Ω} {x : Sol σ A} (hx : A.z x = z)
    (y : Over T.Y x) : T.Z.Fiber σ z :=
  ⟨y.val, (T.z_restrict y.val).symm.trans ((congrArg A.z y.property).trans hx)⟩

def fiberEquiv (z : Ω) :
    (Σ x : A.Fiber σ z, Over T.Y x.val) ≃ T.Z.Fiber σ z where
  toFun p := T.overFiber p.1.property p.2
  invFun y := ⟨⟨y.val.restrict A, (T.z_restrict y.val).trans y.property⟩, ⟨y.val,rfl⟩⟩
  left_inv := by
    rintro ⟨⟨x,hx⟩,⟨y,e⟩⟩
    have : y.restrict A = x := e
    subst x; rfl
  right_inv _ := rfl

end

variable [Algebra k qbar]

def atSheet {a : Point k A} (p : Sheet T.Y a) : K.Sheets T.Z (A.z a) :=
  T.overFiber rfl p

lemma deg [CurveTopo] [CurveConn] (g : GeoConn k A) (a : Point k A) :
    T.Z.deg = A.deg * Nat.card (Sheet T.Y a) := by
  let σ := qbar.val.toRingHom.comp (algebraMap k qbar)
  let v : Sol σ qbar := ⟨qbar.val.toRingHom, fun _ => rfl⟩
  have := g.pathConnected σ
  let z := A.z (a.extend σ)
  have hz := (A.eval_isUnit (a.extend σ)).ne_zero
  have e : T.Z.Fiber σ z ≃ A.Fiber σ z × Sheet T.Y a :=
    (T.fiberEquiv z).symm.trans (Equiv.sigmaEquivProdOfEquiv fun _ =>
      (travel T.Y (.mk (PathConnectedSpace.somePath ..))).trans (frame (.refl _) v).symm)
  simpa only [z, Nat.card_prod, Nat.card_eq_fintype_card,
      T.Z.card_fiber hz, A.card_fiber hz] using Nat.card_congr e

omit [Algebra k qbar] in
lemma deg_unit : (Cover.unit l).deg = 1 := Module.finrank_self _

omit [Algebra k qbar] in
lemma deg_pos {Ω : Type} [Field Ω] [IsAlgClosed Ω] {σ : k →+* Ω}
    (x : Sol σ A) : 0 < A.deg := by
  rw [← A.card_fiber (A.eval_isUnit x).ne_zero]
  exact Fintype.card_pos_iff.mpr ⟨⟨x,rfl⟩⟩

section
open TensorProduct

variable {a : Point k A}
  {m : Line qbar} {Z' : Cover m} (e : Cover.Change (algebraMap k qbar) T.Z Z')

include e in
lemma cohesive (gal : GaloisCover T.Y a) : K.Cohesive Z' := by
  have h := ((connectedSpectrum_iff _).mp (gal.geo qbar)).2
  intro x hx
  simpa using h _ (hx.map e.tensorEquiv.symm)

lemma rich [CurveTopo] [CurveConn] (geo : GeoConn k A)
    (gal : GaloisCover T.Y a) (e : Cover.Change (algebraMap k qbar) T.Z Z') :
    K.Rich Z' A.deg := by
  obtain ⟨p⟩ := gal.nonempty
  choose d fixes moves using gal.deck p
  let f := e.tensorEquiv
  let d' (q) := f.symm.trans ((d q).trans f)
  have fix (q) : (d' q).toAlgHom.toRingHom.comp (algebraMap m.R Z') = algebraMap m.R Z' := by
    refine m.hom_ext (fun x => ?_) ?_
    · rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
      exact (d' q).commutes x
    · change d' q Z'.t = Z'.t
      have ht : f (1 ⊗ₜ[k] algebraMap A T.Z A.t) = Z'.t := by
        simp [f, Cover.t, ← IsScalarTower.algebraMap_apply]
      rw [← ht]
      simp [d', fixes]
  let deck (q) : K.Deck Z' :=
    AlgEquiv.ofRingEquiv (f := (d' q).toRingEquiv) (DFunLike.congr_fun (fix q))
  refine ⟨_, finite_over _, deck, ?_, by rw [e.deg, T.deg geo a]⟩
  intro q q' h
  refine Subtype.ext (Sol.ext fun y => ?_)
  rw [← moves, ← moves]
  have H : d q (1 ⊗ₜ[k] y) = d q' (1 ⊗ₜ[k] y) := by
    apply f.injective
    have h' : d' q (f (1 ⊗ₜ[k] y)) = d' q' (f (1 ⊗ₜ[k] y)) :=
      DFunLike.congr_fun h _
    simpa [d'] using h'
  rw [H]

end

lemma point {a : Point k A} (gal : GaloisCover T.Y a) :
    Nonempty (T.Z.Fiber (.id k) (A.z a)) :=
  gal.point.map (T.overFiber rfl)

end Tower

section
variable {B : Type} [CommRing B] [Algebra k B] [Algebra k qbar] (Y : FinEt k B)
  (s : Set (Point k B))

lemma split_le_iff (F : Subfield qbar) :
    split Y s ≤ F ↔ (∀ x, algebraMap k qbar x ∈ F) ∧ (∀ z : qbar, z^2 = -1 → z ∈ F) ∧
      (∀ a ∈ s, ∀ (p : Sheet Y a) (y), p.val y ∈ F) := by
  simp [split, Subfield.closure_le, Set.union_subset_iff,
    Set.range_subset_iff, Set.iUnion_subset_iff, Set.ofPred_subset, and_assoc]

lemma base_mem (x) : algebraMap k qbar x ∈ split Y s :=
  ((split_le_iff Y s _).mp le_rfl).1 x

lemma sheet_mem {a} (ha : a ∈ s) (p : Sheet Y a) (y) : p.val y ∈ split Y s :=
  ((split_le_iff Y s _).mp le_rfl).2.2 a ha p y

lemma split_mono {s t : Set (Point k B)} (h : s ⊆ t) :
    split Y s ≤ split Y t := by
  obtain ⟨a,b,c⟩ := (split_le_iff Y t _).mp le_rfl
  exact (split_le_iff Y s _).mpr ⟨a, b, fun x hx => c x (h hx)⟩

lemma i_mem (v : qbar →+* ℂ) : ∃ i ∈ split Y s, v i = Complex.I := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : qbar) (show 0 < 2 by decide)
  have hm := ((split_le_iff Y s _).mp le_rfl).2.1 x hx
  have h : v x ^ 2 = Complex.I ^ 2 := by rw [← map_pow, hx]; simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with e|e
  · exact ⟨x,hm,e⟩
  · exact ⟨-x,(split Y s).neg_mem hm, by rw [map_neg,e,neg_neg]⟩

end

open Filter

lemma log_card_nonneg (D : Type) : 0 ≤ log (Nat.card D) := by
  rcases Nat.eq_zero_or_pos (Nat.card D) with h|h
  · simp [h]
  · exact Real.log_nonneg (by exact_mod_cast h)

lemma two_le_R (D : Type) (r : ℕ) : 2 ≤ R D r :=
  (le_add_of_nonneg_right (Real.log_nonneg (by simp))).trans
    (le_add_of_nonneg_right (log_card_nonneg D))

lemma regular_z (a : Point k A) : l.d.eval (A.z a) ≠ 0 :=
  (A.eval_isUnit a).ne_zero

lemma FieldBounds.mono {K₁ : Subfield qbar} {B B' : ℝ} (h : FieldBounds K₁ B) (le : B ≤ B') :
    FieldBounds K₁ B' := K.FieldBound.mono h le

variable [Algebra k qbar]

/-- Parameters of the packet bound fit inside the instruction overhead. -/
lemma eventually_pow_R [CurveTopo] [CurveConn] (geo : GeoConn k A) (a : Point k A) (C : ℕ) :
    ∀ᶠ c : ℕ in atTop, ∀ T : Tower A, GaloisCover T.Y a →
      ∀ (D : Type) (_ : D ≃ Sheet T.Y a) (r : ℕ),
      (2 + log T.Z.deg)^C ≤ R D r ^ c := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1 + log A.deg) (show (1:ℝ) < 2 by norm_num)
  filter_upwards [eventually_ge_atTop ((n+1)*C)] with c hc T gal D e r
  have := gal.nonempty
  have := finite_over (Y := T.Y) (a.extend (algebraMap k qbar))
  have hA : (1 : ℝ) ≤ A.deg := by
    exact_mod_cast Tower.deg_pos (a.extend (algebraMap k qbar))
  have hD : (1 : ℝ) ≤ Nat.card D := by rw [Nat.card_congr e]; exact_mod_cast Nat.card_pos
  have hR : 1 ≤ R D r := le_trans (by norm_num) (two_le_R D r)
  rw [T.deg geo a, ← Nat.card_congr e, Nat.cast_mul, Real.log_mul (by linarith) (by linarith)]
  refine le_trans ?_ (pow_le_pow_right₀ hR hc)
  rw [pow_mul, pow_succ]
  refine pow_le_pow_left₀ (by linarith [Real.log_nonneg hA, Real.log_nonneg hD]) ?_ _
  calc
    _ ≤ R D r + log A.deg := by unfold R; linarith [Real.log_nonneg (show (1:ℝ) ≤ 1 + r by simp)]
    _ ≤ (1 + log A.deg) * R D r := by nlinarith [Real.log_nonneg hA]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hn.le.trans
      (pow_le_pow_left₀ (by norm_num) (two_le_R D r) _)) (by linarith)

variable [NumberField k]

open IntermediateField in
private lemma adjoin_i :
    ∃ (E : IntermediateField k qbar), Nonempty (NumberField E) ∧
      (∀ z : qbar, z^2 = -1 → z ∈ E) := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : qbar) (show 0 < 2 by decide)
  have := adjoin.finiteDimensional (K := k)
    ((Algebra.IsIntegral.isIntegral (R := ℚ) x).tower_top)
  refine ⟨k⟮x⟯, ⟨NumberField.of_module_finite k _⟩, fun z hz => ?_⟩
  have h := mem_adjoin_simple_self k x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz.trans hx.symm) with rfl|rfl
  · exact h
  · exact neg_mem h

namespace Tower

variable [CurveTopo] [CurveConn] [K.Kit]

open Polynomial in
lemma eventually_field (geo : GeoConn k A) (a b : Point k A) :
    ∀ᶠ c : ℕ in atTop, ∀ T : Tower A, GaloisCover T.Y a →
      ∀ (D : Type) (_ : D ≃ Sheet T.Y a) (r : ℕ),
      FieldBounds (split T.Y {a}) (R D r ^ c) ∧
      FieldBounds (split T.Y {a,b}) (R D r ^ c) := by
  obtain ⟨E,⟨_⟩,hE⟩ := adjoin_i (k := k)
  let σ := algebraMap k E
  have reg (x : Point k A) : (l.map σ).d.eval (σ (A.z x)) ≠ 0 := by
    change (l.d.map σ).eval _ ≠ _
    rw [eval_map, eval₂_at_apply]
    exact (_root_.map_ne_zero σ).mpr (regular_z x)
  obtain ⟨C,h⟩ := K.Kit.spec (l.map σ) _ _ (reg a) (reg b) A.deg
  filter_upwards [eventually_pow_R geo a C] with c hc T gal D i r
  let e := T.Z.change σ
  let Z := T.Z.map σ
  let e' : Cover.Change (algebraMap k qbar) T.Z (Z.tensor qbar) :=
    (Z.tensorChange qbar).comp e
  have pt : Nonempty (Z.Fiber (.id _) (σ (A.z a))) := by
    obtain ⟨p⟩ := T.point gal
    refine ⟨(e.fiber (.id _) _).symm ⟨p.val.extend σ, ?_⟩⟩
    exact congrArg σ p.property
  obtain ⟨F,hF,hY,hbound⟩ := (h Z (T.cohesive e' gal) (T.rich geo gal e')
    (.inl pt) (R D r ^ c) (by rw [e.deg]; exact hc T gal D i r)).1
  suffices split T.Y {a,b} ≤ F from
    ⟨hbound _ ((split_mono _ (by simp)).trans this), hbound _ this⟩
  rw [split_le_iff]
  refine ⟨fun x => hF (σ x), fun z hz => hF ⟨z,hE z hz⟩, fun x hx p y => ?_⟩
  let q : K.Sheets Z (σ (A.z x)) :=
    (e.fiber (algebraMap E qbar) _).symm (T.atSheet p)
  rw [show p.val y = q.val (e y) from (e.pt_symm_apply (algebraMap E qbar) p.val y).symm]
  exact hY _ (by simp at hx; rcases hx with rfl|rfl <;> simp) q _

lemma eventually_packet (geo : GeoConn k A) (a b : Point k A) :
    ∀ᶠ c : ℕ in atTop, ∀ T : Tower A, GaloisCover T.Y a →
      ∀ (D : Type) (_ : D ≃ Sheet T.Y a) (r : ℕ),
      Nonempty (K.Packet T.Z (A.z a) (A.z b) (R D r ^ c)) := by
  obtain ⟨C,h⟩ := K.Kit.spec l _ _ (regular_z a) (regular_z b) A.deg
  filter_upwards [eventually_pow_R geo a C] with c hc T gal D i r
  let e := T.Z.tensorChange qbar
  exact (h T.Z (T.cohesive e gal) (T.rich geo gal e) (.inl (T.point gal)) _ (hc T gal D i r)).2

end Tower

/-! ## Kit hypothesis shortcuts for a cover of an open line -/

variable {Y : FinEt k l.R} {a : Point k l.R}

lemma deg_cover [CurveTopo] [CurveConn] (Y : FinEt k l.R) (a : Point k l.R) :
    (cover Y).deg = Nat.card (Sheet Y a) := by
  have h := (Tower.line Y).deg (line_geoConn l) a
  rw [Tower.deg_unit, one_mul] at h
  exact h

omit [NumberField k] in
lemma GaloisCover.cohesive (gal : GaloisCover Y a) :
    K.Cohesive ((cover Y).tensor qbar) :=
  (Tower.line Y).cohesive ((cover Y).tensorChange qbar) gal

lemma GaloisCover.rich [CurveTopo] [CurveConn] (gal : GaloisCover Y a) :
    K.Rich ((cover Y).tensor qbar) 1 := by
  rw [← Tower.deg_unit (l := l)]
  exact (Tower.line Y).rich (line_geoConn l) gal ((cover Y).tensorChange qbar)

end OAI.NumberTheory.Transcendence.Exponential.RR.F
