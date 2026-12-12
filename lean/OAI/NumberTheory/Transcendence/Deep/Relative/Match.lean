module

public import OAI.NumberTheory.Transcendence.Deep.Relative.Scan
public import OAI.NumberTheory.Transcendence.Deep.Relative.Detect
public import OAI.NumberTheory.Transcendence.Deep.Relative.Reader
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Scalar
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPTrunc

/-!
# Matching periods

Given scans on the two sides compatible with absolute periods at
Teichmüller points, detection shows that we can match their period
matrices at Gauss, and also transport period correlations.

Furthermore we deal with the marking. We ask an additional
indication property of a left-side scan for a beacon model: on a
model cohomology class passing the reader test at a given precision,
the period value matches the étale marker to that precision.
We show that applying the period matrix to the marking series then
gives the marker.

Thus we reduce vertical matrices to scans with these properties.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.Rel
open MeasureET MumfordTate.M PX Arith.Local

/-! ### Teichmüller coordinate -/

variable {p : ℕ} [Fact p.Prime]

lemma scalar_teich {A B : Type*} [CommRing A] [CommRing B]
    [StrictBase p A] [FontaineBase p B]
    (s : RootSeq p A) (f : A →+* B) (L N : ℕ∞) :
    (s.map f).teich L N = PD.scalar p L N f (s.z 0) := by
  have e : Ainf.teich s.tilt = Ainf.scalar p (.id A) (s.z 0) :=
    StrictBase.theta_bij.injective (by rw [s.θ_tilt, Ainf.θ_scalar];rfl)
  rw [RootSeq.teich, ← RootSeq.map_tilt, ← Ainf.map_teich, e, Ainf.map_scalar]
  rw [RingHom.comp_id, PD.scalar_eq]

abbrev W (p : ℕ) [Fact p.Prime] := (integers (unram p) : Type)

omit [Fact p.Prime] in
lemma UnramRoot.inv {F : Type*} [Field F] {x : F} (h : UnramRoot p x) :
    UnramRoot p x⁻¹ :=
  let ⟨n, a, b, e⟩ := h
  ⟨n, a, b, by rw [inv_pow, e, inv_one]⟩

lemma UnramRoot.mem {x : Qpbar p} (h : UnramRoot p x) : x ∈ unram p :=
  let ⟨_, _, b, e⟩ := h
  root_mem_unram ((Fact.out : p.Prime).coprime_iff_not_dvd.mp b) e

variable {S : Stage} {I : Type} [Fintype I] [DecidableEq I]
  {K : TraceKit S.base.line S.a}
  {l m : ℕ} {d : Side}

namespace ClosedPt
variable (q : ClosedPt S p)

def z : Side → Qpbar p
  | .left => q.x
  | .right => q.x⁻¹

def zs : (d : Side) → RootsOf p (q.z d)
  | .left => q.xs
  | .right => q.xs.inv

lemma locates (d) : Locates d q.x (q.z d) := by
  cases d
  · rfl
  · exact mul_inv_cancel₀ (norm_pos_iff.mp (q.unram.norm.symm ▸ zero_lt_one))

lemma unram_z (d) (i) : UnramRoot p ((q.zs d).z i) := by
  cases d
  · exact q.teich.value i
  · exact (q.teich.value i).inv

def ws (d : Side) : RootSeq p (W p) where
  z i := ⟨⟨_, (q.unram_z d i).mem⟩, (q.unram_z d i).norm.le⟩
  compat n := Subtype.ext (Subtype.ext ((q.zs d).z_next n))

abbrev w (d) := (q.ws d).z 0

lemma w_val (d) : ((q.w d : Arith.Local.unram p) : Qpbar p) = q.z d :=
  (q.zs d).init

lemma map_ws (d) (g : K.Arrow q.pt) :
    (q.ws d).map (algebraMap _ (integers (Qpbar p))) =
      (q.planet g).zs (belt_sub d (q.mem g)) := by
  cases d <;> rfl

lemma pl_z (d) (g : K.Arrow q.pt) : (q.planet g).z d = q.z d := by cases d <;> rfl

lemma teich_zs (d) (g : K.Arrow q.pt) (L N : ℕ∞) :
    ((q.planet g).zs (belt_sub d (q.mem g))).teich L N =
      PD.scalar p L N (algebraMap _ (integers (Qpbar p))) (q.w d) := by
  rw [← q.map_ws, scalar_teich]

end ClosedPt

abbrev finish (p : ℕ) [Fact p.Prime] (L : ℕ∞) :
    BT p (integers (Qpbar p)) L →ₐ[ℚ_[p]] PP.TC p L :=
  BT.map p L (algebraMap _ _)

lemma finish_inc {L : ℕ∞} (x : PP.PC p L) :
    finish p L (BT.inc x) = PP.inc p L x :=
  BT.map_inc ..

lemma finish_injective (p : ℕ) [Fact p.Prime] (l : ℕ) :
    Function.Injective (finish p l) := by
  let e := FontaineBase.root p (integers (Qpbar p))
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := BPos.proj_surj l x
  rw [finish, BPos.map_proj, BPos.proj_zero, BPos.mem_fil_t (e.map (algebraMap _ _)),
    ← BPos.map_t, ← map_pow] at hx
  rw [BPos.proj_zero, BPos.mem_fil_t e]
  obtain ⟨y, hy⟩ := hx
  obtain ⟨b, rfl⟩ := (PA.qbar_bij p).2 y
  exact ⟨b, (PA.qbar_bij p).1 (by rwa [map_mul])⟩

variable {T : BaseTransport S I K}

namespace Aura

variable (q : ClosedPt S p) (g : K.Arrow q.pt)

/-- Test at a Teichmüller planet, with value in TC. -/
def shine : Belt p T l →ₐ[ℚ_[p]] PP.TC p l :=
  (finish p l).comp (closed q g)

lemma shine_restrict (x : Aura T (cap d) l) :
    shine q g (restrict d x) = finish p l (ev (belt_sub d (q.mem g)) x) :=
  congrArg (finish p l) (ev_res ..)

lemma detect_shine (x y : Belt p T l)
    (h : ∀ q g, shine q g x = shine q g y)
    (g : K.Arrow (.gauss _ p)) (xs : XRoot p) :
    test g xs x = test g xs y :=
  detect x y (fun q k => finish_injective p l (h q k)) g xs

variable (T l)

lemma shine_tate (η : Cyclo p qbar) :
    shine q g (tate p T l η) = BPos.proj l (closedT η (K.inc g)) := by
  rw [shine, AlgHom.comp_apply, closed, ev_tate, closedT, BPos.proj_t]
  rw [Cyclo.integral_eq]
  exact BT.map_t ..

lemma shine_z (d) :
    shine q g (z p T l d) =
      BPos.proj l (algebraMap (Qpbar p) (BDPlus p) (q.z d)) := by
  rw [z, shine_restrict, ev_coord]
  change finish p l (BT.inc (((q.planet g).zs _).teich _ _)) = _
  have e : algebraMap (Qpbar p) (BDPlus p) (q.z d) =
      algebraMap (unram p) (BDPlus p) (q.w d) := by
    rw [IsScalarTower.algebraMap_apply (unram p) (Qpbar p) (BDPlus p), ← q.w_val];rfl
  rw [q.teich_zs, ← BT.unram_int, e, BDPlus.proj_unram, finish, BT.map_unram,
    ← IsScalarTower.algebraMap_eq]

lemma shine_scalar (hf : S.Fortified (prime p)) (a : S.R) :
    shine q g (ordinaryEval T l hf a) =
      BPos.proj l (algebraMap (Qpbar p) (BDPlus p) (S.ev q.x q.hx a)) := by
  refine DFunLike.congr_fun (ord_ext (i := (shine q g).toRingHom.comp _)
    (j := (BPos.proj l).toRingHom.comp ((algebraMap _ _).comp _)) ?_) a
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ordinaryEval_t,
    shine_z, Stage.ev_t]; rfl

end Aura

/-! ### Matching -/

attribute [local instance] SchemeU.action

namespace Scan

variable {D : ChartModel S p (chart S d)}
variable (r : Scan T l D m) (pp : PP)

/-- Matching on model classes, at all Teichmüller points. -/
def Clean : Prop :=
  ∀ (q : ClosedPt S p) (g : K.Arrow q.pt) (y : D.H m) (i : I),
    finish p l (Aura.ev (belt_sub d (q.mem g)) (r.eval y i)) =
      ((T.basis (y := q.pt) p g).baseChange _).repr
        (pp.trunc l (S.fiberD q.x q.hx (D.report r.bound y))) i

variable {pp} [pp.Scalar]

omit [pp.Scalar] in
lemma match_report (h : r.Clean pp) (q : ClosedPt S p) (g : K.Arrow q.pt)
    (y : D.H m) (i : I) :
    Aura.shine q g (r.total (D.report r.bound y) i) =
      BPos.proj l (((T.basis (y := q.pt) p g).baseChange _).repr
        (pp p _ _ (S.fiberD q.x q.hx (D.report r.bound y))) i) := by
  rw [total_report, Aura.shine_restrict, h q g y, PP.trunc, repr_tensorCoeff]

lemma match_total (h : r.Clean pp) (q : ClosedPt S p) (g : K.Arrow q.pt)
    (x : S.Total) (i : I) :
    Aura.shine q g (r.total x i) =
      BPos.proj l (((T.basis (y := q.pt) p g).baseChange _).repr
        (pp p _ _ (S.fiberD q.x q.hx x)) i) := by
  induction x using r.bc.induction with
  | add _ _ hx hy => simp [PP.add, hx, hy]
  | smul a y =>
    rw [LinearMap.map_smulₛₗ, Pi.smul_apply, smul_eq_mul, map_mul, match_report r h,
      LinearMap.map_smulₛₗ, pp.smul, ← IsScalarTower.algebraMap_smul (BDPlus p), map_smul,
      Finsupp.smul_apply, smul_eq_mul, map_mul, scalar, Aura.shine_scalar]

variable (e : S.C.AffBasis S.r I)

lemma match_mat (h : r.Clean pp) (q : ClosedPt S p) (g : K.Arrow q.pt) :
    (r.mat e).map (Aura.shine q g) =
      (closedMatrix pp T e q.x q.hx g).map (BPos.proj l) := by
  ext i j
  rw [Matrix.map_apply, mat, Matrix.of_apply, r.match_total h,
    S.fiberD_rat S.first q.hx (S.at_aff q.x)]
  rfl

/-- Two matching scans on arbitrary chart models have equal period matrices. -/
lemma period_eq {d' : Side} {D' : ChartModel S p (chart S d')} {m' : ℕ}
    (h : r.Clean pp) {s : Scan T l D' m'} (hs : s.Clean pp) :
    r.period e = s.period e := by
  funext g xs
  ext i j
  exact Aura.detect_shine (r.mat e i j) (s.mat e i j)
    (fun q g => congrArg (· i j)
      ((r.match_mat e h q g).trans (s.match_mat e hs q g).symm)) g xs

open Matrix

section
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

omit [DecidableEq I] in
private lemma dual_map (d : I → ℚ) (u : I → ℤ)
    {F : Type*} [FunLike F A B] [RingHomClass F A B] (f : F) (P : Matrix I I A) :
    f ((algebraMap ℤ _ ∘ u) ⬝ᵥ (P *ᵥ (algebraMap ℚ _ ∘ d))) =
      (algebraMap ℤ _ ∘ u) ⬝ᵥ ((P.map f) *ᵥ (algebraMap ℚ _ ∘ d)) := by
  have he (a) : f (algebraMap ℚ A a) = algebraMap ℚ B a :=
    DFunLike.congr_fun (Subsingleton.elim ((f : A →+* B).comp _) _) a
  simp [dotProduct, mulVec, he]
end

lemma period_detect (h : r.Clean pp)
    (v : I → ℚ) (u : I → ℤ) (η : Cyclo p qbar) (n : ℕ) (c : ℚ_[p])
    (hw : ∀ (x : Qpbar p), UnramRoot p x → ∀ (hx : S.On x) (g : K.Arrow (closedPt x hx)),
      (algebraMap ℤ _ ∘ u) ⬝ᵥ (closedMatrix pp T e x hx g *ᵥ (algebraMap ℚ _ ∘ v)) =
        algebraMap ℚ_[p] _ c * (closedT η (K.inc g)) ^ n)
    (g : K.Arrow (.gauss _ p)) (xs : XRoot p) :
    (algebraMap ℤ _ ∘ u) ⬝ᵥ (r.period e g xs *ᵥ (algebraMap ℚ _ ∘ v)) =
      algebraMap ℚ_[p] _ c * (η.map (K.inc g)).t (integers (PX.C p)) l ^ n := by
  let y : Belt p T l := algebraMap ℚ_[p] _ c * Aura.tate p T l η ^ n
  rw [period, ← dual_map]
  refine (Aura.detect_shine _ y ?_ g xs).trans ?_
  · intro q k
    rw [dual_map, r.match_mat e h, ← dual_map, hw _ q.unram, map_mul, AlgHom.commutes, map_pow]
    unfold y
    rw [map_mul, AlgHom.commutes, map_pow, Aura.shine_tate]
  · unfold y
    rw [map_mul, AlgHom.commutes, map_pow, Aura.test_tate]

end Scan

/-! ### Marking and conclusion -/

open Matrix Filter Topology

variable {M : Beacon.Model S.beacon (prime p)}

/-- Scan for the left chart of a beacon model. -/
abbrev LeftScan (T : BaseTransport S I K) (l : ℕ)
    (M : Beacon.Model S.beacon (prime p)) (m : ℕ) :=
  Scan T l (d := .left) (ofBeacon S p M) m

namespace Scan

variable (r : LeftScan T l M m)

/-- Approximate prediction of the marker when a model class passes the reader test. -/
def Indicates : Prop :=
  ∀ (g : K.Arrow (.gauss _ p)) (xs : XRoot p) (n : ℕ)
    (x : (ofBeacon S p M).H m), Reads S p M m n x → ∀ i,
      ‖r.evalGauss g xs x i - algebraMap ℤ_[p] _
        (T.coord (y := .gauss _ p) p g (S.gaussET (p := prime p) M) i)‖ ≤
          ‖(p : ℚ_[p])‖ ^ n

variable [Reader] [NeZero l] [NeZero m]
    (e : S.C.AffBasis S.r I)

theorem period_reader (h : r.Indicates) (g : K.Arrow (.gauss _ p)) (xs : XRoot p) :
    r.period e g xs *ᵥ (fun i => xs.eval l (PX.eval p (S.series e i))) =
      algebraMap ℤ_[p] _ ∘ T.coord (y := .gauss _ p) p g (S.gaussET (p := prime p) M) := by
  obtain ⟨x, hx, ht⟩ := Reader.approx S p M e m r.bound r.hf
  funext i
  apply tendsto_nhds_unique (f := fun n => r.evalGauss g xs (x n) i) (l := atTop)
  · let u n := (ofBeacon S p M).toBundle r.bound (x n)
    let z j n := Polynomial.aeval (Xk p) (e.repr (u n) j)
    have he n : r.evalGauss g xs (x n) i =
        (r.period e g xs *ᵥ (fun j => xs.eval l (z j n))) i := by
      rw [← r.totalGauss_report]
      exact r.test_total e g xs (u n) i
    simp_rw [he]
    apply tendsto_finsetSum
    exact fun j _ => tendsto_const_nhds.mul (((xs.continuous_eval l).tendsto _).comp (ht j))
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => h g xs n _ (hx n) i)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (norm_p_lt_one ..))

theorem vGood {pp : PP} [pp.Scalar]
    (a : r.Pre) (b : r.Clean pp) (h : r.Indicates)
    {D : ChartModel S p (chart S .right)} {m' : ℕ} (s : Scan T l D m') (hs : s.Clean pp) :
    VGood pp T e M (r.period e) where
  pre g k xs := r.period_pre e g xs a k
  bound := r.period_bound e
  lip := r.period_lip e
  gal := r.period_gal e
  pole := pole e r s (r.period_eq e b hs)
  reader := r.period_reader e h
  detect := r.period_detect e b

end Scan

/-! ## Integral period tensors

Here we work with integral period tensors, and deduce the conclusions
if we are given an appropriate evaluation into them at model level.
-/

open scoped TensorProduct

section coord

variable {P : Planet S K p}
variable (T)

/-- Integral period tensors at a planet. -/
abbrev Tokens (P : Planet S K p) (L : ℕ∞) :=
  PD p P.V L ⊤ ⊗[ℤ_[p]] (S.atPt P.x).ETZ p S.r

def coord (P : Planet S K p) {L : ℕ∞} (i : I) :
    Tokens P L →ₗ[PD p P.V L ⊤] PD p P.V L ⊤ :=
  ((Algebra.linearMap ℤ_[p] _).comp
    ((LinearMap.proj i).comp (T.coord p P.g))).liftBaseChange _

lemma coord_tmul (i : I) {L : ℕ∞} (a : PD p P.V L ⊤) (β : (S.atPt P.x).ETZ p S.r) :
    coord T P i (a ⊗ₜ[ℤ_[p]] β) = a * algebraMap ℤ_[p] _ (T.coord p P.g β i) := by
  rw [coord, LinearMap.liftBaseChange_tmul];rfl

lemma coord_closed (q : ClosedPt S p) (g : K.Arrow q.pt)
    (i : I) {L : ℕ∞} (z : Tokens (q.planet g) L) :
    PP.inc p L (coord T (q.planet g) i z) =
      ((T.basis (y := q.pt) p g).baseChange _).repr
        (PP.pay (X := S.atPt q.x) (i := S.r) L z) i := by
  induction z using TensorProduct.inductionOn with
  | add _ _ hx hy => simp [hx, hy]
  | tmul a β =>
    rw [coord_tmul, map_mul, AlgHom.commutes, PP.pay_tmul, Module.Basis.baseChange_repr_tmul]
    have e : (T.basis (y := q.pt) p g).repr (1 ⊗ₜ[ℤ_[p]] β) i =
        algebraMap ℤ_[p] ℚ_[p] (T.coord (y := q.pt) p g β i) :=
      congrFun (T.equivFun_toRat (y := q.pt) p g β) i
    rw [e, Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_comm]

lemma coord_pre (g : K.Arrow (.gauss _ p)) (xs : XRoot p)
    (k : K.Γ) {L : ℕ∞} (z : Tokens (gauss (S := S) g xs) L)
    (c : PD p (integers (PX.C p)) L ⊤ →ₐ[ℤ_[p]] BTGauss p l) :
    (fun i => c (coord T (gauss g xs) i z)) = Scan.preMat T p l k *ᵥ
      (fun i => c (coord T (gauss (K.pre g k) xs) i z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    funext i
    rw [map_add, map_add, congrFun hx, congrFun hy, ← Pi.add_apply, ← Matrix.mulVec_add]
    congr 2
    funext j
    rw [map_add, map_add, Pi.add_apply]
  | tmul a β =>
    have e (h : K.Arrow (.gauss _ p)) :
        (fun i => c (coord T (gauss h xs) i (a ⊗ₜ[ℤ_[p]] β))) =
          c a • (algebraMap ℤ_[p] (BTGauss p l) ∘ T.coord (y := .gauss _ p) p h β) := by
      funext i
      rw [coord_tmul, map_mul, AlgHom.commutes];rfl
    rw [e, e, T.coord_pre (y := .gauss _ p) p g k β, mulVec_smul]
    refine congrArg (c a • ·) (funext fun i => ?_)
    rw [Function.comp_apply, RingHom.map_mulVec]; rfl

end coord

lemma Luminous.lower {Z : Set (Planet S K p)} {s : Integ Z m} (h : Luminous T s)
    (hl : (l : ℕ∞) ≤ m) :
    Luminous T (fun P : Z => PD.lower hl le_rfl (s P)) := by
  intro P hp H n
  obtain ⟨U, e, a, ha⟩ := h hp H n
  refine ⟨U, e, PD.lower hl le_rfl a, fun Q hQ r => ?_⟩
  rw [← PD.lower_map, ha hQ, PD.proj, PD.proj, PD.lower_lower, PD.lower_lower]

open Polynomial

def liftParam {R : Type*} [CommRing R] [FontaineBase p R]
    (s : RootSeq p R) (L N : ℕ∞) : ℤ[X] →+* PD p R L N :=
  (aeval (p*s.teich L N)).toRingHom

lemma liftParam_X {R : Type*} [CommRing R] [FontaineBase p R]
    (s : RootSeq p R) (L N : ℕ∞) :
    liftParam s L N X = p*s.teich L N :=
  aeval_X _

variable {D : ChartModel S p (chart S d)}

def Pool (K : TraceKit S.base.line S.a) (D : ChartModel S p (chart S d)) (m : ℕ) :=
  ∀ (P : Planet S K p) (h : P ∈ cap d),
    D.H m →ₛₗ[liftParam (P.zs h) m ⊤] Tokens P m

namespace Pool
variable (u : Pool K D m)

variable (T) in
def Bright : Prop :=
  ∀ (y : D.H m) (i : I), Luminous T
    (fun P : cap d => coord T P.val i (u P.val P.property y))

abbrev atGauss (g : K.Arrow (.gauss _ p)) (xs : XRoot p) :=
  u _ (belt_sub d (gauss_belt g xs))

def Stable : Prop :=
  ∀ (g g' : K.Arrow (.gauss _ p)) (xs : XRoot p) (y : D.H m),
    u.atGauss g xs y = u.atGauss g' xs y

def Reflects (pp : PP) (b : Bound S (chart S d) m) : Prop :=
  ∀ (q : ClosedPt S p) (g : K.Arrow q.pt) (y : D.H m),
    PP.pay (X := S.atPt q.x) (i := S.r) m (u _ (belt_sub d (q.mem g)) y) =
      pp.trunc m (S.fiberD q.x q.hx (D.report b y))

/-- Agreement of evaluation and marker modulo p^n. -/
def Notes (u : Pool K (d := .left) (ofBeacon S p M) m) : Prop :=
  ∀ (g : K.Arrow (.gauss _ p)) (xs : XRoot p) (n) (y : (ofBeacon S p M).H m),
    Reads S p M m n y →
      ∃ z : Tokens (gauss (S := S) g xs) m,
        p^n • z = u.atGauss g xs y - (1 ⊗ₜ[ℤ_[p]] S.gaussET (p := prime p) M)

variable {u} (hu : u.Bright T) (hl : (l : ℕ∞) ≤ m)

abbrev low {R : Type*} [CommRing R] [FontaineBase p R]
    (hl : (l : ℕ∞) ≤ m) : PD p R m ⊤ →ₐ[ℤ_[p]] BT p R l :=
  BT.inc.comp (PD.lowerAlg hl le_rfl)

def column (y : D.H m) (i : I) : Aura T (cap (p := p) d) l :=
  Aura.of ⟨_, (hu y i).lower hl⟩

lemma ev_column {P : Planet S K p} (h : P ∈ cap d) (y : D.H m) (i : I) :
    Aura.ev h (column hu hl y i) = low hl (coord T P i (u P h y)) :=
  Aura.ev_of ..

lemma low_param (T : BaseTransport S I K)
    {P : Planet S K p} (h : P ∈ cap d) (a) :
    low hl (liftParam (P.zs h) m ⊤ a) = Aura.ev h (Aura.integral p T l d a) := by
  rw [liftParam, Aura.integral]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [mapEval, mapEval, map_mul, map_mul, map_natCast, map_natCast, Aura.ev_coord]
  rw [low, AlgHom.comp_apply, PD.lowerAlg_apply, RootSeq.lower_teich]; rfl

def columns : D.H m →ₛₗ[Aura.integral p T l d] (I → Aura T (cap (p := p) d) l) where
  toFun := column hu hl
  map_add' x y := funext fun i => Aura.ext fun _ h => by
    rw [Pi.add_apply, map_add, ev_column, ev_column, ev_column, map_add, map_add, map_add]
  map_smul' a y := funext fun i => Aura.ext fun _ h => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, ev_column, ev_column, LinearMap.map_smulₛₗ,
      map_smul, smul_eq_mul, map_mul, low_param hl T]

variable [SchemeU.Facts] [Tray.Poincare.{0}]
    (b : Bound S (chart S d) m) (hf : S.Fortified (prime p))

def scan : Scan T l D m where
  hf := hf
  bound := b
  bc := report_bc D b
  eval := columns hu hl

lemma ev_scan {P : Planet S K p} (h : P ∈ cap d) (y : D.H m) (i : I) :
    Aura.ev h ((scan hu hl b hf).eval y i) = low hl (coord T P i (u P h y)) :=
  ev_column hu ..

lemma pre (h : u.Stable) : (scan hu hl b hf).Pre := by
  intro g xs k y
  have e (g) : (scan hu hl b hf).evalGauss g xs y =
      fun i => low hl (coord T (gauss g xs) i (u.atGauss g xs y)) :=
    funext fun _ => ev_scan ..
  rw [e, e, h (K.pre g k) g]
  exact coord_pre ..

lemma clean {pp : PP} (h : u.Reflects pp b) : (scan hu hl b hf).Clean pp := by
  intro q g y i
  rw [ev_scan, low, AlgHom.comp_apply, finish_inc, PP.inc_lower,
    coord_closed, h q g y, ← repr_tensorCoeff, pp.trunc_lower]

lemma indicates {v : Pool K (d := .left) (ofBeacon S p M) m}
    (hv : v.Bright T) (b : Bound S (chart S .left) m) (h : v.Notes) :
    Scan.Indicates (scan hv hl b hf) := by
  intro g xs n x hx i
  obtain ⟨z, hz⟩ := h g xs n x hx
  have e := congrArg (low hl) (congrArg (coord T (gauss g xs) i) hz)
  rw [map_nsmul, map_nsmul, map_sub, map_sub, coord_tmul, one_mul, AlgHom.commutes] at e
  have ev : (scan hv hl b hf).evalGauss g xs x i =
      low hl (coord T (gauss g xs) i (v.atGauss g xs x)) := ev_scan ..
  rw [ev]
  change ‖low hl (coord T (gauss g xs) i (v.atGauss g xs x)) - _‖ ≤ _
  rw [← e, low, AlgHom.comp_apply, ← map_nsmul, BT.norm_dvd, nsmul_eq_mul, Nat.cast_pow]
  exact dvd_mul_right ..

end Pool

variable [SchemeU.Facts] [Tray.Poincare.{0}] [NcfFacts] [Reader]

/-- Sufficient conditions on integral period evaluation. -/
theorem vertical (pp : PP) [pp.Scalar] (T : BaseTransport S I K)
    (e : S.C.AffBasis S.r I)
    (M : Beacon.Model S.beacon (prime p)) (hf : S.Fortified (prime p))
    (l : ℕ) [NeZero l]
    (u : ∀ (d : Side) (D : ChartModel S p (chart S d)) (m : ℕ) [NeZero m], Pool K D m)
    (bright : ∀ d D m [NeZero m], (u d D m).Bright T)
    (stable : ∀ d D m [NeZero m], (u d D m).Stable)
    (reflects : ∀ d D m [NeZero m] b, (u d D m).Reflects pp b)
    (notes : ∀ m [NeZero m], (u .left (ofBeacon S p M) m).Notes) :
    ∃ P, VGood (l := l) pp T e M P := by
  obtain ⟨R⟩ := exists_chartModel S p (chart S .right)
  let L : ChartModel S p (chart S .left) := ofBeacon S p M
  obtain ⟨m, a, b, hm⟩ := ((eventually_bound S (chart S .left)).and
    ((eventually_bound S (chart S .right)).and (eventually_ge_atTop l))).exists
  have : NeZero m := ⟨(lt_of_lt_of_le (NeZero.pos _) hm).ne'⟩
  have hl : (l : ℕ∞) ≤ m := by exact_mod_cast hm
  refine ⟨_, Scan.vGood
    (Pool.scan (bright _ L m) hl a hf) e ?_ ?_ ?_ (Pool.scan (bright _ R m) hl b hf) ?_⟩
  · apply Pool.pre; apply stable
  · apply Pool.clean; apply reflects
  · apply Pool.indicates; apply notes
  · apply Pool.clean; apply reflects

end OAI.NumberTheory.Transcendence.Deep.Rel
