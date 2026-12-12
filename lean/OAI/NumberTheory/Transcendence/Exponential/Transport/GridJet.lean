module

public import Mathlib.Analysis.Normed.Field.Instances
public import OAI.NumberTheory.Transcendence.Exponential.Transport.JetBounds
public import OAI.NumberTheory.Transcendence.Exponential.Transport.JetHeight
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-!
# Grid jets and embeddings

Equivariance of chart coordinates on the geometric fiber after enlarging
a field of definition. We prove on a cover by principal opens in pulled-back
charts, fixing the finitely many polynomial coefficients involved.

The jets on grid labels, masked for chart membership, are thus equivariant
over a fixed number field when transforming the approximant accordingly.

Then an interface removing the geometry. For each small polynomial matrix
ticket, supply grid blocks, with height budgets separately per label.
At the reference place the blocks approximate a single wave times ticket
evaluation at dressed frequency. At p the blocks transfer to a second
block family, up to conjugation by the gauge (and a label permutation).
Viewed in turn in terminal complex embeddings, these approximate a sum
of frequencies with bandwidth control. All approximations allow a small
exceptional fraction.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive

open Adapter Jet Filter Topology AlgebraicGeometry Matrix MvPolynomial

variable {K : IntermediateField ℚ ℂ}

public abbrev barMap (σ : GK K) : qbar →+* qbar :=
  (σ : GQ).toAlgHom.toRingHom

private lemma fixed_poly {J : Type} (f : MvPolynomial J qbar) :
    ∀ᶠ σ : GK K in 𝓝 1, f.map (barMap σ) = f := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    simp only [map_C]
    have h : IsAlgebraic ℚ c := Algebra.IsAlgebraic.isAlgebraic _
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (eventually_krull_apply_eq h (1 : GQ))] with σ e
    exact congrArg C e
  | add a b ha hb =>
    filter_upwards [ha,hb] with σ h₁ h₂
    rw [map_add,h₁,h₂]
  | mul_X f i hf =>
    filter_upwards [hf] with σ h
    rw [map_mul,h,map_X]

variable [NumberField K] {ι : Type} (P : Peak K ι)

private def Rel (σ : GK K) (x y : P.geom.ratPt) : Prop :=
  P.geomPt y = P.G.galPt σ (P.geomPt x)

private def Holds (U : Chart P) (σ : GK K) (x y : P.geom.ratPt) : Prop :=
  y.val.support ∈ U.U ∧ barMap σ ∘ U.ev x.val = U.ev y.val

private def Stable (U : Chart P) : Prop :=
  ∀ᶠ σ in 𝓝 1, ∀ x y, Rel P σ x y → x.val.support ∈ U.U → Holds P U σ x y

private lemma eval_cov (U : Chart P) (σ : GK K) (x y : P.geom.ratPt)
    (h : Holds P U σ x y) (f : MvPolynomial U.I qbar) (hf : f.map (barMap σ) = f) :
    barMap σ (x.val.eval (U.eval f)) = y.val.eval (U.eval f) := by
  simp only [U.eval_ev, AGp.pt.property, Sp.toRingHom_pt]
  change barMap σ (eval _ _) = eval _ _
  rw [map_eval,h.2,hf]

private lemma mem_unit (U : Chart P) (f : MvPolynomial U.I qbar) (x : P.geom.ratPt)
    (hx : x.val.support ∈ U.U) :
    x.val.support ∈ P.geom.alg.X.unitOpen (U.eval f) ↔ IsUnit (x.val.eval (U.eval f)) := by
  rw [(U.reg_eval f _ hx).mem_unitOpen,Scheme.pt.eval_def,isUnit_map_iff]

private lemma stable_principal (U : Chart P) (h : Stable P U) (f) :
    Stable P (U.principal _ (U.reg_eval f)) := by
  filter_upwards [h,fixed_poly f] with σ he hf
  rintro x y hr ⟨hx,hf'⟩
  have t := he x y hr hx
  have eq := eval_cov P U σ x y t f hf
  refine ⟨⟨t.1,(mem_unit P U f y t.1).mpr (eq ▸ ((mem_unit P U f x hx).mp hf').map _)⟩, ?_⟩
  funext i
  cases i with
  | some i => exact congrFun t.2 i
  | none =>
    change barMap σ (x.val.eval (P.geom.alg.X.rinv (U.eval f))) =
      y.val.eval (P.geom.alg.X.rinv (U.eval f))
    rw [Scheme.pt.eval_rinv, Scheme.pt.eval_rinv,map_inv₀,eq]

private lemma stable_pullback (c : AChart P.G.alg.π) :
    Stable P (c.pullback P.geomCart.alg.pb) := by
  refine Eventually.of_forall fun σ x y hr hx => ?_
  have e : P.geomCart.alg.hom.pt y.val =
      (P.geomCart.alg.hom.pt x.val).map (barMap σ) :=
    congrArg AGp.pt.val hr
  constructor
  · change P.geomCart.alg.hom y.val.support ∈ c.U
    rw [← Scheme.pt.support_pt,e,Scheme.pt.support_map,Scheme.pt.support_pt]
    exact hx
  · rw [c.pullback_ev,c.pullback_ev,e]
    exact funext fun i => (c.ev_map ..).symm

private lemma stable_sub (U V : Chart P) (hV : Stable P V) (h : V.U ≤ U.U) :
    ∀ᶠ σ in 𝓝 1, ∀ x y, Rel P σ x y → x.val.support ∈ V.U → Holds P U σ x y := by
  choose f hf using fun i => V.exists_eval _ (fun z hz => U.reg i _ (h hz))
  filter_upwards [hV, eventually_all.mpr fun i => fixed_poly (f i)] with σ hσ hm
  intro x y hr hx
  have hy := hσ x y hr hx
  refine ⟨h hy.1, ?_⟩
  funext i
  simp only [Function.comp_apply,AChart.ev, Scheme.pt.eval_def,
    ← hf i _ hx, ← hf i _ hy.1]
  exact eval_cov P V σ x y hy _ (hm i)

private lemma stable (U : Chart P) : Stable P U := by
  refine U.aff.isCompact.induction_on
    (p := fun s => ∀ᶠ σ in 𝓝 1, ∀ x y, Rel P σ x y → x.val.support ∈ s → Holds P U σ x y)
    (Eventually.of_forall fun _ _ _ _ h => h.elim)
    (fun _ _ h he => he.mono fun σ he x y hr hx => he x y hr (h hx))
    (fun _ _ h h' => h.mp (h'.mono fun _ t s x y hr hx => Or.elim hx (s x y hr) (t x y hr))) ?_
  intro x hx
  obtain ⟨W,ha,hW,-⟩ := exists_isAffineOpen_mem_and_subset
    (show P.geomCart.alg.hom x ∈ (⊤ : P.G.alg.X.Opens) from trivial)
  obtain ⟨c,rfl⟩ := AChart.exists_chart P.G.alg.π ha
  let V := c.pullback P.geomCart.alg.pb
  obtain ⟨f,hf,h⟩ := V.exists_eval_unitOpen (x := x) hW U.U hx
  exact ⟨_, nhdsWithin_le_nhds ((V.principal _ (V.reg_eval f)).U.isOpen.mem_nhds ⟨hW,hf⟩),
    stable_sub P U _ (stable_principal P V (stable_pullback P c) f) h⟩

variable [DecidableEq ι] [Fintype ι] (U : Chart P)
  {V : Drive.Vertex K ι} {n : ℕ}

/-- Chart transformations and table coefficients stable on dividing
grids of every level. Here V is on Λ itself (the vertex will be
its dual with Tate twist). -/
public structure GoodEmbedding (V : Drive.Vertex K ι) (σ : GK K) : Prop where
  here {n : ℕ} [NeZero n] (x : ι → ZMod n) :
    Here P U ((V.galMod n σ).val *ᵥ x) ↔ Here P U x
  coords {n : ℕ} [NeZero n] (x : ι → ZMod n) (hx : Here P U x) :
    barMap σ ∘ Adapter.coords P U x = Adapter.coords P U ((V.galMod n σ).val *ᵥ x)
  table :
    mapTable (barMap σ) (PeakDrive.table P U) = PeakDrive.table P U

public lemma eventual_goodEmbedding [PeakGeometry] (h : P.IsLambda V) :
    ∀ᶠ σ in 𝓝 1, GoodEmbedding P U V σ := by
  have inv : Tendsto (fun σ : GK K => σ⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using continuous_inv.tendsto (1 : GK K)
  have rel {n : ℕ} [NeZero n] σ x :
      Rel P σ (P.gridGeom x) (P.gridGeom ((V.galMod n σ).val *ᵥ x)) := by
    rw [Rel,Peak.geomPt_gridGeom,Peak.geomPt_gridGeom,h.grid]
  filter_upwards [stable P U, inv.eventually (stable P U),
    eventually_all.mpr fun i => eventually_all.mpr fun j => fixed_poly (table P U i j)]
    with σ hs ht hb
  refine ⟨?_, fun x hx => (hs _ _ (rel _ x) hx).2, funext fun i => funext (hb i)⟩
  intro n _ x
  refine ⟨fun hx => ?_, fun hx => (hs _ _ (rel _ x) hx).1⟩
  have hm := (ht _ _ (rel _ _) hx).1
  rwa [mulVec_mulVec,map_inv,Units.inv_mul,one_mulVec] at hm

/-! ### Arithmetic matrix strokes -/

@[expose] public section

open MatrixApprox Arith GridApprox

variable {J : Type} {d : ℕ} {p : ℕ} [Fact p.Prime] (ρ : qbar →+* ℂ_[p])

/-- Request: polynomial matrix, with small integral rational coefficients. -/
structure Ticket (ι J : Type) (d : ℕ) where
  r : Matrix J J (MvPolynomial ι qbar)
  degree (i j) : (r i j).totalDegree ≤ d
  small (i j) : SmallPoly ((d:ℝ)^2) (r i j)
  fixed (σ : qbar →+* qbar) (i j) : (r i j).map σ = r i j

namespace Ticket

variable (t : Ticket ι J d)

/-- Requested Fourier multiplier at a frequency. -/
def multiplier (W : Drive.Vertex K ι) (q : ι → ℂ) : Matrix J J ℂ :=
  t.r.map (fun r => eval (W.P.val *ᵥ q) (r.map (algebraMap qbar ℂ)))

/-- Gauge intertwining property. -/
def Compatible [DecidableEq J] [Fintype J]
    (T : Matrix ι ι ℂ_[p]) (B : GL J ℂ_[p]) : Prop :=
  B.val.map C * t.r.map (map ρ) =
    t.r.map (fun r => turn T (r.map ρ)) * B.val.map C

end Ticket

variable (t : Ticket ι J d)

open Classical in
/-- Arithmetic matrix at one grid label. -/
def stroke (f : MvPolynomial U.I qbar) (y : ι → ZMod n) : Matrix J J qbar :=
  if Here P U y then
    t.r.map fun r => jet (table P U) (coords P U y) d r f
  else 0

omit [DecidableEq ι] in
lemma map_stroke {L : Type} [Field L] (σ : qbar →+* L)
    (f) (y : ι → ZMod n) (hy : Here P U y) (i j) :
    σ (stroke P U t f y i j) =
      jet (mapTable σ (table P U)) (σ ∘ coords P U y) d ((t.r i j).map σ) (f.map σ) := by
  rw [stroke,ite_eq_left hy,map_apply,map_jet]

lemma gal_stroke [NeZero n] (σ : GK K) (h : GoodEmbedding P U V σ)
    (f) (y : ι → ZMod n) :
    (stroke P U t f y).map (barMap σ) =
      stroke P U t (f.map (barMap σ)) ((V.galMod n σ).val *ᵥ y) := by
  ext i j
  rw [map_apply]
  by_cases hy : Here P U y
  · rw [map_stroke _ _ _ _ _ _ hy,h.table,h.coords _ hy,t.fixed,
      stroke,ite_eq_left ((h.here _).mpr hy),map_apply]
  · rw [stroke,ite_eq_right hy,stroke,ite_eq_right (hy ∘ (h.here _).mp),Matrix.zero_apply,map_zero]

lemma stroke_arch [PeakGeometry] [NeZero n] [AGp.ExpTheory]
    {W : Drive.Vertex K ι} (hw : P.IsLetter W) (ha : P.Adapted)
    {δ : ℝ} (hd : ArchStage P δ d)
    (f : MvPolynomial U.I qbar) (y : ι → ZMod n)
    {A : Type} (s : Finset A) (q : A → ι → ℂ) (c : A → ℂ) (e : ℝ)
    (he : ∀ z ∈ Metric.ball (point y) δ, z ∈ domain P U ∧
      ‖eval (coord P U z) (f.map (algebraMap qbar ℂ)) -
        ∑ i ∈ s, c i * wave (q i) z‖ ≤ Real.exp e) :
    MatSmall (e + 5*d^2) ((stroke P U t f y).map (algebraMap qbar ℂ) -
      ∑ i ∈ s, (c i * wave (q i) (point y)) • t.multiplier W (q i)) := by
  intro i j
  have hδ := lt_of_lt_of_le (by positivity) hd.radius
  have hy := (point_mem P U ha y).mp (he _ (Metric.mem_ball_self hδ)).1
  rw [Matrix.sub_apply,map_apply,map_stroke _ _ _ _ _ _ hy,← coord_point P U ha, Matrix.sum_apply]
  exact near_packet P U hw s q hd _ _ _ he
    ((SmallPoly.totalDegree_map_le ..).trans (t.degree i j))
    (fun m => by erw [coeff_map_apply]; exact (t.small i j).house _ _)

omit [DecidableEq ι] in
lemma eventual_stroke_height :
    ∀ᶠ d : ℕ in atTop,
      ∀ M : ℝ, (d:ℝ)^2 ≤ M → 2*M + 1 ≤ Real.exp d →
      ∀ (J : Type) (t : Ticket ι J d) (f), SmallPoly M f →
        ∀ (n : ℕ) (y : ι → ZMod n) (B : ℝ), 0 ≤ B →
          (Here P U y → affineHeight (coords P U y) ≤ B) →
          affineHeight (Function.uncurry (stroke P U t f y)) ≤ 9*M + 2*M*B := by
  filter_upwards [eventual_height (table P U)] with d hd
  intro M hm he J t f hf n y B hb h
  have hm0 := (sq_nonneg _).trans hm
  rw [stroke]
  split
  · rename_i hy
    refine (hd M hm he (coords P U y) (J × J) (Function.uncurry t.r) (fun _ => f)
      (fun _ => t.degree ..) (fun _ => (t.small ..).mono hm) (fun _ => hf)).trans ?_
    gcongr
    exact h hy
  · change affineHeight (0 : J × J → qbar) ≤ _
    rw [affineHeight_zero]
    positivity

lemma map_coefficient_le_one {Z : Type} {M} {f : MvPolynomial Z qbar} (h : SmallPoly M f) (m) :
    ‖coeff m (f.map ρ)‖ ≤ 1 := by
  rw [coeff_map_apply]
  refine abv_le_one_of_isIntegral
    (w := (NormedField.toAbsoluteValue ℂ_[p]).comp ρ.injective) ?_ (h.integral m)
  intro a b
  change ‖ρ _‖ ≤ _
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max ..

omit [DecidableEq ι] in
lemma Ticket.compat_linear [DecidableEq J] [Fintype J]
    {T} {B} (h : t.Compatible ρ T B)
    (L : MvPolynomial ι ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p]) :
    B.val * t.r.map (fun r => L (r.map ρ)) * (B⁻¹).val =
      t.r.map (fun r => L (turn T (r.map ρ))) := by
  suffices hh : B.val * t.r.map (fun r => L (r.map ρ)) =
      t.r.map (fun r => L (turn T (r.map ρ))) * B.val by
    rw [hh, Matrix.mul_assoc,Units.mul_inv,Matrix.mul_one]
  ext i j
  have q := congrArg L (congrArg (fun M => M i j) h)
  simp only [Matrix.mul_apply,map_apply] at q ⊢
  rw [map_sum,map_sum] at q
  simp only [mul_comm _ (C _),C_mul',map_smul,smul_eq_mul] at q
  exact q.trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)

omit [DecidableEq ι] in
lemma stroke_transfer [DecidableEq J] [Fintype J]
    (Q : Peak K ι) (V : Chart Q)
    (hd : PadicStage ρ Q.dGeom V d)
    {T B} (hb : t.Compatible ρ T B)
    (f) (g) (x y : ι → ZMod n)
    (hx : Here P U x) (hy : Here Q V y)
    (hh : ∀ i, ‖ρ (coords Q V y i)‖ ≤ 1)
    (a : ℝ)
    (he : Approx ρ U V P.dGeom Q.dGeom T (P.gridGeom x) (Q.gridGeom y)
      (map ρ f) (map ρ g) (Real.exp a)) :
    MatSmall (a + 2*d^2)
      (B.val * (stroke P U t f x).map ρ * (B⁻¹).val - (stroke Q V t g y).map ρ) := by
  let L := (jet (mapTable ρ (table P U)) (ρ ∘ coords P U x) d).flip (map ρ f)
  have eq : (stroke P U t f x).map ρ = t.r.map (fun r => L (r.map ρ)) :=
    Matrix.ext fun i j => map_stroke P U t ρ _ _ hx _ _
  rw [eq,t.compat_linear ρ hb]
  intro i j
  rw [Matrix.sub_apply,map_apply,map_apply,map_stroke _ _ _ _ _ _ hy]
  exact near_jet ρ _ _ _ _ _ _ _ hd hx hy he hh
    ((SmallPoly.totalDegree_map_le ..).trans (t.degree i j))
    (map_coefficient_le_one ρ (t.small i j))

/-! ### Removing the geometry -/

/-- Numerical settings for grid dyads: level, degree, three precision
targets (also left frequency allowance), two height budgets, one bandwidth. -/
structure Setting where
  m : ℕ
  d : ℕ
  ref : ℝ
  padic : ℕ
  terminal : ℝ
  height : ℝ
  height' : ℝ
  width : ℝ

variable (s : Setting)

/-- Eventual scalar budget conditions, with C an arbitrary constant ≥1. -/
structure Slack (C : ℝ) : Prop where
  ref : 1 ≤ s.ref
  degree : (s.d:ℝ)^2 ≤ s.ref
  exp : 2*(C*s.padic)+1 ≤ Real.exp s.d
  padic : C*s.ref ≤ s.padic
  terminal : C*(C*s.padic) ≤ s.terminal
  height : 9*(C*s.ref) + 2*(C*s.ref)*(C*(s.m+1 : ℝ)) ≤ s.height
  height' : 9*(C*s.padic) + 2*(C*s.padic)*(C*(s.m+1 : ℝ)) ≤ s.height'
  width : C*s.terminal ≤ s.width

variable (X : Pair K p ι) (L R : Drive.Vertex K ι) (ℓ : Nat.Primes)

/-- Label type. -/
abbrev Label (ι : Type) (ℓ : Nat.Primes) (m : ℕ) :=
  ι → ZMod (ℓ.val^m)

abbrev Blocks (ι : Type) (ℓ : Nat.Primes) (m : ℕ) (J : Type) :=
  Label ι ℓ m → Matrix J J qbar

def LowBlocks {ℓ : Nat.Primes} {m} (A : Blocks ι ℓ m J) (H : ℝ) : Prop :=
  ∀ y, affineHeight (Function.uncurry (A y)) ≤ H

def tone (W : Drive.Vertex K ι) (q : ι → ℂ)
    (y : ι → ZMod n) : Matrix J J ℂ :=
  wave q (point y) • t.multiplier W q

variable (t : Ticket ι J s.d) (η : ℝ)

/-- Left archimedean approximation. -/
def RefBlocks (A : Blocks ι ℓ s.m J) (q : ι → ℂ) : Prop :=
  Most η fun y =>
    MatSmall (-s.ref + 5*s.d^2)
      ((A y).map (algebraMap qbar ℂ) - tone t X.left q y)

/-- Right-to-left label transformation at p-adic bridge. -/
def relabel (m : ℕ) (δ : GK K) : Matrix ι ι (ZMod (ℓ.val^m)) :=
  ((L.galMod _ δ)⁻¹).val * (reduced X ℓ m).valᵀ

/-- p-adic bridge, indexed on the right grid. -/
def BridgeBlocks [DecidableEq J] [Fintype J] (B : GL J ℂ_[p]) (δ : GK K)
    (A A' : Blocks ι ℓ s.m J) : Prop :=
  Most η fun y =>
    MatSmall (-(s.padic:ℝ) + 2*s.d^2)
      (B.val * (A (relabel X L ℓ s.m δ *ᵥ y)).map (ρ.comp (barMap δ)) * (B⁻¹).val -
        (A' y).map ρ)

/-- Bandlimited localization on right after a second Galois change.
Indexed on transformed labels. -/
def LocalBlocks (σ : GK K) (A' : Blocks ι ℓ s.m J) : Prop :=
  ∃ (a : Finset (ι →₀ ℕ)) (c : (ι →₀ ℕ) → ℂ),
    (∀ i ∈ a, ∀ j, (freq i j).natAbs ≤ s.width) ∧
    Most η fun y =>
      MatSmall (-s.terminal + 5*s.d^2)
        ((A' (((R.galMod _ σ)⁻¹).val *ᵥ y)).map ((algebraMap qbar ℂ).comp (barMap σ)) -
          ∑ i ∈ a, c i • tone t X.right (fun j => freq i j) y)

/-- Grid block supply interface. -/
def Service (E : Set (GK K)) : Prop :=
  ∀ {J : Type} [DecidableEq J] [Fintype J] (t : Ticket ι J s.d) (B),
    t.Compatible ρ X.tr.val B →
    ∀ q : ι → ℂ, ‖q‖ ≤ s.ref →
      ∃ A, LowBlocks A s.height ∧ RefBlocks s X ℓ t η A q ∧
        ∀ δ ∈ E, ∃ A', LowBlocks A' s.height' ∧ BridgeBlocks ρ s X L ℓ η B δ A A' ∧
          ∀ σ ∈ E, LocalBlocks s X R ℓ t η σ A'

end

open MatrixApprox Arith GridApprox

variable {p : ℕ} [Fact p.Prime] (ρ : qbar →+* ℂ_[p])
  (Q : Peak K ι)
  (X : Pair K p ι) (L R : Drive.Vertex K ι) (ℓ : Nat.Primes)
  (u : Q.L →+ P.L) (V : Chart Q)
  {η : ℝ} (hη : 0 < η)
  (ha : P.Adapted) (ha' : Q.Adapted)
  (hl : P.IsLetter X.left) (hr : Q.IsLetter X.right)

public structure Growth (S : ℕ → Setting) : Prop where
  level : Tendsto (fun k => (S k).m) atTop atTop
  degree : Tendsto (fun k => (S k).d) atTop atTop
  slack (C : ℝ) (hC : 1 ≤ C) : ∀ᶠ k in atTop, Slack (S k) C

variable (S : ℕ → Setting) (hS : Growth S)
include hS

private lemma grows :
    Tendsto (fun k => ℓ.val ^ (S k).m) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt ℓ.property.one_lt).comp hS.level

variable [AGp.ExpTheory] [PeakGeometry]
include ha hl hη in
private lemma left_service (hu : Low P U ℓ) (hne : (domain P U).Nonempty) :
    ∀ᶠ k in atTop, let s := S k
      ∀ {J : Type} (t : Ticket ι J s.d) (q), ‖q‖ ≤ s.ref →
        ∃ f, SmallPoly s.padic f ∧ LowBlocks (ℓ := ℓ) (m := s.m) (stroke P U t f) s.height ∧
          RefBlocks s X ℓ t η (stroke P U t f) q := by
  obtain ⟨b,hb⟩ := hu
  obtain ⟨c,r,hc,hr,h⟩ := left_approx P U hne hη
  let C := max b c
  have hC : 1 ≤ C := hc.trans (le_max_right ..)
  filter_upwards [(grows ℓ S hS).eventually h, hS.slack C hC,
    hS.degree.eventually (eventual_archStage P hr),
    hS.degree.eventually (eventual_stroke_height P U)] with k hk hsl harch hht
  intro s J t q hq
  obtain ⟨f,hf,g,hg,he⟩ := hk _ hsl.ref q hq
  have small : SmallPoly (C*s.ref) f :=
    hf.mono (mul_le_mul_of_nonneg_right (le_max_right ..) (zero_le_one.trans hsl.ref))
  have hsq := hsl.degree.trans (le_mul_of_one_le_left (zero_le_one.trans hsl.ref) hC)
  have hcf := hsl.padic.trans (le_mul_of_one_le_left (by positivity) hC)
  refine ⟨f,small.mono hsl.padic, fun y => ?_, g,hg, fun y hy => ?_⟩
  · refine le_trans ?_ hsl.height
    refine hht _ hsq (le_trans (by gcongr) hsl.exp) _ t f small _ _ _ (by positivity) ?_
    exact fun hm => (hb _ y hm).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))
  · have hw := stroke_arch P U t hl ha harch f y ({()} : Finset Unit)
      (fun _ => q) (fun _ => 1) (-s.ref) (by simpa using he y hy)
    simpa only [Finset.sum_singleton,one_mul,tone] using hw

omit hS [AGp.ExpTheory] [PeakGeometry] in
private lemma bridge_service (s : Setting) (hs : 1 ≤ s.padic)
    (hd : PadicStage ρ Q.dGeom V s.d)
    {c : ℝ}
    (hp : Pulls ρ P Q X.tr.val (reduced X ℓ s.m).val u U V η c)
    {J : Type} [DecidableEq J] [Fintype J] (t : Ticket ι J s.d)
    (B) (hb : t.Compatible ρ X.tr.val B)
    (f) (hf : SmallPoly s.padic f)
    (δ) (he : GoodEmbedding P U L δ) :
    ∃ g : P.L → MvPolynomial V.I qbar, (∀ i, SmallPoly (c*s.padic) (g i)) ∧
      BridgeBlocks ρ s X L ℓ η B δ (stroke P U t f)
        (fun y => stroke Q V t (g (cut P Q u y)) y) := by
  obtain ⟨a,ha,hxy,h⟩ := hp
  let f' := f.map (barMap δ)
  have hf' : SmallPoly s.padic f' := hf.conjugate _
  obtain ⟨g,hg,heq⟩ := h _ hs (f'.map ρ)
    ((SmallPoly.totalDegree_map_le ..).trans (Nat.cast_le.mp hf'.degree))
    (map_coefficient_le_one ρ hf')
  refine ⟨g,hg,a,ha,fun y hy => ?_⟩
  obtain ⟨hx,hy',hb'⟩ := hxy y hy
  rw [show Matrix.map _ (ρ.comp (barMap δ)) =
    ((stroke P U t f (relabel X L ℓ s.m δ *ᵥ y)).map (barMap δ)).map ρ from rfl,
    gal_stroke _ _ _ _ he,relabel,mulVec_mulVec,← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul]
  exact stroke_transfer P U ρ t Q V hd hb _ _ _ _ hx hy' hb' _ (heq y hy)

include hη ha' hr in
private lemma right_service (hg : Q.IsLambda R)
    (hv : Low Q V ℓ) (hne : (domain Q V).Nonempty) (c : ℝ) :
    ∀ᶠ k in atTop, let s := S k
      ∀ {J : Type} (t : Ticket ι J s.d) (g : P.L → MvPolynomial V.I qbar),
        (∀ i, SmallPoly (c*s.padic) (g i)) →
        let A' : Blocks ι ℓ s.m J := fun y => stroke Q V t (g (cut P Q u y)) y
        LowBlocks A' s.height' ∧
          ∀ σ, GoodEmbedding Q V R σ → LocalBlocks s X R ℓ t η σ A' := by
  obtain ⟨b,hb⟩ := hv
  obtain ⟨d,r,hd,hradius,h⟩ := right_approx P Q V u ha' hne hη
  let C := max (max b c) (max d (Fintype.card V.I + 1 : ℝ))
  have hdC : d ≤ C := le_sup_of_le_right (le_max_left ..)
  have hC : 1 ≤ C := hd.trans hdC
  filter_upwards [(grows ℓ S hS).eventually h,hS.slack C hC,
    hS.degree.eventually (eventual_archStage Q hradius),
    hS.degree.eventually (eventual_stroke_height Q V)] with k hk hsl harch hht
  intro s J t g hgm A'
  have hcost (i) : SmallPoly (C*s.padic) (g i) :=
    (hgm i).mono (mul_le_mul_of_nonneg_right
      (le_sup_of_le_left (le_max_right ..)) (by positivity))
  have hbudget : s.ref ≤ C*s.padic :=
    ((le_mul_of_one_le_left (zero_le_one.trans hsl.ref) hC).trans hsl.padic).trans
      (le_mul_of_one_le_left (by positivity) hC)
  have hterm : C*s.padic ≤ s.terminal :=
    (le_mul_of_one_le_left (by positivity) hC).trans hsl.terminal
  have ht : 1 ≤ s.terminal := (hsl.ref.trans hbudget).trans hterm
  constructor
  · intro y
    refine le_trans ?_ hsl.height'
    exact hht _ (hsl.degree.trans hbudget) hsl.exp _ t _ (hcost _) _ y _ (by positivity)
      (fun hm => (hb _ y hm).trans (mul_le_mul_of_nonneg_right
        (le_sup_of_le_left (le_max_left ..)) (by positivity)))
  intro σ hσ
  let f i := (g i).map (barMap σ)
  have hf (i) : PolyCost s.terminal ((f i).map (algebraMap qbar ℂ)) :=
    let e := (hcost i).conjugate (barMap σ)
    ⟨(Nat.cast_le.mpr (SmallPoly.totalDegree_map_le ..)).trans (e.degree.trans hterm),
     (e.norm_map_le _).trans (Real.exp_le_exp.mpr
       ((mul_le_mul_of_nonneg_right (le_sup_of_le_right (le_max_right ..))
         (by positivity)).trans hsl.terminal))⟩
  obtain ⟨p,hp,a,ha,he⟩ := hk _ ht _ hf
  refine ⟨p.support,fun i => coeff i p,fun i hi j => ?_, a,ha,fun y hy => ?_⟩
  · exact ((Nat.cast_le.mpr (freq_bound hi j)).trans hp.degree).trans
      ((mul_le_mul_of_nonneg_right hdC (zero_le_one.trans ht)).trans hsl.width)
  let z := ((R.galMod _ σ)⁻¹).val *ᵥ y
  have ez : (R.galMod _ σ).val *ᵥ z = y := by
    rw [mulVec_mulVec,Units.mul_inv,one_mulVec]

  have eq : (A' z).map (barMap σ) = stroke Q V t (f (cut P Q u y)) y := by
    have hcut : cut P Q u z = cut P Q u y := by funext i; rw [Adapter.cut,Adapter.cut,← ez,hg.tag]
    dsimp only [A']
    rw [gal_stroke _ _ _ _ hσ,ez,hcut]
  dsimp only
  rw [show (A' z).map ((algebraMap qbar ℂ).comp (barMap σ)) =
       ((A' z).map (barMap σ)).map (algebraMap qbar ℂ) from rfl, eq]
  simp only [tone,smul_smul]
  exact stroke_arch Q V t hr ha' harch _ y p.support
    (fun i j => freq i j) _ _ (fun w hw => by rw [← eval_phases]; exact he y hy w hw)

include hη ha ha' hl hr

private lemma service_pair (hη' : η < 1)
    (hR : Q.IsLambda R) (hu : Low P U ℓ) (hv : Low Q V ℓ) (c : ℝ)
    (E : Set (GK K))
    (hE : ∀ σ ∈ E, GoodEmbedding P U L σ ∧ GoodEmbedding Q V R σ) :
    ∀ᶠ k in atTop, Pulls ρ P Q X.tr.val (reduced X ℓ (S k).m).val u U V η c →
      Service ρ (S k) X L R ℓ η E := by
  by_cases hne : (domain P U).Nonempty ∧ (domain Q V).Nonempty
  · filter_upwards [left_service P U X ℓ hη ha hl S hS hu hne.1,
      right_service P Q X R ℓ u V hη ha' hr S hS hR hv hne.2 c,
      hS.degree.eventually (eventual_padicStage ρ Q.dGeom V), hS.slack 1 le_rfl]
      with k h₁ h₂ hd hsl
    intro hp J _ _ t B hb q hq
    obtain ⟨f,hf,lo,r⟩ := h₁ t q hq
    refine ⟨_,lo,r,fun δ hδ => ?_⟩
    have hs : 1 ≤ ((S k).padic:ℝ) := hsl.ref.trans (by simpa using hsl.padic)
    obtain ⟨g,hg,br⟩ := bridge_service P U ρ Q X L ℓ u V _ (by exact_mod_cast hs)
      hd hp t B hb f hf δ (hE δ hδ).1
    obtain ⟨lo',loc⟩ := h₂ t g hg
    exact ⟨_,lo',br,fun σ hσ => loc σ (hE σ hσ).2⟩
  · refine Eventually.of_forall fun k hp => (hne ?_).elim
    obtain ⟨a,hs,h,-⟩ := hp
    obtain ⟨y,hy⟩ : a.Nonempty := by
      by_contra! he
      rw [he,Set.compl_empty,Set.ncard_univ] at hs
      exact (mul_lt_of_lt_one_left (Nat.cast_pos.mpr Nat.card_pos) hη').not_ge hs
    obtain ⟨hm,hm',-⟩ := h y hy
    exact ⟨⟨_, (point_mem P U ha _).mpr hm⟩, ⟨_, (point_mem Q V ha' _).mpr hm'⟩⟩

public lemma service (hη' : η < 1)
    (hL : P.IsLambda L) (hR : Q.IsLambda R)
    (hu : Uniform ρ P Q X u ℓ) :
    ∃ E ∈ 𝓝 1, ∀ᶠ k in atTop, Service ρ (S k) X L R ℓ η E := by
  obtain ⟨c,w,fw,h⟩ := hu.2.2 η hη
  let E := {σ | ∀ p ∈ w, GoodEmbedding P p.1 L σ ∧ GoodEmbedding Q p.2 R σ}
  refine ⟨E,(eventually_all_finite fw).mpr (fun _ _ =>
    (eventual_goodEmbedding P _ hL).and (eventual_goodEmbedding Q _ hR)), ?_⟩
  filter_upwards [hS.level.eventually h, (eventually_all_finite fw).mpr (fun p hp =>
    service_pair P p.1 ρ Q X L R ℓ u p.2 hη ha ha' hl hr S hS hη' hR
      (hu.1 _) (hu.2.1 _) c E (fun σ hσ => hσ p hp))] with k hk hprev
  obtain ⟨U,V,hUV,hp⟩ := hk
  exact hprev (U,V) hUV hp

end OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive
