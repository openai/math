module
public import OAI.NumberTheory.Transcendence.Geo.PD.Theta
public import OAI.NumberTheory.Transcendence.Geo.Ideal.Defs
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH

public import OAI.NumberTheory.Transcendence.Geo.Proj.LinePull
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.Geo.An.Sheaf
public import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots
public import OAI.NumberTheory.Transcendence.Deep.Integral.GroupsSh
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES
public import OAI.NumberTheory.Transcendence.Geo.Betti.CellZig
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# The first Chern class

Via the usual exponential sequence; we define it for holomorphic
line bundles (on plotted spaces). In particular for algebraic line
bundles via analytification, in Betti cohomology.

See `AlgebraicGeometry.SFT.c1`.

Conventions:
* `en z = exp(2πi z)`.
* For a line bundle L, `frameCo` is the Godement 1-cochain in
  units which is locally δ₀(frame) for any local frame (in
  discontinuous coordinates).
* c₁ is the **negative** of the differentiate-lift boundary
  homomorphism applied to [frameCo]. One way to remember the
  sign is that the supported class of a transverse section
  should be the **positive** orientation.
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open Analytic HolRing

/-! ## Normalized exponential, including on holomorphic stalks -/

def period : ℂ := 2 * Real.pi * Complex.I

theorem period_ne : period ≠ 0 := mul_ne_zero
  (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero

def en (z : ℂ) := Complex.exp (z * period)

theorem en_add (x y) : en (x+y) = en x * en y := by rw [en, add_mul, Complex.exp_add]; rfl
@[simp] theorem en_zero : en 0 = 1 := by rw [en, zero_mul, Complex.exp_zero]

theorem en_ne_zero (z) : en z ≠ 0 := Complex.exp_ne_zero _

theorem en_eq_one (z) : en z = 1 ↔ ∃ n : ℤ, ↑n = z := by
  rw [en, Complex.exp_eq_one_iff]
  exact exists_congr fun _ => (mul_left_inj' period_ne).trans eq_comm

@[simp] theorem en_intCast (n : ℤ) : en n = 1 := (en_eq_one _).mpr ⟨_, rfl⟩

theorem en_analytic (z) : AnalyticAt ℂ en z :=
  (analyticAt_id.mul analyticAt_const).cexp

def logn (z : ℂ) := Complex.log z / period

theorem en_logn {z} (h : z ≠ 0) : en (logn z) = z := by
  rw [logn, en, div_mul_cancel₀ _ period_ne, Complex.exp_log h]

@[simp] theorem logn_one : logn 1 = 0 := by rw [logn, Complex.log_one, zero_div]

theorem logn_analytic : AnalyticAt ℂ logn (1:ℂ) :=
  (analyticAt_clog Complex.one_mem_slitPlane).div analyticAt_const period_ne

theorem logn_en : logn ∘ en =ᶠ[𝓝 0] id := by
  have hc : ContinuousAt (fun z => (z * period).im) 0 := by fun_prop
  have hp := Real.pi_pos
  filter_upwards [hc.eventually (Ioo_mem_nhds (a := -Real.pi) (b := Real.pi)
    (by simpa) (by simpa))] with z hz
  rw [Function.comp_apply, logn, en, Complex.log_exp hz.1 hz.2.le, mul_div_cancel_right₀ _ period_ne]
  rfl

section Stalk

variable {A : Type*} [CommRing A] [Algebra ℂ A] [HolRing A]

def unary (f : ℂ → ℂ) (a : A) := op (fun z => f (z ())) (fun _ => a)

theorem value_unary {f : ℂ → ℂ} {a : A} (hf : AnalyticAt ℂ f (value a)) :
    value (unary f a) = f (value a) :=
  value_op (hf.comp_of_eq (analyticAt_coord ()) rfl)

theorem unary_congr {f g} {a : A} (h : f =ᶠ[𝓝 (value a)] g) :
    unary f a = unary g a :=
  op_congr (h.comp_tendsto (analyticAt_coord (z := value ∘ fun _ => a) ()).continuousAt)

@[simp] theorem unary_id (a : A) : unary id a = a := op_coord () _

theorem unary_op {ι : Type} [Fintype ι] {v : ι → A} {f : ℂ → ℂ} {g : (ι → ℂ) → ℂ}
    (hg : AnalyticAt ℂ g (value ∘ v)) (hf : AnalyticAt ℂ f (g (value ∘ v))) :
    unary f (op g v) = op (f ∘ g) v :=
  (op_comp (f := fun z => f (z ())) (g := fun z _ => g z)
    (hf.comp_of_eq (analyticAt_coord ()) rfl) (AnalyticAt.pi fun _ => hg)).symm

theorem unary_comp {f g : ℂ → ℂ} {a : A}
    (hg : AnalyticAt ℂ g (value a)) (hf : AnalyticAt ℂ f (g (value a))) :
    unary f (unary g a) = unary (f ∘ g) a :=
  unary_op (hg.comp_of_eq (analyticAt_coord ()) rfl) hf

theorem unary_alg {f z} (hf : AnalyticAt ℂ f z) :
    unary f (algebraMap ℂ A z) = algebraMap ℂ A (f z) := by
  rw [← op_const z (fun _ : Unit => (0:A)), unary_op analyticAt_const hf]
  exact op_const ..

theorem unary_en_add (a b : A) :
    unary en (a+b) = unary en a * unary en b := by
  let v : Bool → A | true => a | false => b
  let f : (Bool → ℂ) → ℂ := fun z => z true
  let g : (Bool → ℂ) → ℂ := fun z => z false
  have hf : AnalyticAt ℂ f (value ∘ v) := analyticAt_coord _
  have hg : AnalyticAt ℂ g (value ∘ v) := analyticAt_coord _
  rw [show a = op f v from (op_coord true v).symm, show b = op g v from (op_coord false v).symm,
      ← op_add hf hg, unary_op (g := fun z => f z + g z) (hf.add hg) (en_analytic _), unary_op hf (en_analytic _),
      unary_op hg (en_analytic _), ← op_mul ((en_analytic _).comp hf) ((en_analytic _).comp hg)]
  exact congrArg (op · v) (funext fun z => en_add _ _)

theorem unary_en_int (n : ℤ) : unary en (n:A) = 1 := by
  simpa using unary_alg (A := A) (en_analytic n)

theorem unary_en_eq_one (a : A) :
    unary en a = 1 ↔ ∃ n : ℤ, ↑n = a := by
  refine ⟨fun h => ?_, by rintro ⟨n, rfl⟩; exact unary_en_int n⟩
  obtain ⟨n, hn⟩ := (en_eq_one (value a)).mp (by rw [← value_unary (en_analytic _), h, map_one])
  refine ⟨n, (sub_eq_zero.mp ?_).symm⟩
  let b := a - n
  have hb : value b = 0 := by simp [b, hn]
  have he : unary en b = 1 := by
    simpa only [b, sub_add_cancel, h, unary_en_int, mul_one] using (unary_en_add b n).symm
  calc
    b = unary (logn ∘ en) b := (unary_id b).symm.trans (unary_congr (by rw [hb]; exact logn_en.symm))
    _ = unary logn (unary en b) :=
      (unary_comp (en_analytic _) (by rw [hb, en_zero]; exact logn_analytic)).symm
    _ = 0 := by rw [he]; simpa using unary_alg (A := A) logn_analytic

theorem isUnit_unary_en (a : A) : IsUnit (unary en a) :=
  HolRing.isUnit_iff.mpr (by rw [value_unary (en_analytic _)]; exact en_ne_zero _)

theorem exists_unary_en {a : A} (ha : IsUnit a) : ∃ b, unary en b = a := by
  have h := HolRing.isUnit_iff.mp ha
  let c := a * algebraMap ℂ A (value a)⁻¹
  have hc : value c = 1 := by
    dsimp [c]
    rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply,
      mul_inv_cancel₀ h]
  have e : unary en (unary logn c) = c := by
    rw [unary_comp (by rw [hc]; exact logn_analytic) (en_analytic _)]
    exact (unary_congr (g := id) (by
      rw [hc]; exact (eventually_ne_nhds one_ne_zero).mono fun _ hz => en_logn hz)).trans (unary_id _)
  refine ⟨unary logn c + algebraMap ℂ A (logn (value a)), ?_⟩
  rw [unary_en_add, e, unary_alg (en_analytic _), en_logn h]
  dsimp [c]
  rw [mul_assoc, ← map_mul, inv_mul_cancel₀ h, map_one, mul_one]

def stalkExp : A →+ Additive Aˣ where
  toFun a := Additive.ofMul (isUnit_unary_en a).unit
  map_zero' := Additive.toMul.injective (Units.ext (by
    change unary en (0:A) = 1
    simpa using unary_en_int (A := A) 0))
  map_add' a b := Additive.toMul.injective (Units.ext (unary_en_add a b))

end Stalk

/-! ## Exponential exact sequence -/

variable {X : Type} [TopologicalSpace X] (R : RingSh (TopSite X))

section

variable [∀ x : X, Algebra ℂ (R x)] [∀ x : X, HolRing (R x)] [R.IsHol]

def expHom : R.toAbSh.Hom R.unitsAb where
  app x := stalkExp (A := R x)
  map := by
    apply Sheets.map_of_regAt
    intro x s hs
    exact RingSh.IsHol.regAt_op (p := fun z => en (z ())) (fun _ => hs)
      ((en_analytic _).comp (analyticAt_coord ()))

end

def intHom : (AbSh.const (TopSite X) ℤ).Hom R.toAbSh where
  app x := (Int.castRingHom (R x)).toAddMonoidHom
  map := Sheets.map_from_const (fun n => Sheets.global_of_regAt (fun x => by
    change R.RegAt x (fun _ => ↑n)
    have e : n • (1 : R.Raw) = fun _ => ↑n :=
      funext fun y => zsmul_one _
    rw [← e]; exact Sheets.RegAt.zsmul (R.regAt_one x) _))

theorem expExact [∀ x : X, Algebra ℂ (R x)] [∀ x : X, HolRing (R x)] [R.IsHol] :
    AbSh.ShortExact (intHom R) (expHom R) where
  inj x m n h := by
    change ℤ at m n
    change (↑m : R x) = ↑n at h
    exact Int.cast_injective (α := ℂ) (by simpa only [map_intCast] using congrArg value h)
  exact x a := by
    have e : Function.Injective (fun u : Additive (R x)ˣ => u.toMul.val) :=
      fun _ _ h => Additive.toMul.injective (Units.ext h)
    exact e.eq_iff.symm.trans (unary_en_eq_one (A := R x) a)
  surj x b := by
    let u := Additive.toMul (α := (R x)ˣ) b
    obtain ⟨a, ha⟩ := exists_unary_en u.isUnit
    exact ⟨a, show stalkExp a = Additive.ofMul u from Additive.toMul.injective (Units.ext ha)⟩

/-! ## c₁ definition -/

def frameZero (u : R.Rawˣ) : R.unitsAb.D0 := fun x =>
  Additive.ofMul (Units.map (Pi.evalRingHom R x) u)

variable {R}

/-- The Godement 1-cocycle representing a line bundle, via local frames. -/
def frameCo (L : LineBundle R) : R.unitsAb.D1 :=
  fun x => R.unitsAb.δ0 (frameZero R (L.exists_frame x).choose) x

def frameClass (L : LineBundle R) : R.unitsAb.H 1 :=
  R.unitsAb.clLow (frameCo L)

def c1Ab [∀ x : X, Algebra ℂ (R x)] [∀ x : X, HolRing (R x)] [R.IsHol]
    (L : LineBundle R) : (AbSh.const (TopSite X) ℤ).H 2 :=
  -(expExact R).conn (by decide : (1:ℤ) + 1 = 2) (frameClass L)

variable [Plots X]

def c1Sh (L : LineBundle (HolSheaf X)) : Betti.sheafCohom ℤ X 2 :=
  ((AbSh.single.toConst (TopSite X) 0 ℤ).onCochains _).H _ (c1Ab L)

def c1Hol (L : LineBundle (HolSheaf X)) : Betti.cohom ℤ X 2 :=
  Betti.shBet _ _ _ (c1Sh L)

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard

namespace AlgebraicGeometry.SFT
open OAI.NumberTheory.Transcendence Analytic PeriodRelations.Picard

variable {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ)

/-- Analytification of a line bundle. Uses the plot structure sheaf
(sufficient for c₁; of particular interest on smooth schemes). -/
def holLine : X.X.Line →* LineBundle (HolSheaf (X.pt s)) :=
  (X.π.anHolMap s).lineMap

/-- First Chern class (integral, Betti). -/
def c1 (L : X.X.Line) : Betti.cohom ℤ (X.pt s) 2 :=
  c1Hol (X.holLine s L)

end AlgebraicGeometry.SFT

/-! ## Basic API and normalization: specs -/

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard

class ChernLaws : Prop where
  respects {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ) {L M : X.X.Line}
      (h : L.Isomorphic M) :
      X.c1 s L = X.c1 s M
  mul {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ) (L M) :
      X.c1 s (L * M) = X.c1 s L + X.c1 s M
  pull_sq {S T : Scheme.{0}} (X : SFT S) (Y : SFT T) (f : X.X ⟶ Y.X) (g : S ⟶ T)
      (w : f ≫ Y.π = X.π ≫ g) {s : S.pt ℂ} {t : T.pt ℂ} (e : g.pt s = t) (L) :
      X.c1 s (f.lineMap L) =
        Betti.pullH ℤ ⟨f.anSq g w e, f.continuous_anSq g w e⟩ 2 (Y.c1 t L)

class ChernThom : Prop where
  c1_eq_theta {k : Type} [Field k] {X D U : SchFT k} {i : D ⟶ X} {j : U ⟶ X}
      (h : SFT.ThomPair i j 1) (s : (Sp k).pt ℂ) {L : X.X.Line} {r : X.X.Raw}
      (hr : L.Reg r) (he : ∀ x, i.hom.ker.stalk x = Ideal.span {r x}) :
      X.c1 s L = Betti.πH ℤ _ _ (h.theta s ℤ)

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard

namespace AlgebraicGeometry.SFT
open OAI.NumberTheory.Transcendence PeriodRelations.Picard

variable [ChernLaws] {S : Scheme.{0}} (X : SFT S) (s : S.pt ℂ)

theorem c1_eq {L M : X.X.Line} (h : L.Isomorphic M) : X.c1 s L = X.c1 s M :=
  ChernLaws.respects X s h

theorem c1_mul (L M) : X.c1 s (L * M) = X.c1 s L + X.c1 s M :=
  ChernLaws.mul X s L M

theorem c1_one : X.c1 s 1 = 0 :=
  (add_eq_left.mp ((X.c1_mul s 1 1).symm.trans (by rw [one_mul])))

theorem c1_inv (L) : X.c1 s L⁻¹ = -X.c1 s L :=
  eq_neg_of_add_eq_zero_left (by rw [← c1_mul, inv_mul_cancel, c1_one])

theorem c1_div (L M) : X.c1 s (L / M) = X.c1 s L - X.c1 s M := by
  rw [div_eq_mul_inv, c1_mul, c1_inv, sub_eq_add_neg]

theorem c1_pow (L) (n : ℕ) : X.c1 s (L ^ n) = n • X.c1 s L := by
  induction n with
  | zero => rw [pow_zero, zero_smul, c1_one]
  | succ m ih => rw [pow_succ, c1_mul, ih, succ_nsmul]

theorem c1_zpow (L) (n : ℤ) : X.c1 s (L ^ n) = n • X.c1 s L := by
  cases n with
  | ofNat n => change X.c1 s (L ^ (n:ℤ)) = (n:ℤ) • _; rw [zpow_natCast, c1_pow, natCast_zsmul]
  | negSucc n =>
    rw [zpow_negSucc, c1_inv, c1_pow, negSucc_zsmul]

variable {X}

theorem c1_pull {Y : SFT S} (f : X ⟶ Y) (L) :
    X.c1 s (f.hom.lineMap L) = Betti.pullH ℤ (f.an s) 2 (Y.c1 s L) :=
  ChernLaws.pull_sq X Y f.hom (𝟙 _) (by rw [Category.comp_id, f.over]) (by simp) L

end AlgebraicGeometry.SFT
