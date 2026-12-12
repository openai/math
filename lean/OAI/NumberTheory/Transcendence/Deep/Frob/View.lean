module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Branch
public import OAI.NumberTheory.Transcendence.MumfordTate.F.LogOp
public import OAI.NumberTheory.Transcendence.Shared.ModPower
import OAI.NumberTheory.Transcendence.Arith.Local.Adic

/-!
# Frobenius matrices giving slopes

A polynomial-line family, viewed p-adically. Here we build the
`LogOp`s from which the slope theory produces Frobenius matrices of
controlled pole slope. We also verify the finite pole condition at
infinity by comparing the two charts.

* `PFrame`: a frame on one chart. `Link` between frames on positive
  and negative chart.
* `View` of a frame at the given prime; includes the operation
  (`Crys.Op`), constants in integers of Cp, and square root.
* `View.op`; `View.finitePole`.
* Tests in finite coefficients (`columns` and `cusp`).
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.Crys

open MumfordTate MumfordTate.F
open scoped Polynomial PowerSeries LaurentSeries

variable {p : ℕ} {R S U : Type} [CommRing R] [CommRing S] [CommRing U]

namespace Matched

variable {k k' : Type} [CommRing k] [CommRing k']
variable {a : Data S k} {a' : Data U k'}

lemma map {d : R} {x y : R →+* S} {u : S} (m : Matched p d a x y u)
    (f : S →+* U) (dp : a.pd.pd.IsDPMorphism a'.pd.pd f) :
    Matched p d a' (f.comp x) (f.comp y) (f u) := by
  have h {s t : S} (e : a.red s = a.red t) : a'.red (f s) = a'.red (f t) := by
    have : s - t ∈ a.pd.ideal := by rw [← a.ker, RingHom.mem_ker, map_sub, e, sub_self]
    have : f (s-t) ∈ a'.pd.ideal := dp.ideal_comp (Ideal.mem_map_of_mem _ this)
    rwa [← a'.ker, RingHom.mem_ker, map_sub, map_sub, sub_eq_zero] at this
  constructor
  · simpa using h (s := p) (t := 0) (by simp [m.modp])
  · intro g
    simpa using h (s := y g) (t := x g ^ p) (by rw [m.congr, map_pow])
  · simp [m.twist]
  · simpa using h (s := u) (t := 1) (by simp [m.red])

lemma poly [Fact p.Prime] {f : R →+* S} {x y : S}
    (hp : (p : k) = 0)
    (hf : ∀ r, a.red (f r) = a.red (f r) ^ p)
    (hy : a.red y = a.red x ^ p) :
    ∀ g : R[X], a.red (g.eval₂ f y) = a.red (g.eval₂ f x) ^ p := by
  change ∀ g, (a.red.comp (Polynomial.eval₂RingHom f y)) g =
    ((frob p hp).comp (a.red.comp (Polynomial.eval₂RingHom f x))) g
  refine DFunLike.congr_fun (Polynomial.ringHom_ext (fun r => ?_) ?_)
  · simpa [frob_apply] using hf r
  · simpa [frob_apply] using hy

end Matched

open Polynomial (eval₂RingHom)

lemma map_eval₂ (f : S →+* U)
    {g : R →+* S} {g' : R →+* U} {x : S} {y : U}
    (hg : f.comp g = g') (hx : f x = y) :
    f.comp (eval₂RingHom g x) = eval₂RingHom g' y := by
  subst_vars
  exact RingHom.ext fun _ => Polynomial.hom_eval₂ ..

open LogFam hiding X
variable {J : Type} [SmallCategory J]

structure PFrame (R : Type) [CommRing R] (A : Cell J) (i : ℤ) (I : Type) where
  d : R[X]
  zero : d.coeff 0 = 0
  one : d.coeff 1 = 1
  T : LogSch
  b : Branch T d
  F : J ⥤ LogFam T
  good : HasCoord F
  v : I → hcell F A i
  frame : IsFrame v

variable {A : Cell J} {i : ℤ} {I K : Type}

namespace PFrame
variable (a : PFrame R A i I)

open Polynomial

lemma eval_d (g : R →+* S) (x : S) :
    a.d.eval₂ g x = x * a.d.divX.eval₂ g x := by
  conv => lhs; rw [← divX_mul_X_add a.d, a.zero, map_zero, add_zero, eval₂_mul, eval₂_X]
  rw [mul_comm]

lemma unit_series (g : R →+* S⟦X⟧) (n : ℕ) (hn : n ≠ 0) :
    IsUnit (a.d.divX.eval₂ g (PowerSeries.X ^ n)) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, hom_eval₂, map_pow,
    PowerSeries.constantCoeff_X, zero_pow hn, eval₂_at_zero, coeff_divX, a.one, map_one]
  exact isUnit_one

lemma match_power [Fact p.Prime] {k : Type} [CommRing k] (c : Data S k)
    (g : R →+* S) (hp : (p : k) = 0) (hg : ∀ r, c.red (g r) = c.red (g r) ^ p)
    (x : S) (hx : IsUnit (a.d.divX.eval₂ g x)) :
    ∃ u, Matched p a.d c (eval₂RingHom g x) (eval₂RingHom g (x ^ p)) u := by
  obtain ⟨u, hu⟩ := (hx.pow p).dvd (a := a.d.divX.eval₂ g (x ^ p))
  have h := Matched.poly hp hg (map_pow c.red x p)
  refine ⟨u, hp, h, ?_, ?_⟩
  · rw [coe_eval₂RingHom, coe_eval₂RingHom, a.eval_d, a.eval_d, hu, mul_pow, mul_assoc]
  · apply ((hx.pow p).map c.red).mul_right_inj.mp
    rw [← map_mul, ← hu, h, mul_one, map_pow]

end PFrame

structure Link (a : PFrame R A i I) (b : PFrame R A i K) where
  T : LogSch
  F : J ⥤ LogFam T
  r : a.T ⟶ T
  s : b.T ⟶ T
  pos : DMap a.F F r
  neg : DMap b.F F s
  pos_bc : pos.IsBC
  neg_bc : neg.IsBC
  overlap {S : Type} [CommRing S] (g : R →+* S) (x y : S) (h : x * y = 1)
      (hy : IsUnit (eval₂RingHom g y b.d)) :
    ∃ hx : IsUnit (eval₂RingHom g x a.d),
      (a.b.ordinary _ hx).hom ≫ r.hom = (b.b.ordinary _ hy).hom ≫ s.hom

variable [Fact p.Prime]

/-- View a frame p-adically. -/
structure View (B : L.Base) (p : ℕ) [Fact p.Prime] (a : PFrame R A i I) where
  o : Op
  hp : 2 < p
  π : Integers p
  sq : π ^ 2 = p
  ρ : R →+* Integers p
  fixed (r : R) : (p : Integers p) ∣ ρ r - ρ r ^ p
  d : a.d = B.dOver R

variable {a : PFrame R A i I} {b : PFrame R A i K}
variable {B : L.Base}

namespace View

variable (v : View B p a)

include v in
lemma eval_d (f : R →+* S) (x : S) :
    a.d.eval₂ f x = B.dval x := by
  rw [v.d, Polynomial.eval₂_eq_eval_map, L.Base.map_dOver]
  rfl

section
variable (g : Integers p →+* S) (hn : IsNilpotent (p : S))

@[implicit_reducible]
def data (g : Integers p →+* S) (hn : IsNilpotent (p : S)) :
    Data S (S ⧸ Ideal.span {g v.π}) where
  pd := MainPD.ram (by decide) v.hp hn (sq_map v.sq g)
  nil := by
    rw [MainPD.ram_π]
    exact .of_pow (m := 2) (by rw [sq_map v.sq g]; exact hn)
  safe := safe_of_nil hn
  red := modBy _
  surj := Ideal.Quotient.mk_surjective
  ker := by rw [modBy, Ideal.mk_ker, MainPD.ideal, MainPD.ram_π]

lemma modp : (p : S ⧸ Ideal.span {g v.π}) = 0 :=
  cast_quot_eq_zero p (dvd_p v.sq g)

lemma red_fixed (r : R) :
    (v.data g hn).red (g (v.ρ r)) = (v.data g hn).red (g (v.ρ r)) ^ p := by
  rw [← map_pow]
  apply dvd_sub_iff_mod.mp
  apply (dvd_p v.sq g).trans
  simpa using map_dvd g (v.fixed r)

lemma data_dp (f : S →+* U) (k : Integers p →+* U)
    (eq : f.comp g = k) (hu : IsNilpotent (p : U)) :
    (v.data g hn).pd.pd.IsDPMorphism (v.data k hu).pd.pd f := by
  rw [show (v.data k hu).pd = (v.data g hn).pd.map f from
    (MainPD.map_ram _ _ f hn hu _ _ (DFunLike.congr_fun eq _)).symm]
  exact MainPD.isDPMorphism ..

end

lemma matched {g : Integers p →+* S} {x y u : S}
    (h : Matches B v.π g x y u) :
    Matched p a.d (v.data g h.nil) (eval₂RingHom (g.comp v.ρ) x)
      (eval₂RingHom (g.comp v.ρ) y) u where
  modp := v.modp g
  congr := Matched.poly (v.modp g) (v.red_fixed g h.nil)
    (by rw [← map_pow]; exact dvd_sub_iff_mod.mp h.congr)
  twist := by simpa [v.eval_d] using h.ratio
  red := by rw [← map_one (v.data g h.nil).red]; exact dvd_sub_iff_mod.mp h.congrD

variable [Fintype I]

def op (j l : I) : LogOp B v.π where
  sq := v.sq
  val _ _ _ _ h := a.b.matrix v.o a.good a.frame (v.matched h) j l
  natural _ _ _ _ _ f := congrArg (fun M => M j l)
    (a.b.naturality v.o a.good a.frame _ _ f (v.data_dp _ _ f _ rfl _)
      (map_eval₂ f rfl rfl) (map_eval₂ f rfl rfl) rfl)

lemma power (g : Integers p →+* S) (x : S) (hx : IsUnit (B.qval x)) (hn) :
    Matrix.of (fun j l => (v.op j l).power g x hx hn) =
      a.b.matrix v.o a.good a.frame (v.matched (matches_power v.sq g x hx hn)) := rfl

end View

/-! ### Comparison at infinity -/

namespace Link

open HahnSeries LaurentSeries

private def pole (e : ℤ) (n : ℕ) : R[X] →+* R⸨X⸩ :=
  eval₂RingHom (algebraMap _ _) ((single e 1) ^ n)

private lemma map_pole (f : R →+* S) (e : ℤ) (n : ℕ) :
    (mapHom f).comp (pole e n) =
      eval₂RingHom ((algebraMap S _).comp f) ((single e 1) ^ n) :=
  map_eval₂ _ (RingHom.ext (mapHom_algebraMap f))
    (by rw [map_pow, mapHom_single, map_one])

private lemma alg : (ofPowerSeries ℤ R).comp PowerSeries.C = algebraMap R R⸨X⸩ := by
  exact RingHom.ext fun x => ofPowerSeries_C x

private lemma unit_pole (a : PFrame R A i I) (n : ℕ) (hn : n ≠ 0) :
    IsUnit (pole 1 n a.d) := by
  rw [pole, Polynomial.coe_eval₂RingHom, a.eval_d]
  apply ((isUnit_single_one _).pow n).mul
  have h := (a.unit_series PowerSeries.C n hn).map (ofPowerSeries ℤ R)
  rw [Polynomial.hom_eval₂, map_pow, ofPowerSeries_X, alg] at h
  exact h

variable (c : Link a b)

private lemma pole_overlap (n : ℕ) (hn : n ≠ 0) :
    ∃ (hx : IsUnit (pole (-1) n a.d)) (hy : IsUnit (pole 1 n b.d)),
      (a.b.ordinary _ hx).hom ≫ c.r.hom = (b.b.ordinary _ hy).hom ≫ c.s.hom := by
  obtain ⟨hx, h⟩ := c.overlap (algebraMap R R⸨X⸩) ((single (-1) 1) ^ n)
    _ (by rw [← mul_pow, single_mul_single]; simp) (unit_pole b n hn)
  exact ⟨hx, _, h⟩

variable [Fintype I] [Fintype K]

private abbrev Pos (c : Link a b) (L : Matrix I K R⸨X⸩) :=
  a.b.Across b.b c.pos c.neg a.v b.v (pole (-1) 1) (pole 1 1) L

private abbrev Neg (c : Link a b) (p : ℕ) (N : Matrix K I R⸨X⸩) :=
  b.b.Across a.b c.neg c.pos b.v a.v (pole 1 p) (pole (-1) p) N

omit [Fintype K] in
private lemma pos_exists : ∃ L, c.Pos L := by
  obtain ⟨_, _, h⟩ := c.pole_overlap 1 one_ne_zero
  exact a.b.across_exists a.frame b.b c.pos_bc c.neg_bc b.v _ _ h

omit [Fintype I] in
private lemma neg_exists (p : ℕ) [Fact p.Prime] : ∃ N, c.Neg p N := by
  obtain ⟨_, _, h⟩ := c.pole_overlap p (Fact.out : p.Prime).ne_zero
  exact b.b.across_exists b.frame a.b c.neg_bc c.pos_bc a.v _ _ h.symm

/- We keep the frame changes over R((X)). For the following calculation,
`x` is the positive-chart specialization at `X⁻¹`, `y` the
negative-chart specialization at `X`. -/

private lemma atInfinity (v : View B p a) {L N} (hL : c.Pos L) (hN : c.Neg p N)
    (g : Integers p →+* S) (hx : B.Ordinary (infinity S)) (hn : IsNilpotent (p : S)) :
    ∃ M : Matrix K K S⟦X⟧,
      Matrix.of (fun j l => (v.op j l).atInfinity g hx hn) =
        L.map (mapHom (g.comp v.ρ)) * M.map (ofPowerSeries ℤ S) *
          N.map (mapHom (g.comp v.ρ)) := by
  let ℓ := ofPowerSeries ℤ S
  let g₁ := (algebraMap S S⸨X⸩).comp g
  let g₂ := (PowerSeries.C (R := S)).comp g
  have e : ℓ.comp g₂ = g₁ := by
    rw [show ℓ.comp g₂ = (ℓ.comp PowerSeries.C).comp g from rfl,
      show ℓ.comp PowerSeries.C = _ from alg]
  have hn₁ := isNilpotent_laurent hn
  have hn₂ : IsNilpotent (p : S⟦X⟧) := by simpa using hn.map PowerSeries.C
  have dp := v.data_dp g₂ hn₂ ℓ g₁ e hn₁
  have m := v.matched (matches_power v.sq g₁ (infinity S) hx.qval hn₁)
  have ub := b.unit_series (g₂.comp v.ρ) 1 one_ne_zero
  rw [pow_one] at ub
  obtain ⟨u, m'⟩ := b.match_power (v.data g₂ hn₂) (g₂.comp v.ρ)
    (v.modp _) (v.red_fixed g₂ hn₂) PowerSeries.X ub
  refine ⟨b.b.matrix v.o b.good b.frame m', ?_⟩
  have m₁ := m'.map ℓ dp
  have e' : ℓ.comp (g₂.comp v.ρ) = g₁.comp v.ρ :=
    congrArg (fun h => RingHom.comp h v.ρ) e
  change a.b.matrix v.o a.good a.frame m = _ * (b.b.matrix v.o b.good b.frame m').map ℓ * _
  rw [b.b.naturality _ _ _ m' m₁ ℓ dp rfl rfl rfl]
  refine a.b.transition v.o a.good a.frame m b.good b.frame m₁ c.pos_bc
    (hL.map _ ?_ ?_) (hN.map _ ?_ ?_)
  · rw [map_pole, pow_one]; rfl
  · rw [map_pole, pow_one, map_eval₂ ℓ e' ofPowerSeries_X]; rfl
  · rw [map_pole, map_eval₂ ℓ e' (show ℓ (PowerSeries.X ^ p) = (single 1 1) ^ p from
        (map_pow ..).trans (congrArg (· ^ p) ofPowerSeries_X))]
    rfl
  · rw [map_pole]; rfl

end Link

namespace View

variable [Fintype I] (v : View B p a)

/-- No uncontrolled growth at infinity, via a second chart. -/
theorem finitePole [Fintype K] (c : Link a b) (j l : I) :
    (v.op j l).FinitePole := by
  obtain ⟨L, hL⟩ := c.pos_exists
  obtain ⟨N, hN⟩ := c.neg_exists p
  apply LogOp.finitePole_of_transition _ v.ρ j l L N
  intro S _ g hx hn
  obtain ⟨M, e⟩ := c.atInfinity v hL hN g hx hn
  exact ⟨M, congrArg (fun m => m j l) e⟩

/-! ### Matrices over slope ring -/

variable (k : SlopeKit B p)

def cusp : Matrix I I (Integers p)⟦X⟧ :=
  Matrix.of fun j l => k.cusp (v.op j l)

def point (a : Integers p) (ha : B.Ordinary a) : Matrix I I (Integers p) :=
  Matrix.of fun j l => k.specialize (v.op j l) a ha

section
variable [Fintype K] (c : Link a b)

def slope : Matrix I I (SlopeRing B p) :=
  Matrix.of fun j l => k.realize (v.op j l) (v.finitePole c j l)

lemma coe_slope :
    (v.slope k c).map Subtype.val = (v.cusp k).map (cuspIntegral p) :=
  Matrix.ext fun _ _ => k.coe_realize ..

lemma point_slope (x : Integers p) (hx : B.Ordinary x) :
    (v.slope k c).map (k.point x hx) = (v.point k x hx).map (algebraMap _ _) :=
  Matrix.ext fun _ _ => k.point_realize ..
end

open PowerSeries

private lemma cusp_ext {x y : (Integers p)⟦X⟧}
    (h : ∀ {S : Type} [CommRing S] (g : (Integers p)⟦X⟧ →+* S),
      IsNilpotent (p : S) → IsNilpotent (g X) → g x = g y) :
    x = y := by
  refine PowerSeries.ext fun n => ModPower.ext p fun m => ?_
  let f := ModPower.mk (R := Integers p) p m
  let q := modBy (X ^ (n + 1) : (ModPower p (Integers p) m)⟦X⟧)
  have e := h (q.comp (map f))
    (by simpa using (ModPower.isNilpotent p (Integers p) m).map (q.comp C))
    ⟨n + 1, by rw [RingHom.comp_apply, map_X, ← map_pow]; exact modBy_self _⟩
  rw [RingHom.comp_apply, RingHom.comp_apply] at e
  have z := X_pow_dvd_iff.mp (dvd_sub_iff_mod.mpr e) n (Nat.lt_succ_self _)
  rwa [map_sub, coeff_map, coeff_map, sub_eq_zero] at z

end View

open PowerSeries

/-- A series in the frame coming from a marking on the closed locus. -/
def PFrame.Tells [Fintype I] (a : PFrame R A i I) (η : I → R⟦X⟧) : Prop :=
  ∃ c : Mark a.F A i, ∀ {S : Type} [CommRing S] (g : R⟦X⟧ →+* S), IsNilpotent (g X) →
    c.Value a.v (a.b.eval (eval₂RingHom (g.comp C) (g X))) (scalars S) (g ∘ η)

namespace View

variable [Fintype I] (v : View B p a) (k : SlopeKit B p)

lemma cusp_eq (η : I → R⟦X⟧) (hη : a.Tells η) :
    map v.ρ ∘ η = (v.cusp k).mulVec (expand p (Fact.out : p.Prime).ne_zero ∘ map v.ρ ∘ η) := by
  obtain ⟨c, hc⟩ := hη
  refine funext fun j => cusp_ext ?_
  intro S _ g hn hx
  rw [RingHom.map_mulVec]
  let m := matches_power (B := B) v.sq (g.comp C) (g X) (cusp_test_ok g) hn
  have e : (v.cusp k).map g = a.b.matrix v.o a.good a.frame (v.matched m) :=
    Matrix.ext fun _ _ => k.map_cusp _ g hn
  let f := map v.ρ
  let σ := (expand p (Fact.out : p.Prime).ne_zero (R := Integers p)).toRingHom
  rw [e]
  change (((g.comp f) ∘ η) j) = Matrix.mulVec _ ((g.comp (σ.comp f)) ∘ η) j
  refine congrFun (c.branch_eq v.o a.good a.frame a.b (v.matched m) ?_ ?_) j
  · have e : (g.comp f).comp C = (g.comp C).comp v.ρ :=
      RingHom.ext fun _ => by simp [f]
    have eq : (g.comp f) X = g X := by simp [f]
    rw [← e, ← eq]
    exact @hc S _ _ (by rw [eq]; exact hx)
  · have e : (g.comp (σ.comp f)).comp C = (g.comp C).comp v.ρ :=
      RingHom.ext fun _ => by simp [σ, f, expand_C]
    have eq : (g.comp (σ.comp f)) X = g X ^ p := by simp [σ, f]
    rw [← e, ← eq]
    refine @hc S _ _ ?_
    rw [eq]
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, by rw [pow_right_comm, hm, zero_pow (Fact.out : p.Prime).ne_zero]⟩

set_option maxHeartbeats 800000 in
lemma slope_cusp [Fintype K] (c : Link a b)
    (η : I → R⟦X⟧) (hη : a.Tells η)
    (z : I → ℂ_[p]⸨X⸩) (ez : cuspIntegral p ∘ map v.ρ ∘ η = z) :
    ((v.slope k c).map Subtype.val).mulVec (phi p ∘ z) = z := by
  let x := map v.ρ ∘ η
  let y := expand p (Fact.out : p.Prime).ne_zero ∘ x
  have e : cuspIntegral p ∘ y = phi p ∘ z := by
    rw [← ez]
    refine funext fun j => ?_
    simp only [Function.comp_apply, cuspIntegral, y, x,
      RingHom.comp_apply, map_expand, phi]
    let q : ℂ_[p]⟦X⟧ := map (algebraMap (Integers p) ℂ_[p]) (map v.ρ (η j))
    exact (LaurentSeries.expand_coe ⟨p, (Fact.out : p.Prime).pos⟩ q).symm
  rw [coe_slope, ← e]
  refine funext fun j => ?_
  rw [← ez, ← RingHom.map_mulVec, show (v.cusp k).mulVec y = x from (v.cusp_eq k η hη).symm]
  rfl

lemma slope_cusp_rat [Fintype K] (c : Link a b)
    (η : I → R⟦X⟧) (hη : a.Tells η)
    (f : R →+* ℚ) (hf : (algebraMap (Integers p) ℂ_[p]).comp v.ρ =
      (algebraMap ℚ ℂ_[p]).comp f)
    (z : I → ℚ⟦X⟧) (ez : map f ∘ η = z) :
    ((v.slope k c).map Subtype.val).mulVec (phi p ∘ cuspCp p ∘ z) = cuspCp p ∘ z := by
  refine slope_cusp v k c η hη _ ?_
  rw [← ez]
  funext j
  simp only [Function.comp_apply, cuspIntegral, cuspCp, RingHom.comp_apply]
  congr 1
  exact PowerSeries.ext fun n => by simp only [coeff_map]; exact DFunLike.congr_fun hf _

open LogSch

/-- Test at ordinary points where the operation can be computed by
absolute Frobenius. The coefficient ring of the test need not itself
have a Frobenius lift. -/
lemma columns (x : Integers p) (hx : B.Ordinary x)
    (g : Integers p →+* S) (r : Pad p U) (s : U →+* S)
    {t : units (Sp U) ⟶ a.T}
    (ex : Sp.map s ≫ t.hom ≫ a.b.chart.geom =
      Sp.map (eval₂RingHom (g.comp v.ρ) (g x)))
    (ey : Sp.map s ≫ Sp.map r.φ ≫ t.hom ≫ a.b.chart.geom =
      Sp.map (eval₂RingHom (g.comp v.ρ) (g x ^ p)))
    {D : J ⥤ LogFam (units (Sp U))} {z : DMap D a.F t} (hz : z.IsBC)
    {M : Matrix I I U}
    (hc :
      letI := drScalar D (scalars U)
      Columns (z.spec a.v)
        (fun j => v.o.frob r (a.good.bc hz) A i (z.spec a.v j)) M) :
    M.map s = (v.point k x hx).map g := by
  have hn : IsNilpotent (p : S) := by simpa using r.nil.map s
  have m := matches_power v.sq g (g x) (hx.map g).qval hn
  refine (a.b.diagonal_of_columns _ a.good a.frame (v.matched m)
    ?_ r s (MainPD.canon_ram_compatible ..) ex ey hz hc).trans ?_
  · rw [Polynomial.coe_eval₂RingHom, v.eval_d]
    exact hx.map g
  · exact Matrix.ext fun j l => (k.map_specialize (v.op j l) x hx g hn).symm

end View

lemma exists_pi (p : ℕ) [Fact p.Prime] : ∃ π : Integers p, π ^ 2 = p := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) (by decide : 0 < 2)
  refine ⟨⟨x, Arith.Local.mem_integers.mpr ?_⟩, Subtype.ext hx⟩
  by_contra! h
  have : 1 < ‖x ^ 2‖ := by rw [norm_pow]; exact one_lt_pow₀ h (by decide)
  rw [hx] at this
  exact (Arith.Local.norm_p_lt_one p ℂ_[p]).not_ge this.le

lemma dvd_zp (x : ℤ_[p]) : (p : ℤ_[p]) ∣ x - x ^ p := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
    ← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_pow, sub_eq_zero]
  exact DFunLike.congr_fun (Subsingleton.elim
    (RingHom.id (ZMod p)) (frob p (CharP.cast_eq_zero ..))) _

def View.ofZp (o : Op) (hp : 2 < p) (f : R →+* ℤ_[p])
    (hd : a.d = B.dOver R) : View B p a where
  o := o
  hp := hp
  π := (exists_pi p).choose
  sq := (exists_pi p).choose_spec
  ρ := (algebraMap _ _).comp f
  fixed r := by simpa using map_dvd (algebraMap _ (Integers p)) (dvd_zp (f r))
  d := hd

end OAI.NumberTheory.Transcendence.Deep.Crys
