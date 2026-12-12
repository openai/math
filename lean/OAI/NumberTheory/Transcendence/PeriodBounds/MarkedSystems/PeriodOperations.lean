module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodSystem
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Closed
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
public import OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
import OAI.NumberTheory.Transcendence.Geo.Point.Rational

/-!
# Sums, tensors, duals, Tate systems

Uses/adapts in particular the constructions in PeriodSystems
(paths and markings). Uses the Tate character of IteratedPeriods.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Groups Matrix

variable {p : ℕ} [Fact p.Prime] {H J : Hall}

local notation "ml" => GeneralLinearGroup.map

variable {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    [DecidableEq k] [Fintype k]

lemma HodgeSystem.equivariance (X : HodgeSystem p H n) (s t e) (u : HT) :
    ml (algebraMap ℚ ℂ) (X.shift s t e) * (X.fiber s).action u =
      (X.fiber t).action u * ml (algebraMap ℚ ℂ) (X.shift s t e) :=
  Units.ext ((X.morph s t e).comm u)

lemma isHom_of_intertwine {M : MHS n} {N : MHS m} (β : Matrix m n ℚ)
    (h : ∀ u, β.map (algebraMap ℚ ℂ) * (M.action u).val =
      (N.action u).val * β.map (algebraMap ℚ ℂ)) :
    M.IsHom N (β.map (algebraMap ℚ ℂ)) :=
  MHS.isHom_iff.mpr ⟨isRationalPoint_matrix_iff_range.mpr ⟨_, rfl⟩, h⟩

lemma isHom_of_equivariance {M N : MHS n} (g : GL n ℚ)
    (h : ∀ u, ml (algebraMap ℚ ℂ) g * M.action u = N.action u * ml (algebraMap ℚ ℂ) g) :
    M.IsHom N (g.val.map (algebraMap ℚ ℂ)) :=
  isHom_of_intertwine _ (fun u => congrArg Units.val (h u))

variable (n m k) in
/-- Template for binary operations on panels. -/
structure Tool : Type 1 where
  mul {R : Type} [CommRing R] : GL n R × GL m R →* GL k R
  fiber : MHS n → MHS m → MHS k
  map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x y) :
    ml f (mul (x, y)) = mul (ml f x, ml f y)
  cont (p : ℕ) [Fact p.Prime] : Continuous (mul (R := ℚ_[p]))
  action (X Y u) : (fiber X Y).action u = mul (X.action u, Y.action u)
  weight {X Y X' Y'} : X.W = X'.W → Y.W = Y'.W → (fiber X Y).W = (fiber X' Y').W

namespace Tool

variable (t : Tool n m k)

lemma product {R : Type} [CommRing R] (a c : GL n R) (b d : GL m R) :
    t.mul (a, b) * t.mul (c, d) = t.mul (a * c, b * d) :=
  (map_mul ..).symm

def rod (X : ArithmeticSystem p H n) (Y : ArithmeticSystem p H m) : ArithmeticSystem p H k where
  tr s z r := t.mul (X.tr s z r, Y.tr s z r)
  shift s z e := t.mul (X.shift s z e, Y.shift s z e)
  continuous_tr s z := (t.cont p).comp ((X.continuous_tr s z).prodMk (Y.continuous_tr ..))
  tr_trans _ _ _ _ _ := by rw [X.tr_trans, Y.tr_trans, product]
  tr_sail _ _ _ := by rw [X.tr_sail, Y.tr_sail, Prod.mk_one_one, map_one]
  tr_dock _ _ _ := by rw [X.tr_dock, Y.tr_dock, t.map]

def rail (X : HodgeSystem p H n) (Y : HodgeSystem p H m) : HodgeSystem p H k where
  toArithmeticSystem := t.rod X.toArithmeticSystem Y.toArithmeticSystem
  fiber s := t.fiber (X.fiber s) (Y.fiber s)
  weight s z := t.weight (X.weight s z) (Y.weight s z)
  morph s z e := by
    apply isHom_of_equivariance (t.mul (X.shift s z e, Y.shift s z e))
    intro u
    rw [t.map, t.action, t.action, product, product, X.equivariance, Y.equivariance]

def panel (X : Panel p H n) (Y : Panel p H m) : Panel p H k where
  toHodgeSystem := t.rail X.toHodgeSystem Y.toHodgeSystem
  P s := t.mul (X.P s, Y.P s)
  P_eq s z e := by
    change _ = ml _ (t.mul (X.shift s z e, Y.shift s z e)) * _
    rw [t.map, product, ← X.P_eq, ← Y.P_eq]

lemma pull_rod (X : ArithmeticSystem p H n) (Y : ArithmeticSystem p H m) (f : Pass J H) :
    (t.rod X Y).pull f = t.rod (X.pull f) (Y.pull f) := rfl

lemma pull_rail (X : HodgeSystem p H n) (Y : HodgeSystem p H m) (f : Pass J H) :
    (t.rail X Y).pull f = t.rail (X.pull f) (Y.pull f) := rfl

lemma pull_panel (X : Panel p H n) (Y : Panel p H m) (f : Pass J H) :
    (t.panel X Y).pull f = t.panel (X.pull f) (Y.pull f) := rfl

lemma integral {X : ArithmeticSystem p H n} {Y : ArithmeticSystem p H m} (hx : X.Integral) (hy : Y.Integral) :
    (t.rod X Y).Integral := by
  intro s z r
  obtain ⟨g,e⟩ := hx s z r
  obtain ⟨h,d⟩ := hy s z r
  refine ⟨t.mul (g,h), ?_⟩
  rw [t.map,e,d]; rfl

lemma betti {X : ArithmeticSystem p H n} {Y : ArithmeticSystem p H m}
    (hx : X.BettiIntegral) (hy : Y.BettiIntegral) :
    (t.rod X Y).BettiIntegral := by
  intro s z r
  obtain ⟨g,e⟩ := hx s z r
  obtain ⟨h,d⟩ := hy s z r
  refine ⟨t.mul (g,h), ?_⟩
  rw [t.map,e,d]; rfl

def sum : Tool n m (n ⊕ m) where
  mul := glSum
  fiber := MHS.sum
  map := map_glSum
  cont _ := continuous_glSum
  action := MHS.sum_action
  weight hx hy := by dsimp [MHS.sum]; rw [hx,hy]

def tensor : Tool n m (n × m) where
  mul := glTens
  fiber := MHS.tens
  map := map_glTens
  cont _ := continuous_glTens
  action := MHS.tens_action
  weight hx hy := by dsimp [MHS.tens]; rw [hx,hy]

def dual : Tool n n n where
  mul := glDual.comp (MonoidHom.fst ..)
  fiber X _ := X.dual
  map f x _ := map_glDual f x
  cont _ := continuous_glDual.comp continuous_fst
  action X _ := X.dual_action
  weight hx _ := by dsimp [MHS.dual]; rw [hx]

end Tool

namespace ArithmeticSystem

variable (X : ArithmeticSystem p H n) (Y : ArithmeticSystem p H m)

def sum : ArithmeticSystem p H (n ⊕ m) := Tool.sum.rod X Y

@[simp] lemma sum_tr (s t r) : (X.sum Y).tr s t r = glSum (X.tr s t r, Y.tr s t r) := rfl

@[simp] lemma sum_shift (s t e) :
    (X.sum Y).shift s t e = glSum (X.shift s t e, Y.shift s t e) := rfl

@[simp] lemma pull_sum (f : Pass J H) : (X.sum Y).pull f = (X.pull f).sum (Y.pull f) := rfl

def tensor : ArithmeticSystem p H (n × m) := Tool.tensor.rod X Y

@[simp] lemma tensor_tr (s t r) : (X.tensor Y).tr s t r = glTens (X.tr s t r, Y.tr s t r) := rfl

@[simp] lemma tensor_shift (s t e) :
    (X.tensor Y).shift s t e = glTens (X.shift s t e, Y.shift s t e) := rfl

@[simp] lemma pull_tensor (f : Pass J H) : (X.tensor Y).pull f = (X.pull f).tensor (Y.pull f) := rfl

def dual : ArithmeticSystem p H n := Tool.dual.rod X X

@[simp] lemma dual_tr (s t r) : (X.dual).tr s t r = glDual (X.tr s t r) := rfl

@[simp] lemma dual_shift (s t e) : (X.dual).shift s t e = glDual (X.shift s t e) := rfl

@[simp] lemma pull_dual (f : Pass J H) : (X.dual).pull f = (X.pull f).dual := rfl

end ArithmeticSystem

namespace HodgeSystem

variable (X : HodgeSystem p H n) (Y : HodgeSystem p H m)

def sum : HodgeSystem p H (n ⊕ m) := Tool.sum.rail X Y

@[simp] lemma sum_toRod : (X.sum Y).toArithmeticSystem = X.toArithmeticSystem.sum Y.toArithmeticSystem := rfl

@[simp] lemma sum_fiber (s) : (X.sum Y).fiber s = (X.fiber s).sum (Y.fiber s) := rfl

@[simp] lemma pull_sum (f : Pass J H) : (X.sum Y).pull f = (X.pull f).sum (Y.pull f) := rfl

def tensor : HodgeSystem p H (n × m) := Tool.tensor.rail X Y

@[simp] lemma tensor_toArithmeticSystem : (X.tensor Y).toArithmeticSystem = X.toArithmeticSystem.tensor Y.toArithmeticSystem := rfl

@[simp] lemma tensor_fiber (s) : (X.tensor Y).fiber s = (X.fiber s).tens (Y.fiber s) := rfl

@[simp] lemma pull_tensor (f : Pass J H) : (X.tensor Y).pull f = (X.pull f).tensor (Y.pull f) := rfl

def dual : HodgeSystem p H n := Tool.dual.rail X X

@[simp] lemma dual_toArithmeticSystem : (X.dual).toArithmeticSystem = X.toArithmeticSystem.dual := rfl

@[simp] lemma dual_fiber (s) : (X.dual).fiber s = (X.fiber s).dual := rfl

@[simp] lemma pull_dual (f : Pass J H) : (X.dual).pull f = (X.pull f).dual := rfl

end HodgeSystem

namespace Panel

variable (X : Panel p H n) (Y : Panel p H m)

def sum : Panel p H (n ⊕ m) := Tool.sum.panel X Y

@[simp] lemma sum_toRail : (X.sum Y).toHodgeSystem = X.toHodgeSystem.sum Y.toHodgeSystem := rfl

@[simp] lemma sum_P (s) : (X.sum Y).P s = glSum (X.P s, Y.P s) := rfl

@[simp] lemma pull_sum (f : Pass J H) : (X.sum Y).pull f = (X.pull f).sum (Y.pull f) := rfl

def tensor : Panel p H (n × m) := Tool.tensor.panel X Y

@[simp] lemma tensor_toRail : (X.tensor Y).toHodgeSystem = X.toHodgeSystem.tensor Y.toHodgeSystem := rfl

@[simp] lemma tensor_P (s) : (X.tensor Y).P s = glTens (X.P s, Y.P s) := rfl

@[simp] lemma pull_tensor (f : Pass J H) : (X.tensor Y).pull f = (X.pull f).tensor (Y.pull f) := rfl

def dual : Panel p H n := Tool.dual.panel X X

@[simp] lemma dual_toRail : (X.dual).toHodgeSystem = X.toHodgeSystem.dual := rfl

@[simp] lemma dual_P (s) : (X.dual).P s = glDual (X.P s) := rfl

@[simp] lemma pull_dual (f : Pass J H) : (X.dual).pull f = (X.pull f).dual := rfl

end Panel

/-! ## Tate systems -/

open AlgebraicGeometry OAI.NumberTheory.Transcendence.IteratedPeriods

-- Port with minor changes from the operations on paths in period systems (smaller imports)
section

open CategoryTheory OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter

private lemma chi_congr {x y x' y' : RationalPoint} {w : Curves.Paths.ComplexEtalePath x y} {w' : Curves.Paths.ComplexEtalePath x' y'}
    (e : w ≍ w') : character p w = character p w' := by
  obtain rfl : x = x' := Subsingleton.elim ..
  obtain rfl : y = y' := Subsingleton.elim ..
  rw [eq_of_heq e]

private lemma up_send {X Y : Scheme.{0}} (f : X ⟶ Y)
    (g : Y ⟶ Sp ℚ) (h : X ⟶ Sp ℚ) {x y : X.pt ℂ}
    {a b : Y.pt ℂ} (e : f.pt x = a) (d : f.pt y = b) (w : Curves.Paths.ComplexEtalePath x y) :
    pullback p g (OAI.NumberTheory.Transcendence.Curves.Paths.mapEtalePath f e d w) = pullback p h w := by
  subst a b
  obtain rfl : h = f ≫ g := Subsingleton.elim ..
  apply chi_congr
  change (EtSite.map g).sendPath ((EtSite.map f).sendPath w) ≍ _
  rw [← Geom.sendPath_comp]
  exact Geom.sendPath_heq (EtSite.map_comp f g).symm w

end

attribute [local instance] etaleAnFacts

namespace Hall

open CategoryTheory Classical

def rational (H : Hall) : Sp H.A ⟶ Sp ℚ := Sp.map (algebraMap ℚ H.A)

/-- Cyclotomic character via the map to Spec ℚ. The fallback (if
no OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory) is not needed with backing and just keeps the syntax
in a smaller cone. -/
def chi (H : Hall) (p : ℕ) [Fact p.Prime] {x y : H.Pt} :
    H.Route x y → ℤ_[p]ˣ :=
  if _ : OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory then OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.pullback p H.rational else fun _ => 1

variable (p H) {x y : H.Pt}

lemma chi_cont : Continuous (H.chi p (x := x) (y := y)) := by
  unfold chi
  split
  · exact OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.continuous_pullback ..
  · exact continuous_const

lemma chi_trans {z : H.Pt} (r : H.Route x y) (s : H.Route y z) :
    H.chi p (r.trans s) = H.chi p s * H.chi p r := by
  unfold chi
  split
  · exact OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.pullback_trans ..
  · simp

lemma chi_sail (g : Path.Homotopic.Quotient x y) : H.chi p (H.sail g) = 1 := by
  unfold chi
  split
  · exact OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.pullback_analyticPath ..
  · rfl

lemma chi_dock (e : x = y) : H.chi p (H.dock e) = 1 := by
  cases e
  rw [dock_rfl, ← sail_refl, chi_sail]

lemma chi_via [h : OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory] (σ : ℂ ≃+* ℂ) (e : ∀ a, σ (x a) = y a) :
    H.chi p (H.via σ.toRingHom e) = cyclotomicCharacter ℂ p σ := by
  rw [chi, dite_eq_left h]
  exact OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.pullback_embeddingPath _ _ (H.carrier σ.toRingHom e) _ rfl

end Hall

lemma Hom.chi_send (f : Hom H J) {x y : H.Pt} {a b}
    (e : f.pt x = a) (d : f.pt y = b) (r : H.Route x y) :
    J.chi p (f.send e d r) = H.chi p r := by
  unfold Hall.chi
  split
  · exact up_send f.spec ..
  · rfl

lemma Pass.chi_sendLift (f : Pass H J) (s t) (r : H.Route (H.loc s) (H.loc t)) :
    J.chi p (f.sendLift s t r) = H.chi p r :=
  f.chi_send ..

local notation "sc" => GeneralLinearGroup.scalar

-- cf OAI.NumberTheory.Transcendence.PeriodRelations.ZetaDeterminant.Lat.Det
lemma scalar_val {R : Type} [CommRing R] (x : Rˣ) : (sc n x).val = x.val • 1 := by
  change (scalar n) x.val = _
  ext; simp [one_apply, diagonal_apply]

/-- Scalar matrix, after including the p-adic integers in the field. -/
def scalarPadic (n : Type) [DecidableEq n] [Fintype n] : ℤ_[p]ˣ →* GL n ℚ_[p] :=
  (ml (algebraMap ℤ_[p] ℚ_[p])).comp (sc n)

lemma continuous_scalarPadic : Continuous (scalarPadic (p := p) n) := by
  let f := ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix).comp (scalar n)
  have : Continuous f := (continuous_pi fun _ => continuous_id).matrix_diagonal.matrix_map
    (show Continuous (algebraMap ℤ_[p] ℚ_[p]) from continuous_subtype_val)
  exact this.units_map f.toMonoidHom

section

variable (p H n)

def ArithmeticSystem.powers (i : ℤ) : ArithmeticSystem p H n where
  tr _ _ r := scalarPadic n (H.chi p r ^ i)
  shift _ _ _ := 1
  continuous_tr _ _ := continuous_scalarPadic.comp ((H.chi_cont p).zpow i)
  tr_trans _ _ _ _ _ := by rw [Hall.chi_trans, mul_zpow, map_mul]
  tr_sail _ _ _ := by rw [Hall.chi_sail, one_zpow, map_one]
  tr_dock _ _ _ := by rw [Hall.chi_dock, one_zpow, map_one, map_one]

def HodgeSystem.powers (i : ℤ) : HodgeSystem p H n where
  toArithmeticSystem := .powers p H n i
  fiber _ := MHS.step n (-i)
  weight _ _ := rfl
  morph _ _ _ := isHom_of_equivariance 1 (fun _ => by rw [map_one, mul_one, one_mul])

def Panel.powers (i : ℤ) : Panel p H n where
  toHodgeSystem := .powers p H n i
  P _ := sc n (tatePeriodUnit ^ (-i))
  P_eq _ _ _ := by change _ = ml _ 1 * _; rw [map_one,one_mul]

@[simp] abbrev ArithmeticSystem.tate (i : ℤ) := ArithmeticSystem.powers p H Unit i
@[simp] abbrev HodgeSystem.tate (i : ℤ) := HodgeSystem.powers p H Unit i
@[simp] abbrev Panel.tate (i : ℤ) := Panel.powers p H Unit i

@[simp] abbrev Panel.zero := Panel.powers p H Empty 0

end

variable {i : ℤ}
@[simp] lemma ArithmeticSystem.powers_tr (s t r) :
    (powers p H n i).tr s t r = scalarPadic n (H.chi p r ^ i) := rfl

@[simp] lemma ArithmeticSystem.powers_shift (s t e) :
    (powers p H n i).shift s t e = 1 := rfl

@[simp] lemma HodgeSystem.powers_toRod :
    (powers p H n i).toArithmeticSystem = ArithmeticSystem.powers p H n i := rfl

@[simp] lemma Panel.powers_toRail :
    (powers p H n i).toHodgeSystem = HodgeSystem.powers p H n i := rfl

@[simp] lemma HodgeSystem.powers_fiber (s) :
    (powers p H n i).fiber s = MHS.step n (-i) := rfl

@[simp] lemma Panel.powers_P (s) :
    (powers p H n i).P s = sc n (tatePeriodUnit ^ (-i)) := rfl

@[simp] lemma ArithmeticSystem.pull_powers (f : Pass J H) :
    (powers p H n i).pull f = powers p J n i := by
  apply ArithmeticSystem.ext
  · funext s t r
    rw [pull_tr, powers_tr, powers_tr, f.chi_sendLift]
  · funext s t e
    rw [pull_shift, powers_shift, powers_shift]

@[simp] lemma HodgeSystem.pull_powers (f : Pass J H) :
    (powers p H n i).pull f = powers p J n i := by
  apply HodgeSystem.ext
  · simp
  · funext; simp

@[simp] lemma Panel.pull_powers (f : Pass J H) :
    (powers p H n i).pull f = powers p J n i := by
  apply Panel.ext
  · simp
  · funext; simp

lemma ArithmeticSystem.powers_integral : (powers p H n i).Integral :=
  fun _ _ r => ⟨sc n (H.chi p r ^ i), rfl⟩

lemma ArithmeticSystem.powers_betti : (powers p H n i).BettiIntegral :=
  fun _ _ _ => ⟨1, by simp⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
