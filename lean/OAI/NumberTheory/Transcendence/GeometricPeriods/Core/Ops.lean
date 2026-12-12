module

public import OAI.NumberTheory.Transcendence.GeometricPeriods.Core.CompatibleSystems
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
import OAI.NumberTheory.Transcendence.Geo.Point.Rational

/-!
# Basic operations on folios

Build on and adapt MarkedSystems.PanelOps; see also credits and performance caveat
in Core.Folio; compare OAI.NumberTheory.Transcendence.PeriodSystems (e.g. PeriodSystems.FramedSystemOperations).
-/

noncomputable section

open Matrix AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.GeometricPeriods

open Groups PeriodBounds.MarkedSystems

@[expose] public section

variable {H J K : Hall}
variable {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq k] [Fintype k]

local notation "ml" => GeneralLinearGroup.map

namespace Folio

/-! ## Binary operations -/

section

variable (t : Tool n m k) (X : Folio H n) (Y : Folio H m)

def combine : Folio H k where
  fiber' i s := t.fiber (X.fiber' i s) (Y.fiber' i s)
  shift' i s z e := t.mul (X.shift' i s z e, Y.shift' i s z e)
  tr p _ {_ _} s z r := t.mul (X.tr p s z r, Y.tr p s z r)
  is_rail p _ i := ⟨t.rail (X.rail' p i) (Y.rail' p i), rfl, rfl, rfl⟩
  Page f R := ∃ P Q, X.Page f P ∧ Y.Page f Q ∧ R = fun i s => t.mul (P i s, Q i s)
  page_shift := by
    rintro J f _ ⟨P, Q, h, g, rfl⟩ i s z e
    rw [t.map, t.product, ← X.page_shift h i s z e, ← Y.page_shift g i s z e]

@[simp] theorem pull_combine (f : Course J H) :
    (X.combine t Y).pull f = (X.pull f).combine t (Y.pull f) := rfl

theorem tool_swap {R : Type} [CommRing R] (a a' : GL n R) (b b' : GL m R) :
    t.mul (a⁻¹ * a', b⁻¹ * b') =
      (t.mul (a, b))⁻¹ * t.mul (a', b') := by
  change t.mul ((a, b)⁻¹ * (a', b')) = _
  rw [map_mul, map_inv]

variable {X Y}

theorem Valid.combine [Tin] (h : X.Valid) (g : Y.Valid) : (X.combine t Y).Valid where
  tr_trans := by
    intro p _ i j l s z u a b
    dsimp [Folio.combine]
    rw [t.product, h.tr_trans, g.tr_trans]
  on_course := by
    rintro J K f _ ⟨P, Q, p, q, rfl⟩ d
    exact ⟨_, _, h.on_course p d, g.on_course q d, rfl⟩
  slide := by
    rintro J f f' _ ⟨P, Q, p, q, rfl⟩ e
    refine ⟨_, _, h.slide p e, g.slide q e, ?_⟩
    funext i s
    dsimp [Folio.slide, Folio.combine]
    rw [t.map, t.product]
  regular := by
    rintro J f _ _ ⟨P, Q, p, q, rfl⟩ ⟨P', Q', p', q', rfl⟩
    obtain ⟨A, hA⟩ := (h.regular p p').gl
    obtain ⟨B, hB⟩ := (g.regular q q').gl
    refine ⟨(t.mul (A, B)).val, fun i s => ?_⟩
    change (ml _ (t.mul (A, B))).val = _
    rw [t.map, hA, hB, tool_swap]
  local_chart f := by
    refine (h.local_chart f).bind ?_
    rintro K d ⟨P, p⟩
    refine (g.local_chart (f.comp d)).mono ?_
    rintro L u ⟨Q, q⟩
    exact ⟨_, _, _, h.on_course p u, q, rfl⟩

theorem Integral.combine (h : X.Integral) (g : Y.Integral) :
    (X.combine t Y).Integral := by
  intro p _ i j s z a
  obtain ⟨A, hA⟩ := h p _ _ a
  obtain ⟨B, hB⟩ := g p _ _ a
  refine ⟨t.mul (A, B), ?_⟩
  rw [t.map, hA, hB]; rfl

theorem Level.combine (h : X.Level) (g : Y.Level) :
    (X.combine t Y).Level := by
  intro i s a
  obtain ⟨A, hA, aA⟩ := h i s a
  obtain ⟨B, hB, aB⟩ := g i s a
  refine ⟨t.mul (A, B), ?_, ?_⟩
  · rw [t.map, hA, hB]; rfl
  · rw [t.map, aA, aB, Prod.mk_one_one, map_one]

theorem Framed.combine [Tin] {i : Side} {P Q} (h : X.Framed i P) (g : Y.Framed i Q) :
    (X.combine t Y).Framed i (fun s => t.mul (P s, Q s)) where
  change s z e := by
    dsimp [Folio.combine]
    rw [t.map, t.product, ← h.change, ← g.change]
  regular := by
    rintro J f _ ⟨P', Q', p, q, rfl⟩
    obtain ⟨A, hA⟩ := (h.regular p).gl
    obtain ⟨B, hB⟩ := (g.regular q).gl
    refine ⟨(t.mul (A, B)).val, fun s => ?_⟩
    change (ml _ (t.mul (A, B))).val = _
    rw [t.map, hA, hB, tool_swap]

end

section

variable (X : Folio H n) (Y : Folio H m)

def sum : Folio H (n ⊕ m) := X.combine Tool.sum Y

@[simp] theorem pull_sum (f : Course J H) :
    (X.sum Y).pull f = (X.pull f).sum (Y.pull f) := rfl

@[simp] theorem sum_fiber' (i : Side) (s) :
    (X.sum Y).fiber' i s = (X.fiber' i s).sum (Y.fiber' i s) := rfl
@[simp] theorem sum_fiber (s) :
    (X.sum Y).fiber s = (X.fiber s).sum (Y.fiber s) := rfl

@[simp] theorem sum_tr (p : ℕ) [Fact p.Prime] {i j : Side}
    (s : (turn H i).Mark) (t : (turn H j).Mark) (a) :
    (X.sum Y).tr p s t a = glSum (X.tr p s t a, Y.tr p s t a) := rfl

@[simp] theorem sum_shift' (i : Side) (s t e) :
    (X.sum Y).shift' i s t e = glSum (X.shift' i s t e, Y.shift' i s t e) := rfl
@[simp] theorem sum_shift (s t e) :
    (X.sum Y).shift s t e = glSum (X.shift s t e, Y.shift s t e) := rfl

@[simp] theorem sum_rail' (p : ℕ) [Fact p.Prime] (i : Side) :
    (X.sum Y).rail' p i = (X.rail' p i).sum (Y.rail' p i) := rfl
@[simp] theorem sum_rail (p : ℕ) [Fact p.Prime] :
    (X.sum Y).rail p = (X.rail p).sum (Y.rail p) := rfl

variable {X Y}

theorem sum_page_iff {f : Course J H} {R} :
    (X.sum Y).Page f R ↔
      ∃ P Q, X.Page f P ∧ Y.Page f Q ∧ R = fun i s => glSum (P i s, Q i s) :=
  Iff.rfl

theorem Page.sum {f : Course J H} {P Q} (h : X.Page f P) (g : Y.Page f Q) :
    (X.sum Y).Page f (fun i s => glSum (P i s, Q i s)) :=
  sum_page_iff.mpr ⟨_, _, h, g, rfl⟩

theorem Page.panel_sum {f : Course J H} {P Q} (h : X.Page f P) (g : Y.Page f Q)
    (p : ℕ) [Fact p.Prime] (i : Side) :
    (h.sum g).panel p i = (h.panel p i).sum (g.panel p i) := rfl

theorem Framed.sum [Tin] {i : Side} {P Q} (h : X.Framed i P) (g : Y.Framed i Q) :
    (X.sum Y).Framed i (fun s => glSum (P s, Q s)) :=
  h.combine Tool.sum g

theorem Valid.sum [Tin] (h : X.Valid) (g : Y.Valid) :
    (X.sum Y).Valid :=
  h.combine Tool.sum g

theorem Integral.sum (h : X.Integral) (g : Y.Integral) :
    (X.sum Y).Integral :=
  h.combine Tool.sum g

theorem Level.sum (h : X.Level) (g : Y.Level) :
    (X.sum Y).Level :=
  h.combine Tool.sum g

end

section

variable (X : Folio H n) (Y : Folio H m)

def tensor : Folio H (n × m) := X.combine Tool.tensor Y

@[simp] theorem pull_tensor (f : Course J H) :
    (X.tensor Y).pull f = (X.pull f).tensor (Y.pull f) := rfl

@[simp] theorem tensor_fiber' (i : Side) (s) :
    (X.tensor Y).fiber' i s = (X.fiber' i s).tens (Y.fiber' i s) := rfl
@[simp] theorem tensor_fiber (s) :
    (X.tensor Y).fiber s = (X.fiber s).tens (Y.fiber s) := rfl

@[simp] theorem tensor_tr (p : ℕ) [Fact p.Prime] {i j : Side}
    (s : (turn H i).Mark) (t : (turn H j).Mark) (a) :
    (X.tensor Y).tr p s t a = glTens (X.tr p s t a, Y.tr p s t a) := rfl

@[simp] theorem tensor_shift' (i : Side) (s t e) :
    (X.tensor Y).shift' i s t e = glTens (X.shift' i s t e, Y.shift' i s t e) := rfl
@[simp] theorem tensor_shift (s t e) :
    (X.tensor Y).shift s t e = glTens (X.shift s t e, Y.shift s t e) := rfl

@[simp] theorem tensor_rail' (p : ℕ) [Fact p.Prime] (i : Side) :
    (X.tensor Y).rail' p i = (X.rail' p i).tensor (Y.rail' p i) := rfl
@[simp] theorem tensor_rail (p : ℕ) [Fact p.Prime] :
    (X.tensor Y).rail p = (X.rail p).tensor (Y.rail p) := rfl

variable {X Y}

theorem tensor_page_iff {f : Course J H} {R} :
    (X.tensor Y).Page f R ↔
      ∃ P Q, X.Page f P ∧ Y.Page f Q ∧ R = fun i s => glTens (P i s, Q i s) :=
  Iff.rfl

theorem Page.tensor {f : Course J H} {P Q} (h : X.Page f P) (g : Y.Page f Q) :
    (X.tensor Y).Page f (fun i s => glTens (P i s, Q i s)) :=
  tensor_page_iff.mpr ⟨_, _, h, g, rfl⟩

theorem Page.panel_tensor {f : Course J H} {P Q} (h : X.Page f P) (g : Y.Page f Q)
    (p : ℕ) [Fact p.Prime] (i : Side) :
    (h.tensor g).panel p i = (h.panel p i).tensor (g.panel p i) := rfl

theorem Framed.tensor [Tin] {i : Side} {P Q} (h : X.Framed i P) (g : Y.Framed i Q) :
    (X.tensor Y).Framed i (fun s => glTens (P s, Q s)) :=
  h.combine Tool.tensor g

theorem Valid.tensor [Tin] (h : X.Valid) (g : Y.Valid) :
    (X.tensor Y).Valid :=
  h.combine Tool.tensor g

theorem Integral.tensor (h : X.Integral) (g : Y.Integral) :
    (X.tensor Y).Integral :=
  h.combine Tool.tensor g

theorem Level.tensor (h : X.Level) (g : Y.Level) :
    (X.tensor Y).Level :=
  h.combine Tool.tensor g

end

section

variable (X : Folio H n)

def dual : Folio H n := X.combine Tool.dual X

@[simp] theorem pull_dual (f : Course J H) :
    X.dual.pull f = (X.pull f).dual := rfl

@[simp] theorem dual_fiber' (i : Side) (s) :
    X.dual.fiber' i s = (X.fiber' i s).dual := rfl
@[simp] theorem dual_fiber (s) :
    X.dual.fiber s = (X.fiber s).dual := rfl

@[simp] theorem dual_tr (p : ℕ) [Fact p.Prime] {i j : Side}
    (s : (turn H i).Mark) (t : (turn H j).Mark) (a) :
    X.dual.tr p s t a = glDual (X.tr p s t a) := rfl

@[simp] theorem dual_shift' (i : Side) (s t e) :
    X.dual.shift' i s t e = glDual (X.shift' i s t e) := rfl
@[simp] theorem dual_shift (s t e) :
    X.dual.shift s t e = glDual (X.shift s t e) := rfl

@[simp] theorem dual_rail' (p : ℕ) [Fact p.Prime] (i : Side) :
    X.dual.rail' p i = (X.rail' p i).dual := rfl
@[simp] theorem dual_rail (p : ℕ) [Fact p.Prime] :
    X.dual.rail p = (X.rail p).dual := rfl

variable {X}

theorem dual_page_iff {f : Course J H} {R} :
    X.dual.Page f R ↔
      ∃ P, X.Page f P ∧ R = fun i s => glDual (P i s) :=
  ⟨by rintro ⟨P, Q, h, _, rfl⟩; exact ⟨_, h, rfl⟩,
    by rintro ⟨P, h, rfl⟩; exact ⟨_, _, h, h, rfl⟩⟩

theorem Page.dual {f : Course J H} {P} (h : X.Page f P) :
    X.dual.Page f (fun i s => glDual (P i s)) :=
  dual_page_iff.mpr ⟨_, h, rfl⟩

theorem Page.panel_dual {f : Course J H} {P} (h : X.Page f P)
    (p : ℕ) [Fact p.Prime] (i : Side) :
    h.dual.panel p i = (h.panel p i).dual := rfl

theorem Framed.dual [Tin] {i : Side} {P} (h : X.Framed i P) :
    X.dual.Framed i (fun s => glDual (P s)) :=
  h.combine Tool.dual h

theorem Valid.dual [Tin] (h : X.Valid) :
    X.dual.Valid :=
  h.combine Tool.dual h

theorem Integral.dual (h : X.Integral) :
    X.dual.Integral :=
  h.combine Tool.dual h

theorem Level.dual (h : X.Level) :
    X.dual.Level :=
  h.combine Tool.dual h

end

end Folio

/-! ## Tate -/

open OAI.NumberTheory.Transcendence.IteratedPeriods

variable {i j l : Side} (p : ℕ) [Fact p.Prime]

open Classical in
/-- Across embeddings too. Same convention as Hall.chi (fallback branch
never needed given backing). -/
def crossChi (H : Hall) (p : ℕ) [Fact p.Prime] {s : (turn H i).Mark} {t : (turn H j).Mark} :
    Hop H s t → ℤ_[p]ˣ :=
  if _ : OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory then OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.pullback p H.rational else fun _ => 1

-- Private helpers copied from PanelOps (there private)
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

theorem crossChi_push (f : Course J H) {s : (turn J i).Mark} {t : (turn J j).Mark}
    (a : Hop J s t) :
    crossChi H p (Hop.push f a) = crossChi J p a := by
  unfold crossChi
  split
  · exact up_send p f.spec ..
  · rfl

variable {s : (turn H i).Mark} {t : (turn H j).Mark} {u : (turn H l).Mark}

theorem crossChi_trans (a : Hop H s t) (b : Hop H t u) :
    crossChi H p (a.trans b) = crossChi H p b * crossChi H p a := by
  unfold crossChi
  split
  · exact OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.pullback_trans ..
  · simp

theorem crossChi_hop [r : OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.Theory] {σ : ℂ ≃+* ℂ}
    (h : Sees H σ.toRingHom s t) :
    crossChi H p h.hop = cyclotomicCharacter ℂ p σ := by
  rw [crossChi, dite_eq_left r]
  exact OAI.NumberTheory.Transcendence.PeriodSystems.TateCharacter.pullback_embeddingPath _ _ h.arrow _ rfl

namespace Folio

local notation "sc" => GeneralLinearGroup.scalar

def powers (H : Hall) (n : Type) [DecidableEq n] [Fintype n] (z : ℤ) : Folio H n where
  fiber' _ _ := MHS.step n (-z)
  shift' _ _ _ _ := 1
  tr p _ {_ _} _ _ a := scalarPadic n (crossChi H p a ^ z)
  is_rail p _ i := ⟨HodgeSystem.powers p (turn H i) n z, rfl, rfl, rfl⟩
  Page _ P := P = fun _ _ => sc n (tatePeriodUnit ^ (-z))
  page_shift := by
    rintro J f _ rfl
    simp

@[simp] abbrev tate (H : Hall) (z : ℤ) := powers H Unit z
@[simp] abbrev unit (H : Hall) := tate H 0
@[simp] abbrev zero (H : Hall) := powers H Empty 0

variable (z : ℤ)

@[simp] theorem powers_fiber' (s : (turn H i).Mark) :
    (powers H n z).fiber' i s = MHS.step n (-z) := rfl
@[simp] theorem powers_fiber (s : H.Mark) :
    (powers H n z).fiber s = MHS.step n (-z) := rfl

@[simp] theorem powers_tr (a : Hop H s t) :
    (powers H n z).tr p s t a = scalarPadic n (crossChi H p a ^ z) := rfl

@[simp] theorem powers_shift' (s t e) :
    (powers H n z).shift' i s t e = 1 := rfl
@[simp] theorem powers_shift (s t e) :
    (powers H n z).shift s t e = 1 := rfl

theorem powers_rail' :
    (powers H n z).rail' p i = HodgeSystem.powers p (turn H i) n z := rfl
theorem powers_rail :
    (powers H n z).rail p = HodgeSystem.powers p H n z := rfl

theorem powers_page_iff {f : Course J H} {P} :
    (powers H n z).Page f P ↔ P = fun _ _ => sc n (tatePeriodUnit ^ (-z)) :=
  Iff.rfl

@[simp] theorem pull_powers (f : Course J H) :
    (powers H n z).pull f = powers J n z := by
  apply Folio.ext
  · funext i s; simp
  · funext i s t e; simp
  · funext p _ i j s t a
    rw [pull_tr, powers_tr, powers_tr, crossChi_push]
  · rfl

theorem Page.panel_powers {z : ℤ} {f : Course J H} {P} (h : (powers H n z).Page f P)
    (p : ℕ) [Fact p.Prime] (i : Side) :
    h.panel p i = Panel.powers p (turn J i) n z := by
  apply Panel.ext
  · rw [Page.panel_toRail, pull_powers, powers_rail', Panel.powers_toRail]
  · rw [Page.panel_P, (powers_page_iff z).mp h]
    rfl

theorem integral_powers : (powers H n z).Integral :=
  fun p _ {_ _} _ _ a => ⟨sc n (crossChi H p a ^ z), rfl⟩

theorem valid_powers : (powers H n z).Valid where
  tr_trans _ _ {_ _ _} _ _ _ a b := by simp [crossChi_trans, mul_zpow]
  on_course := by
    simp only [powers_page_iff]
    rintro J K f _ rfl _
    rfl
  slide := by
    simp only [powers_page_iff]
    rintro J f g _ rfl _
    funext i s
    simp [slide]
  regular := by
    simp only [powers_page_iff]
    rintro J f _ _ rfl rfl
    refine ⟨1, ?_⟩
    simp [Matrix.map_one]
  local_chart _ := Locally.of_id ⟨_, rfl⟩

theorem framed_powers (i : Side) :
    (powers H n z).Framed i (fun _ => sc n (tatePeriodUnit ^ (-z))) :=
  (valid_powers z).framed_id rfl i

theorem level_powers_zero : (powers H n 0).Level := by
  intro i s a
  exact ⟨1, by simp, by simp⟩

theorem page_powers_zero {f : Course J H} :
    (powers H n 0).Page f (fun _ _ => 1) := by
  simp [powers_page_iff]

end Folio

/-- Tate has level. -/
def Harbor (H : Hall) : Prop := (Folio.tate H 1).Level

open Folio

theorem Harbor.pull (h : Harbor H) (f : Course J H) : Harbor J := by
  have : (powers H Unit 1).Level := h
  change (powers J Unit 1).Level
  simpa only [pull_powers] using this.pull f

theorem Harbor.level_tate (h : Harbor H) (z : ℤ) : (tate H z).Level := by
  intro i s a
  obtain ⟨A, hA, h1⟩ := h i s a
  refine ⟨A ^ z, ?_, ?_⟩
  · rw [map_zpow, hA]
    simp
  · rw [map_zpow, h1, one_zpow]

end

end OAI.NumberTheory.Transcendence.GeometricPeriods
