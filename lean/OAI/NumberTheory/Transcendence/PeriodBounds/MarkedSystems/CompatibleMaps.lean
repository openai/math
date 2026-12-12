module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PeriodOperations
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# Compatible maps

First operations on maps. In particular, changing the marking
chosen to map bases.
Uses/adapts IteratedPeriods as throughout.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Groups Matrix

variable {p : ℕ} [Fact p.Prime] {H J : Hall}
  {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq k] [Fintype k]

local notation "ml" => GeneralLinearGroup.map

/-! ## Changing markings -/

lemma ArithmeticSystem.shift_symm (X : ArithmeticSystem p H n) (s t) (e) :
    X.shift t s e.symm = (X.shift s t e)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← X.shift_trans, shift_rfl])

-- Square with horizontal sides analytic continuation
lemma Hall.sail_dock {a b c d : H.Pt} (e : a = c) (h : b = d)
    (r : Path.Homotopic.Quotient a b) (s : Path.Homotopic.Quotient c d)
    (q : r ≍ s) :
    (H.sail r).trans (H.dock h) = (H.dock e).trans (H.sail s) := by
  subst c d
  rw [eq_of_heq q, H.dock_rfl, H.dock_rfl,
    Site.FPath.trans_refl, Site.FPath.refl_trans]

lemma ArithmeticSystem.shift_eq (X : ArithmeticSystem p H n)
    {T : Type*} [TopologicalSpace T] [PathConnectedSpace T]
    (s t : C(T, H.Mark)) (e : ∀ x, H.loc (s x) = H.loc (t x)) (x y : T) :
    X.shift (s x) (t x) (e x) = X.shift (s y) (t y) (e y) := by
  have inj : Function.Injective (GeneralLinearGroup.map (n := n) (algebraMap ℚ ℚ_[p])) :=
    Units.map_injective (Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective)
  apply inj
  let r : Path.Homotopic.Quotient x y := .mk (PathConnectedSpace.somePath x y)
  have h : (r.map s).map H.loc ≍ (r.map t).map H.loc := by
    have hm (u v : C(T,H.Pt)) (h : u = v) : r.map u ≍ r.map v := by subst v; rfl
    rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
    exact hm _ _ (ContinuousMap.ext e)
  have u := congrArg (X.tr (s x) (t y)) (Hall.sail_dock (e x) (e y) _ _ h)
  rwa [X.tr_trans (t := s y), X.tr_trans (t := t x),
    X.tr_sail, X.tr_sail, X.tr_dock, X.tr_dock, one_mul, mul_one, eq_comm] at u

lemma Hom.send_dock_square {x y : H.Pt} {a b c d : J.Pt}
    (f g : Hom H J) (h : f = g)
    (e : f.pt x = a) (e' : f.pt y = b) (k : g.pt x = c) (k' : g.pt y = d)
    (s : a = c) (t : b = d) (r : H.Route x y) :
    (J.dock s).trans (g.send k k' r) = (f.send e e' r).trans (J.dock t) := by
  subst g c d
  rw [J.dock_rfl, J.dock_rfl, Site.FPath.trans_refl, Site.FPath.refl_trans]

section
variable (f g : Pass H J) (e : f.toHom = g.toHom)

include e

lemma Pass.loc_slip (s) : J.loc (f.lift s) = J.loc (g.lift s) := by
  rw [loc_lift, loc_lift, e]

end

namespace ArithmeticSystem

variable (X : ArithmeticSystem p J n) (f g : Pass H J) (e : f.toHom = g.toHom)

def slipped : GL n ℚ := X.shift _ _ (f.loc_slip g e H.zero)

lemma slipped_eq (s) : X.slipped f g e = X.shift _ _ (f.loc_slip g e s) :=
  X.shift_eq f.lift g.lift (f.loc_slip g e) ..

lemma slipped_tr (s t r) :
    (X.pull g).tr s t r * ml (algebraMap ℚ ℚ_[p]) (X.slipped f g e) =
      ml (algebraMap ℚ ℚ_[p]) (X.slipped f g e) * (X.pull f).tr s t r := by
  have h : (J.dock (f.loc_slip g e s)).trans (g.sendLift s t r) =
      (f.sendLift s t r).trans (J.dock (f.loc_slip g e t)) :=
    Hom.send_dock_square _ _ e _ _ _ _ _ _ r
  have u := congrArg (X.tr (f.lift s) (g.lift t)) h
  rw [X.tr_trans (t := g.lift s), X.tr_trans (t := f.lift t),
    X.tr_dock, X.tr_dock, ← X.slipped_eq f g e, ← X.slipped_eq f g e] at u
  rw [pull_tr,pull_tr]
  exact u

end ArithmeticSystem

/-- The change of marking (rail version). -/
def HodgeSystem.slip (X : HodgeSystem p J n) (f g : Pass H J) (e : f.toHom = g.toHom) :
    (X.pull f).Map (X.pull g) where
  β := (X.slipped f g e).val
  ar s t r := congrArg Units.val (X.slipped_tr f g e s t r)
  morph s := by
    rw [X.slipped_eq f g e s]
    exact X.morph ..

/-- The change of marking (panel version). -/
def Panel.slip (X : Panel p J n) (f g : Pass H J) (e : f.toHom = g.toHom) :
    (X.pull f).Map (X.pull g) where
  toMap := X.toHodgeSystem.slip f g e
  dR := 1
  comm s := by
    change _ = (X.slipped f g e).val.map (algebraMap ℚ ℂ) * _
    rw [Matrix.map_one, Matrix.mul_one, X.slipped_eq f g e s] <;> try simp only [map_zero, map_one]
    exact congrArg Units.val (X.P_eq _ _ (f.loc_slip g e s))

lemma HodgeSystem.slip_β (X : HodgeSystem p J n) (f g : Pass H J) (e : f.toHom = g.toHom) (s) :
    (X.slip f g e).β = (X.shift _ _ (f.loc_slip g e s)).val :=
  congrArg Units.val (X.slipped_eq _ _ e s)

lemma Panel.slip_β (X : Panel p J n) (f g : Pass H J) (e : f.toHom = g.toHom) (s) :
    (X.slip f g e).β = (X.shift _ _ (f.loc_slip g e s)).val :=
  X.toHodgeSystem.slip_β _ _ e s

@[simp] lemma Panel.slip_dR (X : Panel p J n) (f g : Pass H J) (e : f.toHom = g.toHom) :
    (X.slip f g e).dR = 1 := rfl

/-! ## Basic operations -/

private lemma map_eye {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) :
    (1 : Matrix n n A).map f = 1 :=
  _root_.map_one f.mapMatrix

namespace HodgeSystem.Map

variable {X : HodgeSystem p H n} {Y : HodgeSystem p H m} {Z : HodgeSystem p H k}

def id (X : HodgeSystem p H n) : X.Map X where
  β := 1
  ar _ _ _ := by rw [map_eye, Matrix.mul_one, Matrix.one_mul]
  morph _ := isHom_of_intertwine _ (fun _ => by rw [map_eye, Matrix.one_mul, Matrix.mul_one])

def comp (g : Y.Map Z) (f : X.Map Y) : X.Map Z where
  β := g.β * f.β
  ar s t r := by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, g.ar, Matrix.mul_assoc, f.ar, Matrix.mul_assoc]
  morph s := isHom_of_intertwine _ (fun u => by
    rw [Matrix.map_mul, Matrix.mul_assoc, (f.morph s).comm,
      ← Matrix.mul_assoc, (g.morph s).comm, Matrix.mul_assoc])

@[simp] lemma id_β : (id X).β = 1 := rfl
@[simp] lemma comp_β (g : Y.Map Z) (f : X.Map Y) : (g.comp f).β = g.β * f.β := rfl

@[simp] lemma mono_id : (id X).Mono := by
  unfold Mono
  rw [id_β, show (1 : Matrix n n ℚ).mulVec = _root_.id by funext; simp]
  exact Function.injective_id

@[simp] lemma epi_id : (id X).Epi := by
  unfold Epi
  rw [id_β, show (1 : Matrix n n ℚ).mulVec = _root_.id by funext; simp]
  exact Function.surjective_id

variable {g : Y.Map Z} {f : X.Map Y}

lemma Mono.comp (hg : g.Mono) (hf : f.Mono) : (g.comp f).Mono := by
  have e : (g.comp f).β.mulVec = g.β.mulVec ∘ f.β.mulVec :=
    funext fun _ => (mulVec_mulVec ..).symm
  unfold Mono
  rw [e]; exact Function.Injective.comp hg hf

lemma Epi.comp (hg : g.Epi) (hf : f.Epi) : (g.comp f).Epi := by
  have e : (g.comp f).β.mulVec = g.β.mulVec ∘ f.β.mulVec :=
    funext fun _ => (mulVec_mulVec ..).symm
  unfold Epi
  rw [e]; exact Function.Surjective.comp hg hf

end HodgeSystem.Map

namespace Panel.Map

variable {X : Panel p H n} {Y : Panel p H m} {Z : Panel p H k}

def id (X : Panel p H n) : X.Map X where
  toMap := .id _
  dR := 1
  comm _ := by rw [map_eye, HodgeSystem.Map.id_β, map_eye, Matrix.mul_one, Matrix.one_mul]

def comp (g : Y.Map Z) (f : X.Map Y) : X.Map Z where
  toMap := g.toMap.comp f.toMap
  dR := g.dR * f.dR
  comm s := by
    rw [Matrix.map_mul, ← Matrix.mul_assoc, g.comm, Matrix.mul_assoc, f.comm,
      HodgeSystem.Map.comp_β, Matrix.map_mul, Matrix.mul_assoc]

@[simp] lemma id_β : (id X).β = 1 := rfl
@[simp] lemma id_dR : (id X).dR = 1 := rfl
@[simp] lemma comp_β (g : Y.Map Z) (f : X.Map Y) : (g.comp f).β = g.β * f.β := rfl
@[simp] lemma comp_dR (g : Y.Map Z) (f : X.Map Y) : (g.comp f).dR = g.dR * f.dR := rfl

@[simp] lemma mono_id : (id X).Mono := HodgeSystem.Map.mono_id
@[simp] lemma epi_id : (id X).Epi := HodgeSystem.Map.epi_id

variable {g : Y.Map Z} {f : X.Map Y}

lemma mono_comp (hg : g.Mono) (hf : f.Mono) : (g.comp f).Mono := hg.comp hf
lemma epi_comp (hg : g.Epi) (hf : f.Epi) : (g.comp f).Epi := hg.comp hf

end Panel.Map

namespace Panel

/-- One subquotient, supplied in all three realizations.
`X.SQ Y` means X is a subquotient of Y. -/
def SQ (X : Panel p H n) (Y : Panel p H m) : Prop :=
  ∃ (r : Type) (_ : DecidableEq r) (_ : Fintype r)
    (Z : Panel p H r) (i : Z.Map Y) (q : Z.Map X), i.Mono ∧ q.Epi

namespace SQ

variable {X : Panel p H n} {Y : Panel p H m} {Z : Panel p H k}

theorem mono (f : X.Map Y) (h : f.Mono) : X.SQ Y :=
  ⟨_, _, _, _, f, .id _, h, Map.epi_id⟩

theorem epi (f : Y.Map X) (h : f.Epi) : X.SQ Y :=
  ⟨_, _, _, _, .id _, f, Map.mono_id, h⟩

theorem refl (X : Panel p H n) : X.SQ X :=
  mono (.id _) Map.mono_id

theorem comp_mono (h : X.SQ Y) (f : Y.Map Z) (e : f.Mono) : X.SQ Z := by
  obtain ⟨r,d,t,W,i,q,hi,hq⟩ := h
  exact ⟨_, _, _, _, f.comp i, q, Map.mono_comp e hi, hq⟩

theorem comp_epi (h : Y.SQ Z) (f : Y.Map X) (e : f.Epi) : X.SQ Z := by
  obtain ⟨r,d,t,W,i,q,hi,hq⟩ := h
  exact ⟨_, _, _, _, i, f.comp q, hi, Map.epi_comp e hq⟩

theorem pull (h : X.SQ Y) (f : Pass J H) : (X.pull f).SQ (Y.pull f) := by
  obtain ⟨r,d,t,W,i,q,hi,hq⟩ := h
  exact ⟨_, _, _, _, i.pull f, q.pull f, hi, hq⟩

end SQ
end Panel

/-! ## Contraction of forms -/

section

open KaehlerDifferential
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

def impulse (x : A →+* B) (d : Derivation ℚ B B) : Ω[A⁄ℚ] →ₛₗ[x] B :=
  d.liftKaehlerDifferential.comp (forms x)

lemma impulse_D (x : A →+* B) (d : Derivation ℚ B B) (a : A) :
    impulse x d (D ℚ A a) = d (x a) := by
  simp [impulse, forms_D]

def Panel.matrix (X : Panel p H n) (x : H.A →+* B) (d : Derivation ℚ B B) : Matrix n n B :=
  X.conn.map (impulse x d)

end

/-! ## Packages for soundness and ranks -/

section

variable {X : Panel p H n} {Y : Panel p H m}

open Panel

/-- Constant rank, compatibility and splitting in algebraic frames. -/
structure Panel.Map.RankFacts (f : X.Map Y) : Prop where
  rank {L : Type} [Field L] (x : H.A →+* L) :
    (f.dR.map x).rank = f.β.rank
  splits : ∃ G : Matrix n m H.A, f.dR * G * f.dR = f.dR
  left (h : f.Mono) : ∃ G : Matrix n m H.A, G * f.dR = 1
  right (h : f.Epi) : ∃ G : Matrix n m H.A, f.dR * G = 1
  inj {L : Type} [Field L] (x : H.A →+* L) :
    f.Mono ↔ Function.Injective (f.dR.map x).mulVec
  surj {L : Type} [Field L] (x : H.A →+* L) :
    f.Epi ↔ Function.Surjective (f.dR.map x).mulVec
  ext (g : X.Map Y) : f.β = g.β → f = g
  ext_dR {L : Type} [Field L] (x : H.A →+* L) (g : X.Map Y) :
    f.dR.map x = g.dR.map x → f = g

class Clarity : Prop where
  facts : ∀ {p : ℕ} [Fact p.Prime] {H : Hall} {n m : Type}
    [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {X : Panel p H n} {Y : Panel p H m} (f : X.Map Y), f.RankFacts

namespace Panel.Map
variable [Clarity] {L : Type} [Field L] (f : X.Map Y)

lemma rankFacts : f.RankFacts := Clarity.facts _

lemma dR_inj (x : H.A →+* L) :
    f.Mono ↔ Function.Injective (f.dR.map x).mulVec := f.rankFacts.inj x

lemma dR_surj (x : H.A →+* L) :
    f.Epi ↔ Function.Surjective (f.dR.map x).mulVec := f.rankFacts.surj x

end Panel.Map

variable (X Y) in
structure Fusion : Prop where
  sum : X.Sound → Y.Sound → (X.sum Y).Sound
  tensor : X.Sound → Y.Sound → (X.tensor Y).Sound
  dual : X.Sound → X.dual.Sound
  mono (f : X.Map Y) : f.Mono → Y.Sound → X.Sound
  epi (f : X.Map Y) : f.Epi → X.Sound → Y.Sound

class HorizontalClosure : Prop where
  fusion : ∀ {p : ℕ} [Fact p.Prime] {H : Hall} {n m : Type}
    [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    (X : Panel p H n) (Y : Panel p H m), Fusion X Y
  powers : ∀ (p : ℕ) [Fact p.Prime] (H : Hall) (n : Type)
    [DecidableEq n] [Fintype n] (i), (Panel.powers p H n i).Sound

namespace Panel.Sound
variable [HorizontalClosure]

lemma sum : X.Sound → Y.Sound → (X.sum Y).Sound := (HorizontalClosure.fusion ..).sum

lemma tensor : X.Sound → Y.Sound → (X.tensor Y).Sound := (HorizontalClosure.fusion ..).tensor

lemma dual : X.Sound → X.dual.Sound := (HorizontalClosure.fusion X X).dual

lemma mono (f : X.Map Y) : f.Mono → Y.Sound → X.Sound := (HorizontalClosure.fusion ..).mono f

lemma epi (f : X.Map Y) : f.Epi → X.Sound → Y.Sound := (HorizontalClosure.fusion ..).epi f

variable (p H n)
lemma powers (i) : (Panel.powers p H n i).Sound := HorizontalClosure.powers ..

end Panel.Sound
end

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
