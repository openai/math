module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ArithmeticSystem
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs
public import OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticDisk

/-!
# Marked systems and their variations

Variants of the syntax in IteratedPeriods and PeriodSystems,
also entrywise period maps. For working with arithmetic
and compatible systems over one spread.

`ArithmeticSystem` → `HodgeSystem` (also with Hodge structures) →
`Panel` (also with period comparisons in frames).

`Sound` adds the filtered connection: the algebraic differential
system for the period matrix; the algebraic subbundles giving
the Hodge filtration; and Griffiths transversality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Groups Matrix KaehlerDifferential
open Filter
open scoped _root_.Topology

section

variable (p : ℕ) [Fact p.Prime] (H : Hall) (n : Type) [DecidableEq n] [Fintype n]

/-- Marked arithmetic local system plus mixed Hodge structures.
In particular, weight filtration is constant in the marking. -/
@[ext (flat := false)] structure HodgeSystem extends ArithmeticSystem p H n where
  fiber : H.Mark → MHS n
  weight (s t : H.Mark) : (fiber s).W = (fiber t).W
  morph (s t : H.Mark) (e : H.loc s = H.loc t) :
    (fiber s).IsHom (fiber t) ((shift s t e).val.map (algebraMap ℚ ℂ))

/-- Also with a single de Rham frame.
`P` goes **from** de Rham **to** Betti coordinates. -/
@[ext (flat := false)] structure Panel extends HodgeSystem p H n where
  P : H.Mark → GL n ℂ
  P_eq (s t : H.Mark) (e : H.loc s = H.loc t) :
    P t = GeneralLinearGroup.map (algebraMap ℚ ℂ) (shift s t e) * P s

end

variable {p : ℕ} [Fact p.Prime] {H J : Hall}
  {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

def Hall.eval (H : Hall) (s : H.Mark) : H.A →+* ℂ := (H.loc s).toRingHom

/-- Disk in a marking (as a germ). -/
structure Plot (H : Hall) where
  pt : ℂ → H.Mark
  cont : ContinuousAt pt 0
  hol (a) : AnalyticAt ℂ (fun z => H.eval (pt z) a) 0

def Plot.disk (g : Plot H) : OAI.NumberTheory.Transcendence.IteratedPeriods.AnalyticDisk ℚ H.A where
  point z := ⟨H.eval (g.pt z),
      DFunLike.congr_fun (Subsingleton.elim ((H.eval (g.pt z)).comp (algebraMap ℚ H.A)) (algebraMap ℚ ℂ))⟩
  analytic := g.hol

def Plot.hit (g : Plot H) : Ω[H.A⁄ℚ] →ₛₗ[H.eval (g.pt 0)] ℂ := g.disk.contractDifferential

lemma Plot.der (g : Plot H) (a) :
    HasDerivAt (fun z => H.eval (g.pt z) a) (g.hit (D ℚ H.A a)) 0 :=
  g.disk.hasDerivAt_contractDifferential a

/-- Griffiths transversality. Cf the transversality conditions for iterated periods. -/
def HodgeSystem.Griff (X : HodgeSystem p H n) : Prop :=
  ∀ (g : Plot H) (i : ℤ) (v : ℂ → n → ℂ) (v' : n → ℂ), HasDerivAt v v' 0 →
    (∀ᶠ z in 𝓝 0, v z ∈ (X.fiber (g.pt z)).F i) → v' ∈ (X.fiber (g.pt 0)).F (i - 1)

namespace Panel

variable (X : Panel p H n)

/-- `dP = P ω` -/
def Fits (ω : Matrix n n Ω[H.A⁄ℚ]) : Prop :=
  ∀ (g : Plot H) (i j : n),
    HasDerivAt (fun z => (X.P (g.pt z)).val i j)
      (((X.P (g.pt 0)).val * ω.map g.hit) i j) 0

/-- Algebraic subbundle realizing the filtration step. -/
structure Projector (i : ℤ) (f : Matrix n n H.A) : Prop where
  idem : IsIdempotentElem f
  flag (s : H.Mark) :
    (X.fiber s).F i = ((X.P s).val * f.map (H.eval s)).mulVecLin.range

structure Sound : Prop where
  cont : Continuous X.P
  fits : ∃ ω, X.Fits ω
  alg : ∀ i, ∃ f, X.Projector i f
  griff : X.Griff

def conn : Matrix n n Ω[H.A⁄ℚ] := Classical.epsilon X.Fits

lemma Sound.conn {X : Panel p H n} (h : X.Sound) : X.Fits X.conn :=
  Classical.epsilon_spec h.fits

end Panel

@[ext]
structure HodgeSystem.Map (X : HodgeSystem p H n) (Y : HodgeSystem p H m) where
  β : Matrix m n ℚ
  ar (s t r) :
    (Y.tr s t r).val * β.map (algebraMap ℚ ℚ_[p]) =
      β.map (algebraMap ℚ ℚ_[p]) * (X.tr s t r).val
  morph (s : H.Mark) : (X.fiber s).IsHom (Y.fiber s) (β.map (algebraMap ℚ ℂ))

namespace HodgeSystem.Map

variable {X : HodgeSystem p H n} {Y : HodgeSystem p H m}

def Mono (f : X.Map Y) : Prop := Function.Injective f.β.mulVec

def Epi (f : X.Map Y) : Prop := Function.Surjective f.β.mulVec

end HodgeSystem.Map

/-- Compatible map.
For sound systems this automatically respects connections. -/
@[ext]
structure Panel.Map (X : Panel p H n) (Y : Panel p H m)
    extends HodgeSystem.Map X.toHodgeSystem Y.toHodgeSystem where
  dR : Matrix m n H.A
  comm (s : H.Mark) :
    (Y.P s).val * dR.map (H.eval s) = β.map (algebraMap ℚ ℂ) * (X.P s).val

/-! ## Base change -/

variable {K : Hall}

namespace HodgeSystem

variable (X : HodgeSystem p J n)

def pull (f : Pass H J) : HodgeSystem p H n where
  toArithmeticSystem := X.toArithmeticSystem.pull f
  fiber s := X.fiber (f.lift s)
  weight _ _ := X.weight _ _
  morph _ _ _ := X.morph ..

@[simp] lemma pull_toArithmeticSystem (f : Pass H J) : (X.pull f).toArithmeticSystem = X.toArithmeticSystem.pull f := rfl
@[simp] lemma pull_fiber (f : Pass H J) (s) :
    (X.pull f).fiber s = X.fiber (f.lift s) := rfl

@[simp] lemma pull_id : X.pull (.id _) = X := by
  apply HodgeSystem.ext
  · exact X.toArithmeticSystem.pull_id
  · funext s
    rw [pull_fiber]; rfl

lemma pull_comp (g : Pass H J) (f : Pass K H) :
    X.pull (g.comp f) = (X.pull g).pull f := by
  apply HodgeSystem.ext
  · exact X.toArithmeticSystem.pull_comp _ _
  · funext s
    rw [pull_fiber, pull_fiber, pull_fiber]; rfl

namespace Map

variable {X} {Y : HodgeSystem p J m}

def pull (g : X.Map Y) (f : Pass H J) : (X.pull f).Map (Y.pull f) where
  β := g.β
  ar s t r := g.ar _ _ (f.sendLift s t r)
  morph s := g.morph (f.lift s)

@[simp] lemma pull_β (g : X.Map Y) (f : Pass H J) : (g.pull f).β = g.β := rfl
@[simp] lemma pull_mono (g : X.Map Y) (f : Pass H J) : (g.pull f).Mono ↔ g.Mono := Iff.rfl
@[simp] lemma pull_epi (g : X.Map Y) (f : Pass H J) : (g.pull f).Epi ↔ g.Epi := Iff.rfl

end Map
end HodgeSystem

namespace Pass

lemma eval_lift (f : Pass H J) (s) :
    J.eval (f.lift s) = (H.eval s).comp f.ψ := by
  rw [Hall.eval, f.loc_lift]; rfl

lemma eval_matrix (f : Pass H J) {i j : Type*} (M : Matrix i j J.A) (s) :
    (M.map f.ψ).map (H.eval s) = M.map (J.eval (f.lift s)) := by
  rw [f.eval_lift]; rfl

def plot (f : Pass H J) (g : Plot H) : Plot J where
  pt z := f.lift (g.pt z)
  cont := f.lift.continuous.continuousAt.comp g.cont
  hol a := by
    simp_rw [f.eval_lift]; exact g.hol _

end Pass

section

-- Port from OAI.NumberTheory.Transcendence.IteratedPeriods.Logs.Intrinsic.Peel, specialized to ℚ (smaller imports).
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

def forms (f : A →+* B) : Ω[A⁄ℚ] →ₛₗ[f] Ω[B⁄ℚ] := by
  letI := f.toAlgebra
  exact { KaehlerDifferential.map ℚ ℚ A B with
          map_smul' := fun a b => (map_smul (KaehlerDifferential.map ℚ ℚ A B) a b).trans
            (IsScalarTower.algebraMap_smul B a _).symm }

lemma forms_D (f : A →+* B) (a) :
    forms f (D ℚ A a) = D ℚ B (f a) := by
  let := f.toAlgebra
  exact map_D ℚ ℚ A B a

end

lemma Pass.hit (f : Pass H J) (g : Plot H) (u) :
    g.hit (forms f.ψ u) = (f.plot g).hit u := by
  let := f.ψ.toAlgebra
  exact g.disk.contractDifferential_map (δ := (f.plot g).disk) (fun a =>
    Eventually.of_forall fun z => DFunLike.congr_fun (f.eval_lift (g.pt z)) a) u

lemma HodgeSystem.Griff.pull {X : HodgeSystem p J n} (h : X.Griff) (f : Pass H J) : (X.pull f).Griff :=
  fun g => h (f.plot g)

namespace Panel

variable (X : Panel p J n)

def pull (f : Pass H J) : Panel p H n where
  toHodgeSystem := X.toHodgeSystem.pull f
  P s := X.P (f.lift s)
  P_eq _ _ e := X.P_eq _ _ (f.overlaps e)

@[simp] lemma pull_toRail (f : Pass H J) : (X.pull f).toHodgeSystem = X.toHodgeSystem.pull f := rfl
@[simp] lemma pull_P (f : Pass H J) (s) :
    (X.pull f).P s = X.P (f.lift s) := rfl

@[simp] lemma pull_id : X.pull (.id _) = X := by
  apply Panel.ext
  · exact X.toHodgeSystem.pull_id
  · funext s
    rw [pull_P]; rfl

lemma pull_comp (g : Pass H J) (f : Pass K H) :
    X.pull (g.comp f) = (X.pull g).pull f := by
  apply Panel.ext
  · exact X.toHodgeSystem.pull_comp _ _
  · funext s
    rw [pull_P, pull_P, pull_P]; rfl

variable {X}

lemma Fits.pull {ω} (h : X.Fits ω) (f : Pass H J) :
    (X.pull f).Fits (ω.map (forms f.ψ)) := by
  intro g i j
  have e : (ω.map (forms f.ψ)).map g.hit = ω.map (f.plot g).hit := by
    ext; exact f.hit g _
  rw [e]
  exact h (f.plot g) i j

lemma Projector.pull {i r} (h : X.Projector i r) (f : Pass H J) :
    (X.pull f).Projector i (r.map f.ψ) where
  idem := h.idem.map f.ψ.mapMatrix
  flag s := by
    rw [f.eval_matrix]
    exact h.flag (f.lift s)

lemma Sound.pull (h : X.Sound) (f : Pass H J) : (X.pull f).Sound where
  cont := h.cont.comp f.lift.continuous
  fits := ⟨_, h.conn.pull _⟩
  alg i := (h.alg i).elim fun _ hr => ⟨_, hr.pull f⟩
  griff := h.griff.pull _

namespace Map

variable {Y : Panel p J m}

def pull (g : X.Map Y) (f : Pass H J) : (X.pull f).Map (Y.pull f) where
  toMap := g.toMap.pull f
  dR := g.dR.map f.ψ
  comm s := by
    rw [f.eval_matrix]; exact g.comm (f.lift s)

@[simp] lemma pull_β (g : X.Map Y) (f : Pass H J) : (g.pull f).β = g.β := rfl
@[simp] lemma pull_dR (g : X.Map Y) (f : Pass H J) :
    (g.pull f).dR = g.dR.map f.ψ := rfl
@[simp] lemma pull_mono (g : X.Map Y) (f : Pass H J) : (g.pull f).Mono ↔ g.Mono := Iff.rfl
@[simp] lemma pull_epi (g : X.Map Y) (f : Pass H J) : (g.pull f).Epi ↔ g.Epi := Iff.rfl

end Map
end Panel

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
