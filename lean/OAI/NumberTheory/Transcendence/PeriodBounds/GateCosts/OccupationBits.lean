module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.PairingEstimate
public import OAI.NumberTheory.Transcendence.Schanuel.ExteriorCost.Wedge
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Occupation bits

Finite exterior shears in *Arithmetic estimates* F.3.
Bit prisms, labeling inspired also by PeriodRelations ExteriorCost and Shear; credits there.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit ComplexGL Shear CAT Filter Topology
open scoped Alphabet unitInterval

namespace QuartOccupation

abbrev Rack (N : ℕ) (Q : Type) := Fin N → Q

variable {N : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

open MatrixApprox in
/-- Sitewise operation (the core of `spread`). -/
def sweep : Rack N (ComplexGL Q) →* ComplexGL (Rack N Q) :=
  MonoidHom.toHomUnits
    { toFun := fun g => piKronecker fun j => (g j).val
      map_one' := piKronecker_one
      map_mul' := fun _ _ => piKronecker_mul .. }

/-- ± signs. -/
def scribe (x : ExteriorCost.Bit) : ℂˣ := Units.mk0 (ExteriorCost.sign x) (ExteriorCost.sign_ne_zero _)

def bow : ComplexGL (Rack N Quart) :=
  diag fun x => scribe (ExteriorCost.cross (fun i => (x i).2) (fun i => (x i).1))

/-- Direction. -/
inductive Ray
| sun
| ice

def Ray.dest : Ray → Quart
| .sun => (1,0)
| .ice => (0,1)

def Ray.src : Ray → Quart
| .sun => (0,1)
| .ice => (1,0)

lemma Ray.ne (r : Ray) : r.dest ≠ r.src := by cases r <;> decide

/-- One pair of bits. -/
abbrev blade (r : Ray) := additive r.ne

def quartGate (r : Ray) (f : Rack N ℂ) : ComplexGL (Rack N Quart) :=
  bow⁻¹ * sweep (fun i => blade r (f i)) * bow

/-- Choose which hot bit. -/
inductive Wing
| left
| right

def Wing.weave : Wing → Bit × Bit ≃ Quart
| .left => Equiv.refl _
| .right => Equiv.prodComm ..

def Wing.bind (a : Wing) : (Quart × Bit) ≃ PairIndex where
  toFun x := (a.weave (x.1.1,x.2),x.1.2)
  invFun y := (((a.weave.symm y.1).1,y.2), (a.weave.symm y.1).2)
  left_inv := by intro x; cases a <;> rfl
  right_inv := by intro x; cases a <;> rfl

def Wing.pairIndexEquiv (a : Wing) : Rack N Quart × Rack N Bit ≃ Rack N PairIndex :=
  (Equiv.arrowProdEquivProdArrow ..).symm.trans
    (Equiv.arrowCongr (Equiv.refl _) a.bind)

/-- Sign to reorder the two hot mode lists
(chosen first, then the other) into pairs. -/
def Wing.shuffle (a : Wing) (x : Rack N Quart) : ExteriorCost.Bit :=
  let X : ExteriorCost.Col N := fun i => (a.weave.symm (x i)).1
  let Y : ExteriorCost.Col N := fun i => (a.weave.symm (x i)).2
  ExteriorCost.cross X Y + match a with
  | .left => 0
  | .right => ∑ i, X i * Y i

def Wing.blow (a : Wing) : ComplexGL (Rack N PairIndex) :=
  diag fun x => scribe (a.shuffle (fun i => (x i).1))

def pairedQuartGate (a : Wing) (r : Ray) (f : Rack N ℂ) : ComplexGL (Rack N PairIndex) :=
  a.blow⁻¹ * wire a.pairIndexEquiv ((quartGate r f).kronecker 1) * a.blow

open Module

variable {ι : Type}

abbrev Modes (N : ℕ) (ι : Type) := Fin N × ι
abbrev Beam (N : ℕ) (ι : Type) := Modes N ι → ℂ

/-- Occupation vector from two lists of modes, first `c` cold, then `s` hot. -/
def socket {M : Type} [AddCommGroup M] [Module ℂ M]
    (c s : Rack N M) (x : Rack N Quart) : ExteriorAlgebra ℂ M :=
  (List.ofFn fun i => ExteriorAlgebra.ι ℂ (c i) ^ (x i).2.val).prod *
  (List.ofFn fun i => ExteriorAlgebra.ι ℂ (s i) ^ (x i).1.val).prod

abbrev Air := Option Wing

instance : DecidableEq Wing := fun a b => by
  cases a <;> cases b <;> first | exact .isTrue rfl | exact .isFalse (by simp)
instance : Fintype Wing := ⟨{.left,.right},by intro a; cases a <;> simp⟩

def staff [DecidableEq ι] (j : ι) (i : Fin N) : Beam N ι :=
  Pi.single (i,j) 1

def socketThree (x : Rack N PairIndex) : ExteriorAlgebra ℂ (Beam N Air) :=
  (List.ofFn fun i => ExteriorAlgebra.ι ℂ (staff none i) ^ (x i).2.val).prod *
  (List.ofFn fun i =>
    ExteriorAlgebra.ι ℂ (staff (some .left) i) ^ (x i).1.1.val *
    ExteriorAlgebra.ι ℂ (staff (some .right) i) ^ (x i).1.2.val).prod

def Wing.other : Wing → Wing
| .left => .right
| .right => .left

def finalBits (a : Wing) (x : Rack N Bit) : ExteriorAlgebra ℂ (Beam N Air) :=
  (List.ofFn fun i => ExteriorAlgebra.ι ℂ (staff (some a.other) i) ^ (x i).val).prod

def Ray.target (c h : ι) : Ray → ι
| .sun => h
| .ice => c

def Ray.source (c h : ι) : Ray → ι
| .sun => c
| .ice => h

def stroke [DecidableEq ι] (dst src : ι) (f : Rack N ℂ) : Beam N ι →ₗ[ℂ] Beam N ι where
  toFun v p := v p + if p.2 = dst then f p.1 * v (p.1,src) else 0
  map_add' := by intros; ext; simp only [Pi.add_apply]; split <;> ring
  map_smul' := by intros; ext; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split <;> ring

abbrev pairStroke (r : Ray) (f : Rack N ℂ) :=
  stroke (r.target false true) (r.source false true) f

abbrev sideStroke (a : Wing) (r : Ray) (f : Rack N ℂ) :=
  stroke (r.target none (some a)) (r.source none (some a)) f

abbrev topStroke :=
  stroke (N := N) (ι := Air) (some .left) (some .right)

def coldMode (q : Rack N ℂ) : Beam N Air →ₗ[ℂ] Beam N Air where
  toFun v p := (if p.2 = none then q p.1 else 1) * v p
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_left_comm]

def vane (z : ℂ) : ComplexGL PairIndex := (blade .sun z).kronecker 1

/-- Final basis permutations on hot bits. -/
abbrev cap (e : Equiv.Perm Quart) : ComplexGL PairIndex := (perm e).kronecker 1

def flag (θ : Rack N ℝ) := sweep (fun i => backTick 0 (θ i))

def upper (f : Rack N ℂ) := sweep (fun i => vane (f i))

def turn {G : Type} [Group G] (a b : G) := a * b * a⁻¹

def gust {G : Type} [Group G] (a b : G) := turn a b * b⁻¹

def occupationGate (g : ℂ) (θ : Rack N ℝ) : ComplexGL (Rack N PairIndex) :=
  gust (turn (flag θ) (pairedQuartGate .left .sun (fun _ => g)))
    (pairedQuartGate .right .ice (fun _ => g))

abbrev rot0 (t : ℝ) := (tick 0 t 0 : ℂ)

def flies {γ : Type} [Fintype γ] [DecidableEq γ]
    (b : Basis γ ℂ (ExteriorAlgebra ℂ (Beam N ι))) (p : ComplexGL γ)
    (f : Beam N ι →ₗ[ℂ] Beam N ι) : Prop :=
  ∀ y, ExteriorAlgebra.map f (b y) = ∑ x, p.val x y • b x

structure Flight (N : ℕ) : Prop where
  duo : ∃ b : Basis (Rack N Quart) ℂ (ExteriorAlgebra ℂ (Beam N Bool)),
    (∀ x, b x = socket (staff false) (staff true) x) ∧
    (∀ r f, flies b (quartGate r f) (pairStroke r f))
  trio : ∃ b : Basis (Rack N PairIndex) ℂ (ExteriorAlgebra ℂ (Beam N Air)),
    (∀ x, b x = socketThree x) ∧
    (∀ a r f, flies b (pairedQuartGate a r f) (sideStroke a r f)) ∧
    (∀ f, flies b (upper f) (topStroke f)) ∧
    (∀ θ y, (∏ i, rot0 (θ i)) •
      ExteriorAlgebra.map (coldMode (fun i => (rot (θ i))⁻¹)) (b y)
      = ∑ x, (flag θ).val x y • b x)
  shuffle (a : Wing) (x : Rack N Quart) (y : Rack N Bit) :
    let z := a.pairIndexEquiv (x,y)
    socket (staff none) (staff (some a)) x * finalBits a y =
      ExteriorCost.sign (a.shuffle (fun i => (z i).1)) • socketThree z
  twist (a : Wing) (f : Rack N ℂ) (θ : Rack N ℝ) :
    turn (flag θ) (pairedQuartGate a .sun f) = pairedQuartGate a .sun (fun i => rot (θ i) * f i)
  wind (g : ℂ) (θ : Rack N ℝ) :
    occupationGate g θ = upper (fun i => rot (θ i) * g ^ 2)
  add (f g : Rack N ℂ) :
    upper f * upper g = upper (f+g)

def hit (i j y : Bit) (e : Equiv.Perm Quart) : Prop :=
  e Ray.sun.dest = (i,y) ∧ e Ray.sun.src = (j,y)

structure OccupationLaws : Prop where
  flight (N : ℕ) : Flight N
  cap_pair {i j : Bit} (h : i ≠ j) :
    ∃ e d, hit i j 0 e ∧ hit i j 1 d ∧
    ∀ z, turn (cap e) (vane z) * turn (cap d) (vane z) = aim (additive h z)

end QuartOccupation

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
