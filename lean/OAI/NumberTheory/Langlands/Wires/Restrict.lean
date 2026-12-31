module

public import OAI.NumberTheory.Langlands.Wires.MatMap
public import OAI.NumberTheory.Langlands.OfCategory
public import OAI.NumberTheory.Langlands.RawPP.Closed.PPClosed
public import OAI.NumberTheory.Langlands.AF.AFPair
public import OAI.NumberTheory.Langlands.QLinear.QLinear

/-!
# Restriction to a subsystem

In any environment of wires/windows, we may specify a subsystem by
its cuts at each width. To get a rich environment realizing it,
we require besides elementary coherence and projection properties:
1. each cut in the subsystem can be covered by a wire therein;
2. closure under the annihilator part of any quotient.
In (2), enough to have central depth scalar arrows belonging to the system,
or each cut given as kernel.

API: `W.Subsystem F`, `Placement`, theorem statement `RestrictionKit`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac

universe u

variable {N M C : Ac.{u}} [Abel C] [Measured C]

section
variable [Depths C]

/-- Subsystem via cuts at each width. -/
structure Subsystem (W : Wires M C) (F : AF N M) where
  allowed (d : ℝ) : ((F.seq (W.eval d)).pp.toRawPP).Closed

namespace Subsystem

variable {W : Wires M C} {F : AF N M} (s : W.Subsystem F) {X Y : N} {d : ℝ}

abbrev Mem (p : Sb (W.eval d (F X))) : Prop := (s.allowed d).mem (X := X) p

/-- Arrow membership. -/
def Arr (g : Mor (W.eval d (F X)) (W.eval d (F Y))) : Prop :=
  s.Mem ((F.seq (W.eval d)).graphSb (X := X) (Y := Y) g)

/-- Membership at all widths. -/
def Through (g : W.Mat (F X) (F Y)) : Prop := ∀ d, s.Arr (W.coeff g d)

def Compatible : Prop :=
  ∀ {d e : ℝ} (h : e ≤ d) {X : N} (p : Sb (W.eval e (F X))),
    s.Mem ((W.down h (F X)).pull p) ↔ s.Mem p

def Covers : Prop :=
  ∀ {X : N} {d} (p : Sb (W.eval d (F X))), s.Mem p →
    ∃ (Y : N) (g : Mor (W.eval d (F Y)) (W.eval d (F X))), s.Arr g ∧ g.range = p

def Embeds : Prop :=
  ∀ {X : N} {d} (p : Sb (W.eval d (F X))), s.Mem p →
    ∃ (Y : N) (g : Mor (W.eval d (F X)) (W.eval d (F Y))), s.Arr g ∧ g.ker = p

/-- Closed under taking annihilator on quotients. -/
def ContainsK : Prop :=
  ∀ {X : N} {d} (p : Sb (W.eval d (F X))), s.Mem p → ∀ t,
    s.Mem (p.proj.pull (Depths.K t p.quot))

structure Projects : Prop where
  has_rank (r : ℝ) (hr : 0 ≤ r) : ∃ X, W.rank (F X) = r
  mds_sub (X Y : N) (d : ℕ → ℝ) (p : ∀ i, Sb (W.eval (d i) (F X)))
      (h : ∀ i, s.Mem (p i)) :
    ∃ f : W.Mat (F X) (F Y), s.Through f ∧ ∀ i t,
      (len C).profile ((W.coeff f (d i)).push (p i)).obj t =
      min ((len C).profile (p i).obj t) (W.rank (F Y))
  mds_quot (X Y : N) (d : ℕ → ℝ) (p : ∀ i, Sb (W.eval (d i) (F Y)))
      (h : ∀ i, s.Mem (p i)) :
    ∃ f : W.Mat (F X) (F Y), s.Through f ∧ ∀ i t,
      (len C).profile (W.coeff f (d i) ≫ₐ (p i).proj).range.obj t =
      min ((len C).profile (p i).quot t) (W.rank (F X))

structure Enough : Prop where
  compat : s.Compatible
  covers : s.Covers
  containsK : s.ContainsK
  projects : s.Projects

/-- Environment with a prescribed rank. -/
structure Env (N : Ac.{u}) (r : N → ℝ) where
  D : Ac.{u}
  [abel : Abel D]
  [measured : Measured D]
  [depths : Depths D]
  wired : Wires N D
  ranked : wired.rank = r

attribute [instance] Env.abel Env.measured Env.depths

/-- Gives rank definitionally `r`. -/
@[instance_reducible]
def Env.wires {r} (E : Env N r) : Wires N E.D where
  rank := r
  len_eval a x := (E.wired.len_eval a x).trans
    (congrArg (fun l => max a 0 * l) (congrFun E.ranked x))
  __ := E.wired

/-- A rich environment realizing the subsystem. -/
structure Placement (s : W.Subsystem F) (r : N → ℝ) extends Env N r where
  [rich : toEnv.wires.Rich]
  mm : toEnv.wires.MatMap W F
  extn : mm.Extension
  scales : mm.Scales 1
  sub_iff {X : N} {d : ℝ} (p : Sb (W.eval d (F X))) :
    s.Mem p ↔ ∃ q, extn.sub (X := X) (d := d) q = p
  arr_iff {X Y : N} {d : ℝ} (g : Mor (W.eval d (F X)) (W.eval d (F Y))) :
    s.Arr g ↔ ∃ a, extn.arr (X := X) (Y := Y) (d := d) (c := d) a = g
  through_iff {X Y : N} (g : W.Mat (F X) (F Y)) :
    s.Through g ↔ ∃ a, mm.app (X := X) (Y := Y) a = g
  injective {X Y : N} : Function.Injective (mm.app (X := X) (Y := Y))
  qlinear [QLinear C] : QLinear toEnv.D

attribute [instance] Placement.rich Placement.qlinear

end Subsystem
end

section
namespace Subsystem

variable [TauDepth C] {W : Wires M C} {F : AF N M} {s : W.Subsystem F} {r : N → ℝ}

def Central (s : W.Subsystem F) : Prop :=
  ∀ t (X : N) d, s.Arr (tau t (W.eval d (F X)))

/-- Induced depth scalars. -/
structure Placement.Scalars (P : s.Placement r) extends Tau P.D where
  tau_range' (t : ℝ) (x : P.D) : (tau t x).range = Depths.D t x
  tau_ker' (t : ℝ) (x : P.D) : (tau t x).ker = Depths.K t x
  map_tau (t : ℝ) (x : P.D) :
    P.extn.fn.map (tau t x) = Tau.tau t (P.extn.fn x)
  arr_tau (t : ℝ) (X : N) (d) :
    P.extn.arr (tau t (P.wires.eval d X)) = Tau.tau t (W.eval d (F X))

@[instance_reducible]
def Placement.Scalars.tauDepth {P : s.Placement r} (z : P.Scalars) : TauDepth P.D where
  toTau := z.toTau
  tau_range := z.tau_range'
  tau_ker := z.tau_ker'

end Subsystem
end

/-- Restriction theorem. -/
class RestrictionKit : Prop where
  restrict {N M C : Ac.{u}} [Abel C] [Measured C] [Depths C]
    {W : Wires M C} {F : AF N M} {s : W.Subsystem F}
    (h : s.Enough) (r : N → ℝ) (hr : ∀ X, W.rank (F X) = r X) :
    Nonempty (s.Placement r)
  containsK_of_embeds {N M C : Ac.{u}} [Abel C] [Measured C] [Depths C]
    {W : Wires M C} {F : AF N M} {s : W.Subsystem F}
    (h : s.Compatible) (he : s.Embeds) : s.ContainsK
  containsK_of_central {N M C : Ac.{u}} [Abel C] [Measured C] [TauDepth C]
    {W : Wires M C} {F : AF N M} {s : W.Subsystem F}
    (hc : s.Central) : s.ContainsK
  scalars {N M C : Ac.{u}} [Abel C] [Measured C] [TauDepth C]
    {W : Wires M C} {F : AF N M} {s : W.Subsystem F}
    (hc : s.Central) {r} (P : s.Placement r) : Nonempty P.Scalars

end OAI.NumberTheory.Langlands.Wires
