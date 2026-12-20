/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Square.WC.Grade
public import OAI.NumberTheory.RankCircuits.Assembly.Height
public import OAI.NumberTheory.RankCircuits.Assembly.Register
public import OAI.NumberTheory.RankCircuits.Assembly.Capped
public import OAI.NumberTheory.RankCircuits.Assembly.Nudge
public import OAI.NumberTheory.RankCircuits.Assembly.Duo
public import OAI.NumberTheory.RankCircuits.Torque.Game.Vote
public import OAI.NumberTheory.RankCircuits.Torque.Sticky.Rank
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Route

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}

/-- A motion accessor in units ε. Argument *phase*, not pre-divided by ε. -/
structure Spin (V : C.Obj) where
  base : V.Flag
  run : Paint lane → V.Flag

/-- A play on a slot; flags in units ε. Marker index is 0 for storage,
1…N for main. -/
structure Play (d : Recipe) (q : Strip) (ε : ℝˢ) (V : C.Obj) where
  b : Board lane V
  P : V.Flag
  y : Spin V
  x : Spin V
  M : ℕ → V.Aut

/-- Cell fee and cost with comparator (flags in units ε).
Applies equally to pairs, normalized by their own unit (so, means). -/
def fee (a : w.Bundle V V') (ε : ℝˢ) (F : V.Flag) := a.height F / G.res ε

def cost (a : w.Bundle V V') (ε : ℝˢ) (m : ℝ) (F U : V.Flag) :=
  fee a ε F + G.ofReal (m/2) * (F.nd U)^2

/-- Actual index. -/
def no : d.Reg → ℕ
| .none => 0
| .some j => j.val + 1

/-- Movement radius bound. -/
def budget (q : Strip) : d.Reg → ℝ
| .none => d.N * (8 * (1+q.C) * q.δ d)
| .some _ => 8 * (1+q.C) * q.δ d

variable (p : Play d q ε V)

namespace Play

def vote (j : ℕ) : V.Flag :=
  Prism.vote d q j ε p.b (iid lane) p.y.base p.y.run p.P

def center (r : d.Reg) : V.Flag := (p.M (no r)).move p.y.base

def ante (r : d.Reg) : V.Flag := (p.M (no r)).move p.x.base

def post : d.Reg → V.Flag
| .none => if d.rank then (p.M 0).move (p.x.run (iconst lane ε)) else p.ante none
| .some j => p.ante (some j)

def goal (j : d.Run) : V.Flag :=
  (p.M (no (some j))).move (p.vote (no (some j)))

/-- The SK performance promise in ε units throughout. Given arbitrary
refs `F` in those units (fit, RMS-close to center), returns outputs
nudged literally, main also RMS-close to goal, and pays total. -/
def Perform (a : w.Bundle V V') (m K : ℝ) : Prop :=
  ∀ F : d.Reg → V.Flag, (∀ r, (F r).Fits t.h) →
    (∀ r, (F r).nd (p.center r) ≺ 1) →
    ∃ T : d.Reg → V.Flag,
      (∀ r, (T r).Nudged (F r) (std (budget q r))) ∧
      (∀ j, (T (some j)).nd (p.goal j) ≺ 1) ∧
      Capped (∑ r, (cost a ε m (T r) (p.post r) -
                    cost a ε m (F r) (p.ante r))) (K * q.loss d)

end Play

structure Spin.Packs (s : Spin V) (b : Board lane V) (P : V.Flag) (z : G.R) : Prop where
  wrap : Wrapped z b s.base.unitPt
  at_zero : s.run (iconst lane 0) = s.base
  parcel (f : Paint lane) : (∀ i, f i ≼ 1) → Parcel z b (s.run f).unitPt
    (fun i => (s.run (iconst lane (f i))).unitPt)
  trace (u) : u ≼ 1 → (s.run (iconst lane u)).ntr = s.base.ntr
  neutral (u) : u ≼ 1 → P.npair (s.run (iconst lane u)) ≺ 1

structure Play.Packs (z : G.R) : Prop where
  box : p.P.box (1/2)
  wrap : Wrapped z p.b p.P.unitPt
  y : p.y.Packs p.b p.P z
  x : p.x.Packs p.b p.P z

@[internal] def tempo (d : Recipe) (ε : ℝˢ) := ε / std (d.N:ℝ)

def Play.Y (u : ℝˢ) := p.y.run (iconst lane (tempo d ε * u))

def Play.X (u : ℝˢ) := p.x.run (iconst lane (tempo d ε * u))

/-- Angular display; tail argument negative per Flags API. -/
structure Play.Angle (K : ℝ) : Prop where
  line : ∃ A : ℝ, 0 ≤ A ∧ A ≤ K ∧ ∀ u v, u ≼ 1 → v ≼ 1 →
    (p.Y u).nd (p.Y v) =ₐ[2] G.ofReal (A * q.δ d) * G.res |u-v|
  tail (s c : ℝ) : IsSign s → 0 < c →
    Capped ((p.Y (std s)).ntail (p.Y 0) (G.ofReal (-(q.δ d*c))))
      (q.δ d * (K/(1+c)^2)) ∧
    Capped ((p.Y 0).ntail (p.Y (std s)) (G.ofReal (-(q.δ d*c))))
      (q.δ d * (K/(1+c)^2))
  lipschitz (u v) : u ≼ 1 → v ≼ 1 →
    (p.X u).nd (p.X v) ≤ₐ[2] G.ofReal (K * q.δ d) * G.res |u-v|
  switch (j : ℕ) : j < d.N →
    Capped (((p.Y j).nd (p.X (j+1)))^2 - ((p.Y j).nd (p.X j))^2)
      (K * (q.δ d)^2)

/-- Offset from storage (relative beat). `j` actual round number. -/
def riff (j : ℕ) : Bin → ℝ
| .main => j+2
| .store => 0

def reg (j : ℕ) : Bin → ℕ
| .main => j
| .store => 0

section
variable (d q)

/-- Signed jitter z. -/
@[internal] def wind : Paint lane :=
  ★[s := Prism.color d q, u := Prism.jitterU](fun i => s i * u i)

@[internal] def band (a b : ℝ) : Paint lane :=
  ★[z := wind d q](fun i => a + b * z i)

/-- Phase relative to marked bin. k “absolute” (zero at storage beat). -/
@[internal] def cue (ε : ℝˢ) (j : ℕ) (k : ℝ) (i : Bin) : Paint lane :=
  ★[s := Prism.color d q, z := wind d q, h := tempo d ε](fun t =>
    h * (s t * (k - (riff j i + d.η * z t))))

end

def couple (F : Bin → V.Flag) := (F .main).prod (F .store)

namespace Play

/-- z-affine stripe plus ramp. -/
def step (u v a : ℝ) : V.Flag :=
  p.b.stripe (band d q u v) + p.P.scale (std a)

/-- z-affine stripe and ramp applied onto a start. Left-associated. -/
def applyStep (X : V.Flag) (u v a : ℝ) : V.Flag :=
  X + p.b.stripe (band d q u v) + p.P.scale (std a)

def pose (j : ℕ) (k : ℝ) (s : Spin V) (A : Sticky.Card) (a : ℝ) (i : Bin) : V.Flag :=
  p.applyStep (s.run (cue d q ε j k i)) (q.δ d * A.b i) (q.δ d * A.m i) (q.δ d * a)

def setting (j : ℕ) (k : ℝ) (s : Spin V) (A : Sticky.Card) (a : ℝ) :
    (V ×ₕ V).Flag :=
  couple fun i => (p.M (reg j i)).move (p.pose j k s A a i)

/-- Sorted gate: laminar charge, including factor **2** in rank update. -/
def sorted (j : ℕ) (D : Dir) : (V ×ₕ V).Flag :=
  couple fun i => (p.M (reg j i)).move (p.step (-D.b i) (-D.m i) (2/d.N))

def Setting (j : ℕ) (k : ℝ) (D : Dir) (S : (V ×ₕ V).Flag) : Prop :=
  ∃ s A a, (s=p.y ∨ s=p.x) ∧ A.Sorted D 0 ∧ 0 ≤ a ∧ S = p.setting j k s A a

/-- Quota gate, incl factor **2** in rank update. -/
structure Gate (j : ℕ) (R : (V ×ₕ V).Flag) : Prop where
  box : R.box 4
  size (D) : R.npair R ≤ₐ[2] (p.sorted j D).npair (p.sorted j D)
  match_pair (k D S T) : p.Setting j k D S → p.Setting j k D T →
    R.npair S - R.npair T =ₐ[2] (p.sorted j D).npair S - (p.sorted j D).npair T

structure Quota (a : w.Bundle V V') (K : ℝ) : Prop where
  gate (j) : 0 < j → j ≤ d.N →
    ∃ R, p.Gate j R ∧ Capped (fee (a ×ᵥ a) ε R) (K * q.premium d)
  ramp (j) : 0 < j → j ≤ d.N →
    Capped (fee a ε ((p.M j).move p.P)) (K * q.premium d)
  jitter (j s) : j ≤ d.N → IsSign s →
    Capped (fee a ε ((p.M j).move (p.b.stripe (band d q 0 s)))) (K * q.premium d)

end Play

/-- Ambient slot parameters. -/
structure Floor (t : Roof G) (V : C.Obj) (ε : ℝˢ) : Prop where
  pos : 0 < ε
  small : ε ≼ 1
  inv : t.h.Mod ε⁻¹
  large : QS 400000 < G
  dim_pos : 0 < V.dim
  dim : V.dim ≼ₐ[G.res t.h.v] 1
  inv_dim : 1 ≼ₐ[G.res t.h.v] V.dim

/-- SK abstract implication. Constants uniform in slots, designs, tangent
scales. -/
def Theorem : Prop :=
  ∀ m : ℝ, 0 < m → ∀ K : ℝ, 1 ≤ K → ∃ K' : ℝ, 1 ≤ K' ∧
    ∀ {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
        [C.Compact] [w.Graded]
        {V : C.Obj} {V' : HPrime → H.Obj}
        {d : Recipe} {q : Strip} {ε : ℝˢ}
        (p : Play d q ε V) {z : G.R} (a : w.Bundle V V'),
      Floor t V ε →
      p.Packs z →
      p.Angle K →
      p.Quota a K →
      p.Perform a m K'

end OAI.NumberTheory.RankCircuits.Ballet
