module

namespace OAI

/-!
# A small checker for inequalities between quadratic forms

This file defines the computation; correctness is proved in `PositivityCertificates`.
The checker uses dyadic interval arithmetic with denominator `denominator` and
a sparse representation of linear/quadratic forms. It verifies a strict
PSD inequality by subtracting an explicit sum of squares to leave a
quadratic form with provably small coefficients.
-/

namespace Yamabe.Monopole.Calibration.Hessian

@[expose] public section

/-- Interval with midpoint `(p−n)/den` and radius `r/den`. -/
structure DyadicInterval where
  positivePart : Nat
  negativePart : Nat
  radius : Nat

def denominator : Nat := 1099511627776

def DyadicInterval.neg (a : DyadicInterval) : DyadicInterval :=
    ⟨a.negativePart, a.positivePart, a.radius⟩
def DyadicInterval.add (a b : DyadicInterval) : DyadicInterval :=
    ⟨Nat.add a.positivePart b.positivePart, Nat.add a.negativePart b.negativePart, Nat.add a.radius b.radius⟩

def DyadicInterval.mulRaw (a b : DyadicInterval) : DyadicInterval :=
  let p := Nat.add (Nat.mul a.positivePart b.positivePart) (Nat.mul a.negativePart b.negativePart)
  let n := Nat.add (Nat.mul a.positivePart b.negativePart) (Nat.mul a.negativePart b.positivePart)
  let r := Nat.add (Nat.mul (Nat.add a.positivePart a.negativePart) b.radius)
    (Nat.mul a.radius (Nat.add (Nat.add b.positivePart b.negativePart) b.radius))
  ⟨Nat.div p denominator, Nat.div n denominator, Nat.add (Nat.div r denominator) 2⟩

/-- `none` represents exactly zero. -/
abbrev RealCoefficient := Option DyadicInterval

def cnat (k : Nat) : RealCoefficient := some ⟨Nat.mul k denominator, 0, 0⟩

def cneg (a : RealCoefficient) : RealCoefficient :=
  match a with
  | none => none
  | some a => some a.neg

def cadd (a b : RealCoefficient) : RealCoefficient :=
  match a with
  | none => b
  | some a' =>
    match b with
    | none => a
    | some b' => some (a'.add b')

def cmul (a b : RealCoefficient) : RealCoefficient :=
  match a with
  | none => none
  | some a =>
    match b with
    | none => none
    | some b => some (a.mulRaw b)

def DyadicInterval.bound (a : DyadicInterval) : Nat :=
  Nat.add (Nat.add (Nat.sub a.positivePart a.negativePart) (Nat.sub a.negativePart a.positivePart)) a.radius

/-- Polynomials; monomial tags are sorted during additions to capture cancellation.
Tags are pairs (`lower key`, `upper key`); linear forms ignore the upper key. -/
inductive Form where
  | nil
  | cons (i j : Nat) (c : DyadicInterval) (tail : Form)

namespace Form

def key (i j : Nat) : Nat := Nat.add (Nat.mul i 64) j

noncomputable def addHead (i j : Nat) (c : DyadicInterval) (t : Form) (step : Form → Form) :
    Form → Form :=
  Form.rec (motive := fun _ => Form) (.cons i j c t) fun k l d s rest =>
    Bool.rec (.cons k l d rest) -- left key > right
      (Bool.rec (.cons i j c (step (.cons k l d s)))
        (.cons i j (c.add d) (step s)) (Nat.beq i k && Nat.beq j l))
      (Nat.ble (key i j) (key k l))

noncomputable def add : Form → Form → Form :=
  Form.rec (motive := fun _ => Form → Form) (fun f => f) addHead

noncomputable def smulBall (b : DyadicInterval) : Form → Form :=
  Form.rec (motive := fun _ => Form) nil (fun i j c _ => .cons i j (b.mulRaw c))

noncomputable def smul (a : RealCoefficient) (f : Form) : Form :=
  match a with
  | none => nil
  | some a => f.smulBall a

noncomputable def neg : Form → Form :=
  Form.rec (motive := fun _ => Form) nil (fun i j c _ => .cons i j c.neg)

noncomputable def consSym (i j : Nat) : DyadicInterval → Form → Form :=
  Bool.rec (.cons j i) (.cons i j) (Nat.ble i j)

noncomputable def prodHead (i : Nat) (c : DyadicInterval) : Form → Form :=
  Form.rec (motive := fun _ => Form) nil (fun k _ d _ => consSym i k (c.mulRaw d))

/-- Square uses `(m + f)² = m (m + 2f) + f²`; fast because linear forms are sparse. -/
noncomputable def sq : Form → Form :=
  Form.rec (motive := fun _ => Form) nil fun i _ c t rest =>
    .cons i i (c.mulRaw c) (add (t.prodHead i (c.add c)) rest)

def linear (i : Nat) : Form := .cons i 0 ⟨denominator, 0, 0⟩ nil

noncomputable def bound : Form → Nat :=
  Form.rec (motive := fun _ => Nat) 0 (fun _ _ c _ => Nat.add c.bound)

end Form

/-- Subtract squares of linear forms to leave small coefficients. -/
noncomputable def residual (p : Form) (s : List Form) : Form :=
  List.rec (motive := fun _ => Form) p (fun q _ => q.sq.neg.add) s

/-- True if `p` plus `1/16` times squared norm has passed our PSD test. -/
noncomputable def check (p : Form) (s : List Form) : Bool :=
  Nat.ble (Nat.mul 16 (residual p s).bound) denominator

/-!
# Interval formulas for Hessians

Coordinates and actions as in `Yamabe.MomentMap`, evaluated formally to
produce bounds on the quadratic forms of interest. The output consists of
`base` (all three orbit models) and `sharp` (side estimate for the regular model).
-/

abbrev W := (Fin 2 × Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 3 × Fin 2)
abbrev A := (Fin 3 × Fin 3) ⊕ Unit

inductive Center where | reg | plus | minus

def cen (k : Nat) : RealCoefficient := some ⟨k, 0, 1⟩

def half : RealCoefficient := some ⟨549755813888, 0, 0⟩
def rt : RealCoefficient := cen 1554944255988
def kap : RealCoefficient := cen 388736063997
def f : RealCoefficient := cen 595051405018
def a0 : RealCoefficient := cen 500376593371

/-- Complex interval. -/
structure ComplexInterval where
  r : RealCoefficient
  i : RealCoefficient

def rz (a : RealCoefficient) : ComplexInterval := ⟨a, none⟩
def iz : ComplexInterval := ⟨none, cnat 1⟩
def ComplexInterval.neg (a : ComplexInterval) : ComplexInterval := ⟨cneg a.r, cneg a.i⟩
def ComplexInterval.add (a b : ComplexInterval) : ComplexInterval := ⟨cadd a.r b.r, cadd a.i b.i⟩
def ComplexInterval.scale (a : ComplexInterval) (b : RealCoefficient) : ComplexInterval :=
    ⟨cmul b a.r, cmul b a.i⟩

def reg : W → RealCoefficient
  | .inl (a, b, c) =>
      if a = 0 ∧ b = 1 ∧ c = 0 then kap else if a = 0 ∧ b = 0 ∧ c = 1 then kap else none
  | .inr (a, s, d) =>
      if a = 0 ∧ s = 1 then (if d = 0 then kap else cneg kap)
      else if a = 1 ∧ s = 0 then half else none

def sing (c : Fin 2) : W → RealCoefficient
  | .inl (a, b, e) =>
      if a = 0 ∧ b = 0 ∧ e = 1 then f else if a = 1 ∧ b = 0 ∧ e = 0 then f else none
  | .inr (a, s, d) =>
      if d = c then (if a = 0 ∧ s = 0 then a0 else none)
      else (if a = 1 ∧ s = 1 then a0 else none)

def center : Center → W → RealCoefficient
  | .reg => reg
  | .plus => sing 0
  | .minus => sing 1

def gen : A → A → ComplexInterval
  | .inl (k, h), .inl (l, j) =>
    if k = l then
      if h = 0 then rz (if j = 0 then cnat 1 else none)
      else if j = 0 then rz none
      else if h = 1 then rz (cnat 1)
      else if j = 1 then iz.neg else iz
    else rz none
  | .inr _, .inr _ => rz (cnat 1)
  | _, _ => rz none

def dbl (T : A → ComplexInterval) (k : Fin 3) (u : Fin 2 → RealCoefficient) (a : Fin 2) :
    ComplexInterval :=
  let h := T (.inl (k, 0)); let e := T (.inl (k, 1)); let f' := T (.inl (k, 2))
  if a = 0 then (h.scale (u 0)).add (e.scale (u 1))
  else (f'.scale (u 0)).add (h.scale (u 1)).neg

def tri (T : A → ComplexInterval) (u : Fin 3 → RealCoefficient) (b : Fin 3) : ComplexInterval :=
  let h := (T (.inl (1, 0))).scale (cnat 2)
  let e := T (.inl (1, 1)); let f' := T (.inl (1, 2))
  if b = 0 then (h.scale (u 0)).add ((e.scale rt).scale (u 1))
  else if b = 1 then ((f'.scale (u 0)).add (e.scale (u 2))).scale rt
  else ((f'.scale rt).scale (u 1)).add (h.scale (u 2)).neg

def sgn (i : Fin 2) : RealCoefficient := if i = 0 then cnat 1 else cneg (cnat 1)

def acted (T : A → ComplexInterval) (v : W → RealCoefficient) : W → ComplexInterval
  | .inl (a, b, c) =>
      ((dbl T 0 (fun i => v (.inl (i, b, c))) a).add
       (dbl T 1 (fun i => v (.inl (a, i, c))) b)).add
       (dbl T 2 (fun i => v (.inl (a, b, i))) c)
  | .inr (a, s, d) =>
      ((dbl T 0 (fun i => v (.inr (i, s, d))) a).add
       (tri T (fun i => v (.inr (a, i, d))) s)).add
       (((T (.inr ())).scale (sgn d)).scale (v (.inr (a, s, d))))

def idx : W → Nat
  | .inl (a, b, c) => 4*a.val + 2*b.val + c.val
  | .inr (a, s, d) => 8 + 6*a.val + 2*s.val + d.val

def xr (w : W) : Form := .linear (idx w)
def xi (w : W) : Form := .linear (20 + idx w)

def opp : W → W
  | .inl (a, b, c) => .inl (1-a, 1-b, 1-c)
  | .inr (a, s, d) => .inr (1-a, 2-s, 1-d)
def js : W → RealCoefficient
  | .inl (a, b, c) => cmul (cmul (cneg (sgn a)) (sgn b)) (sgn c)
  | .inr (a, s, _) => cmul (cneg (sgn a)) (if s = 1 then cneg (cnat 1) else cnat 1)

def isB : A → Bool
  | .inl (k, _) => k == 1
  | .inr _ => false

def ev (a b c d : Int) : W → Int
  | .inl (i, j, k) =>
      (if i = 0 then a else -a) + (if j = 0 then b else -b) + (if k = 0 then c else -c)
  | .inr (i, s, h) =>
      (if i = 0 then a else -a) + (if s = 0 then 2*b else if s = 1 then 0 else -(2*b)) +
      (if h = 0 then d else -d)
def grade : Center → W → Int
  | .reg => ev 1 1 1 0
  | .plus => ev 0 1 0 (-1)
  | .minus => ev 0 1 0 1

def stab : Center → W → Int
  | .reg => ev 0 0 0 0
  | .plus => ev 1 0 1 (-1)
  | .minus => ev 1 0 1 1
def tilt (s : Center) (w : W) : Int :=
  let n := (stab s w).natAbs
  if (grade s w).natAbs = 3 then n else -(n : Int)

def cint : Int → RealCoefficient
  | .ofNat k => cnat k
  | .negSucc k => cneg (cnat (k+1))

noncomputable section

def sum₂ (u : Fin 2 → Form) : Form := (u 0).add (u 1)
def sum₃ (u : Fin 3 → Form) : Form := (u 0).add ((u 1).add (u 2))
def sumW (u : W → Form) : Form :=
  (sum₂ fun i => sum₂ fun j => sum₂ fun k => u (.inl (i, j, k))).add
  (sum₂ fun i => sum₃ fun s => sum₂ fun h => u (.inr (i, s, h)))
def sumA (u : A → Form) : Form :=
  (sum₃ fun k => sum₃ fun h => u (.inl (k, h))).add (u (.inr ()))

def conjDotR (v : W → ComplexInterval) (wr wi : W → Form) : Form :=
  sumW fun w => ((wr w).smul (v w).r).add ((wi w).smul (v w).i)

def conjDotI (v : W → ComplexInterval) (wr wi : W → Form) : Form :=
  sumW fun w => ((wi w).smul (v w).r).add ((wr w).smul (v w).i).neg

def xjr (w : W) : Form := (xr (opp w)).smul (js w)
def xji (w : W) : Form := (xi (opp w)).neg.smul (js w)
def dmHalfSq (v : W → ComplexInterval) : Form := (conjDotR v xr xi).sq
def tangentSq (v : W → ComplexInterval) : Form := (conjDotI v xr xi).sq
def dnHalfSq (v : W → ComplexInterval) : Form :=
  (conjDotR v xjr xji).sq.add (conjDotI v xjr xji).sq

def xSq (w : W) : Form := (xr w).sq.add (xi w).sq
def reserve : RealCoefficient := some ⟨4123168604160, 0, 0⟩ -- 15/4

def diagonal (s : Center) (w : W) : RealCoefficient :=
  cadd (cint (2*(grade s w - 1) + 8*tilt s w)) (cneg reserve)

def base (s : Center) : Form :=
  let dg := sumW fun w => (xSq w).smul (diagonal s w)
  let penalties := sumA fun j =>
    let v := acted (gen j) (center s)
    ((dmHalfSq v).smul (cnat (if isB j then 4 else 1024))).add
      (((tangentSq v).smul (cnat 256)).add ((dnHalfSq v).smul (cnat 1024)))
  dg.add penalties

def sharp : Form :=
  let penalties := sumA fun j =>
    let v := acted (gen j) reg
    (((dmHalfSq v).add (tangentSq v)).smul (cnat 256)).add
      ((dnHalfSq v).smul (cnat (if isB j then 4 else 1024)))
  penalties.add ((sumW xSq).smul (cneg reserve))

end

end

/-!
# Certificates

Columns of approximate Cholesky factors. Each column is a sparse list
of pairs (row index, coefficient scaled by `2^22`) in the real basis
indexed by `xr`, `xi`. Top-level entries ordered as in `W`, real coordinates
first. Numerical Cholesky on the forms (including the reserve) evaluated
in floating point suffices to find these; only exact kernel checks are used.
-/

private def encodeRow : List (Nat × Int) → Form
  | [] => .nil
  | (i, k) :: t =>
      .cons i 0 ⟨k.toNat * 262144, (-k).toNat * 262144, 0⟩ (encodeRow t)

private def regCert : List Form := List.map encodeRow [
  [(0, 58231382), (3, 19485988), (8, 13885486), (9, -13885486), (12, -13458240), (13, 13458240),
    (16, -19032825), (17, -19032825)],
  [(1, 94604570), (2, 47511484), (10, -23802231), (11, 23802231), (14, -33398458),
    (15, -33398458)],
  [(2, 81808823), (10, -13701707), (11, 13701707), (14, -19833981), (15, -19833981)],
  [(3, 53576605), (8, -19677699), (9, 19677699), (12, 19986673), (13, -19986673),
    (16, 28265424), (17, 28265424)],
  [(4, 94558070), (10, 95255744), (11, 95255744), (14, -67355982), (15, 67355982)],
  [(5, 97127801), (6, 5795971), (8, 24590224), (9, 24590224), (12, -98360896), (13, -98360896),
    (16, 5795971), (17, -5795971)],
  [(6, 96954714), (8, 23164115), (9, 23164115), (12, 38725531), (13, 38725531), (16, 5459834),
    (17, -5459834)],
  [(7, 93810933), (18, -67892425), (19, 67892425)],
  [(8, 71106370), (9, 55195767), (12, 13972475), (13, 28827454), (16, 19301965),
    (17, -40310076)],
  [(9, 44827927), (12, 28522266), (13, -13331454), (16, 40173984), (17, 19016114)],
  [(10, 130872791), (11, 39667719), (14, -56457697), (15, -8509864)],
  [(11, 124716316), (14, 26887082), (15, 61951343)],
  [(12, 123551110), (13, 50622108), (16, -2111073), (17, -47840953)],
  [(13, 112704388), (16, 53393394), (17, 23802404)],
  [(14, 89792749), (15, -89706399)],
  [(15, 3936976)],
  [(16, 58331658), (17, -51144122)],
  [(17, 28051045)],
  [(18, 114883894), (19, 40122085)],
  [(19, 107650022)],
  [(20, 58231382), (23, -19485988), (28, 13885486), (29, -13885486), (32, 13458240),
    (33, -13458240), (36, 19032825), (37, 19032825)],
  [(21, 78271826), (22, 50345697), (30, -50345697), (31, 50345697), (34, 10171367),
    (35, 10171367)],
  [(22, 59931541), (30, -23459441), (31, 23459441), (34, -48396536), (35, -48396536)],
  [(23, 53576605), (28, 19677699), (29, -19677699), (32, 19986673), (33, -19986673),
    (36, 28265424), (37, 28265424)],
  [(24, 94558070), (30, 95255744), (31, 95255744), (34, -67355982), (35, 67355982)],
  [(25, 97127801), (26, 5795971), (28, -24590224), (29, -24590224), (32, -98360896),
    (33, -98360896), (36, 5795971), (37, -5795971)],
  [(26, 96954714), (28, -23164115), (29, -23164115), (32, 38725531), (33, 38725531),
    (36, 5459834), (37, -5459834)],
  [(27, 93810933), (38, -67892425), (39, 67892425)],
  [(28, 71106370), (29, 55195767), (32, -13972475), (33, -28827454), (36, -19301965),
    (37, 40310076)],
  [(29, 44827927), (32, -28522266), (33, 13331454), (36, -40173984), (37, -19016114)],
  [(30, 106860826), (31, 70392277), (34, -64994166), (35, 38428724)],
  [(31, 80400021), (34, 5827887), (35, 52739351)],
  [(32, 123551110), (33, 50622108), (36, -2111073), (37, -47840953)],
  [(33, 112704388), (36, 53393394), (37, 23802404)],
  [(34, 66752621), (35, -3328240)],
  [(35, 66669597)],
  [(36, 58331658), (37, -51144122)],
  [(37, 28051045)],
  [(38, 114883894), (39, 40122085)],
  [(39, 107650022)]]

set_option maxHeartbeats 4000000 in
private theorem reg_certified : check (base .reg) regCert = true := by decide +kernel

private def sharpCert : List Form := List.map encodeRow [
  [(0, 46752851), (8, 34057023), (9, -34057023)],
  [(1, 78271826), (2, 50345697), (10, -50345697), (11, 50345697), (14, 10171367),
    (15, 10171367)],
  [(2, 59931541), (10, -23459441), (11, 23459441), (14, -48396536), (15, -48396536)],
  [(3, 46752851), (12, 34057023), (13, -34057023), (16, 48163903), (17, 48163903)],
  [(4, 66747443), (10, 527127), (11, 527127), (14, -372735), (15, 372735)],
  [(5, 74648007), (6, 14964952), (12, -42993846), (13, -42993846), (16, -15082786),
    (17, 15082786)],
  [(6, 73132586), (12, -34406631), (13, -34406631), (16, -12308969), (17, 12308969)],
  [(7, 66747443), (18, -372735), (19, 372735)],
  [(8, 57251621), (9, 20259353)],
  [(9, 53547239)],
  [(10, 50483513), (11, -26711179), (14, -13327774), (15, -42904547)],
  [(11, 42838044), (14, 42251503), (15, -11046213)],
  [(12, 84090601), (13, -48207972), (16, 5615723), (17, -44628862)],
  [(13, 68900078), (16, 58397474), (17, -38079732)],
  [(14, 48124565), (15, 39850123)],
  [(15, 26980391)],
  [(16, 62662305), (17, 62419070)],
  [(17, 5515807)],
  [(18, 94743200), (19, 94699712)],
  [(19, 2870275)],
  [(20, 46752851), (28, 34057023), (29, -34057023)],
  [(21, 78271826), (22, 50345697), (30, -50345697), (31, 50345697), (34, 10171367),
    (35, 10171367)],
  [(22, 59931541), (30, -23459441), (31, 23459441), (34, -48396536), (35, -48396536)],
  [(23, 46752851), (32, 34057023), (33, -34057023), (36, 48163903), (37, 48163903)],
  [(24, 66747443), (30, 527127), (31, 527127), (34, -372735), (35, 372735)],
  [(25, 74648007), (26, 14964952), (32, -42993846), (33, -42993846), (36, -15082786),
    (37, 15082786)],
  [(26, 73132586), (32, -34406631), (33, -34406631), (36, -12308969), (37, 12308969)],
  [(27, 66747443), (38, -372735), (39, 372735)],
  [(28, 57251621), (29, 20259353)],
  [(29, 53547239)],
  [(30, 50483513), (31, -26711179), (34, -13327774), (35, -42904547)],
  [(31, 42838044), (34, 42251503), (35, -11046213)],
  [(32, 84090601), (33, -48207972), (36, 5615723), (37, -44628862)],
  [(33, 68900078), (36, 58397474), (37, -38079732)],
  [(34, 48124565), (35, 39850123)],
  [(35, 26980391)],
  [(36, 62662305), (37, 62419070)],
  [(37, 5515807)],
  [(38, 94743200), (39, 94699712)],
  [(39, 2870275)]]

set_option maxHeartbeats 4000000 in
private theorem sharp_certified : check sharp sharpCert = true := by decide +kernel

private def plusCert : List Form := List.map encodeRow [
  [(0, 113328250), (5, 69836451), (11, 48937684), (14, 29362611)],
  [(1, 145120021), (4, 142024), (8, -55662445), (17, -117048172)],
  [(2, 143831034), (13, -61694859)],
  [(3, 130507587), (6, -30163847), (10, -21789197), (15, -11831816), (19, -21789197)],
  [(4, 145119951), (8, -116754898), (17, -55786776)],
  [(5, 89253361), (11, -1008600), (14, 39163137)],
  [(6, 126973906), (10, 42313685), (15, -14971854), (19, -97457323)],
  [(7, 143831034), (16, -61694859)],
  [(8, 75151415), (17, -74073902)],
  [(9, 16907780)],
  [(10, 83395752), (15, -17514031), (19, -23001161)],
  [(11, 43820888), (14, 31965117)],
  [(12, 121313265)],
  [(13, 56901126)],
  [(14, 29975015)],
  [(15, 35044375), (19, -112887448)],
  [(16, 56901126)],
  [(17, 4480180)],
  [(18, 8646779)],
  [(19, 29972596)],
  [(20, 113328250), (25, -69836451), (31, 48937684), (34, -29362611)],
  [(21, 120182532), (24, 76829106), (28, -76729971), (37, -113647297)],
  [(22, 143831034), (33, -61694859)],
  [(23, 130507587), (26, -30163847), (30, -21789197), (35, 11831816), (39, -21789197)],
  [(24, 92418231), (28, -59998075), (37, -29307971)],
  [(25, 89253361), (31, 1008600), (34, 39163137)],
  [(26, 126973906), (30, 42313685), (35, 14971854), (39, -97457323)],
  [(27, 143831034), (36, -61694859)],
  [(28, 104722224), (37, 24632676)],
  [(29, 16907780)],
  [(30, 83395752), (35, 17514031), (39, -23001161)],
  [(31, 43820888), (34, -31965117)],
  [(32, 121313265)],
  [(33, 56901126)],
  [(34, 29975015)],
  [(35, 35044375), (39, 112887448)],
  [(36, 56901126)],
  [(37, 48390740)],
  [(38, 8646779)],
  [(39, 29972596)]]

set_option maxHeartbeats 4000000 in
private theorem plus_certified : check (base .plus) plusCert = true := by decide +kernel

private def minusCert : List Form := List.map encodeRow [
  [(0, 113328250), (5, 69836451), (10, 48937684), (15, 29362611)],
  [(1, 145120021), (4, 142024), (9, -55662445), (16, -117048172)],
  [(2, 143831034), (12, -61694859)],
  [(3, 130507587), (6, -30163847), (11, -21789197), (14, -11831816), (18, -21789197)],
  [(4, 145119951), (9, -116754898), (16, -55786776)],
  [(5, 89253361), (10, -1008600), (15, 39163137)],
  [(6, 126973906), (11, 42313685), (14, -14971854), (18, -97457323)],
  [(7, 143831034), (17, -61694859)],
  [(8, 16907780)],
  [(9, 75151415), (16, -74073902)],
  [(10, 43820888), (15, 31965117)],
  [(11, 83395752), (14, -17514031), (18, -23001161)],
  [(12, 56901126)],
  [(13, 121313265)],
  [(14, 35044375), (18, -112887448)],
  [(15, 29975015)],
  [(16, 4480180)],
  [(17, 56901126)],
  [(18, 29972596)],
  [(19, 8646779)],
  [(20, 113328250), (25, -69836451), (30, 48937684), (35, -29362611)],
  [(21, 120182532), (24, 76829106), (29, -76729971), (36, -113647297)],
  [(22, 143831034), (32, -61694859)],
  [(23, 130507587), (26, -30163847), (31, -21789197), (34, 11831816), (38, -21789197)],
  [(24, 92418231), (29, -59998075), (36, -29307971)],
  [(25, 89253361), (30, 1008600), (35, 39163137)],
  [(26, 126973906), (31, 42313685), (34, 14971854), (38, -97457323)],
  [(27, 143831034), (37, -61694859)],
  [(28, 16907780)],
  [(29, 104722224), (36, 24632676)],
  [(30, 43820888), (35, -31965117)],
  [(31, 83395752), (34, 17514031), (38, -23001161)],
  [(32, 56901126)],
  [(33, 121313265)],
  [(34, 35044375), (38, 112887448)],
  [(35, 29975015)],
  [(36, 48390740)],
  [(37, 56901126)],
  [(38, 29972596)],
  [(39, 8646779)]]

set_option maxHeartbeats 4000000 in
private theorem minus_certified : check (base .minus) minusCert = true := by decide +kernel

public theorem base_cert (s : Center) : ∃ l, check (base s) l = true := by
  cases s
  · exact ⟨_, reg_certified⟩
  · exact ⟨_, plus_certified⟩
  · exact ⟨_, minus_certified⟩

public theorem sharp_cert : ∃ l, check sharp l = true := ⟨_, sharp_certified⟩

end Yamabe.Monopole.Calibration.Hessian

end OAI
