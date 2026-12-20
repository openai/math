/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Seam
public import OAI.NumberTheory.RankCircuits.Pas.Cockpit.Land
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Engrave
public import OAI.NumberTheory.RankCircuits.Pas.Recurrence.Return

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Assembly.Cab
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj Pas
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} (F : Cab z) {p : HPrime} {X : z.main.H.Obj}

/-- The hot flag Y, already in blown-up units, has a root suitable
for fundamental recurrence. -/
def Rooted (K : Deck z p X) (Y : X.Flag) : Prop :=
  ∃ (s : Slot) (d : Landing z s p .canon) (e : ℕˢ)
    (f : z.main.Y s p .canon ⟶ₕ X) (hf : f.Surjective)
    (b : ℝˢ) (m : z.main.G.Mod b) (q : HParam),
    s.Good gS ∧ p.log ≼ₐ[Q 20000000] 1 ∧
    d.deck.Link K f ∧
    e ≤ volLong ∧ 1 ≼ₐ[Q 20000000] z.main.fare p e ∧
    z.main.G.res (z.main.fare p e * s.nu) ≼ X.dim ∧ K.depth e = 0 ∧
    NS q ∧ b ≼ₐ[Q 1000] 1 ∧
    Y.nd ((hf.push (z.main.dyHome s p .canon (F.lamp s q))).scale b m) ≺ 1


/-- Normalized command at tag n (POR convention: increasing frequency,
i.e., PAS tag −n), axis i. -/
def strike (K : Deck z p X) (w : ℤ → ℝˢ) (n : ℤ) (i : Fin 12) (x : ℝˢ) : X.Aut :=
  (K.retag (std (-n))).swing F.torch (F.air.long (std i)) (iconst _ (x * w n))

section
variable (K : Deck z p X) (w : ℤ → ℝˢ)
local notation "S" => F.strike K w

def Pulses (Y : X.Flag) (C : ℝ) : Prop :=
  ∀ n (x : ℝˢ), x ≼ 1 →
    (S n 2 x • Y).nd Y ≤ₐ[2] z.main.G.ofReal C * |z.main.G.res x|

structure Beats (Y : X.Flag) (C θ : ℝ) : Prop where
  wobble (n m : ℤ) {i j : Fin 12} (hi : i < 8) (hj : j < 8) {x y : ℝˢ} {u : ℝ} (hx : HasSt x u) (hy : HasSt y u) :
    (S n i x • Y).nd (S m j y • Y) ≤ₐ[2]
      z.main.G.ofReal (Roll.wobble θ (4*C) u (-m) (-n))
  formula (n : ℤ) {i : Fin 12} (hi : i < 8) {x a b : ℝˢ} {u : ℝ} (hx : HasSt x u)
      (ha : HasSt a (Roll.va θ ((-n:ℤ)*θ)*u)) (hb : HasSt b (Roll.vb θ ((-n:ℤ)*θ)*u)) :
    (S n i x • Y).nd (S 0 0 a • S (-1) 1 b • Y) ≺ 1


  add (n) (i) {x y : ℝˢ} (hx : x ≼ 1) (hy : y ≼ 1) :
    (S n i x • S n i y • Y).nd (S n i (x+y) • Y) ≺ 1
  comm (n m) {i j} (h : n = m ∨ i ≠ j) {x y : ℝˢ} (hx : x ≼ 1) (hy : y ≼ 1) :
    Commute (S n i x) (S m j y)

end

def Pulse : Prop :=
  ∀ {p : Nat.Primes} {X : z.main.H.Obj} (K : Deck z (std p) X) (w : ℤ → ℝˢ)
    (_hw : ∀ n, 0 < w n ∧ w n ≼ₐ[Q 1000] 1 ∧ 1 ≼ₐ[Q 1000] w n)
    (_step : ∀ n, w (n+1) = hsqrt (std (p.val:ℝ)) * w n)
    (Y : X.Flag) (_hr : F.Rooted K Y)
    (C : ℝ) (_hc : 0 ≤ C),
    F.Pulses K w Y C → F.Beats K w Y C (z.E.θ p)
