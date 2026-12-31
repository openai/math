module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Solver
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Exchange
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve
import Mathlib.Tactic.LinearCombination

/-!
# Transporting a claimed price

Above a deep feed we specify also the exchange ratio, for loaning the
recipe with known fee after crossing. This is naturally available on an
Air lens or a same-face augmentation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Stereo
open scoped Ac

variable {I J Z : Type} [Serre.Available.{0}] [GeneralizedBooleanAlgebra Z]

lemma change_price {M : Machine I} {p : Lamps M} {s : Station I}
    {r : Recipe s.U p Z} {W D E} (h : Recipe.Good s r W D)
    (e : ∀ q, W q → ∀ z, D q z = E q z) :
    Recipe.Good s r W E where
  earns {x a y m c} w := by rw [← funext (e x w)]; exact h.earns w
  sends := h.sends

omit [Serre.Available] in
private lemma ratio {x y a b R : ℝ} (hx : 0 < x) (hy : 0 < y)
    (scale : x / y = 1 / R) (eq : a / x = b / y) : b = R * a := by
  have nz : R ≠ 0 := by
    intro e
    rw [e, div_zero] at scale
    exact (div_pos hx hy).ne' scale
  rw [div_eq_div_iff hy.ne' nz, one_mul] at scale
  rw [div_eq_div_iff hx.ne' hy.ne'] at eq
  apply mul_right_cancel₀ hx.ne'
  linear_combination -eq - a * scale

variable {K : Ac.{0}} [Tensor K]
  {S : Theme I} {x : Years K S} {U : UFrame I} {m : S.Records}
  {T : Theme J} {y : Years K T} {V : UFrame J} {n : T.Records}
  {t : Twin}

structure Deal (t : Twin)
    (f : Feed (x.harbor U t.face m) (y.harbor V t.face n) Z) (R : ℝ) :
    Prop extends Deep t f where
  pos : 0 < R
  fees {σ : Strait t} {r r' D E} :
    f.cross σ.Wide r r' →
    Recipe.Good (m.station U t.face) r σ.Wide D →
    Recipe.Good (n.station V t.face) r' σ.Wide E →
    ∀ q, σ.Wide q → ∀ z, E q z = R * D q z

variable {R : ℝ}

section
variable {f : Feed (x.harbor U t.face m) (y.harbor V t.face n) Z}

lemma Deal.good (h : Deal t f R)
    {σ : Strait t} {r r' D E}
    (c : f.cross σ.Wide r r')
    (src : Live (m.station U t.face) r σ.Wide)
    (tgt : Live (n.station V t.face) r' σ.Wide)
    (scale : ∀ q, σ.Wide q → ∀ z, E q z = R * D q z) :
    Recipe.Good (m.station U t.face) r σ.Wide D ↔
      Recipe.Good (n.station V t.face) r' σ.Wide E := by
  constructor
  · intro g
    obtain ⟨_, gt, _⟩ := tgt
    exact change_price gt fun q w z =>
      (h.fees c g gt q w z).trans (scale q w z).symm
  · intro g
    obtain ⟨_, gs, _⟩ := src
    exact change_price gs fun q w z => mul_left_cancel₀ h.pos.ne' <|
      (h.fees c gs g q w z).symm.trans (scale q w z)

private lemma deal
    (X : Geo (x.harbor U t.face m)) (Y : Geo (y.harbor V t.face n))
    (d : Deep t f) (pos : 0 < R)
    (rate : ∀ q, t.face.White q → X.rate Y q = 1 / R) :
    Deal t f R where
  toDeep := d
  pos := pos
  fees c a b q w z :=
    ratio (X.pos w.1) (Y.pos w.1) (rate q w.1)
      (d.ratio c a b X.worth Y.worth q w.1 w w z)
end

variable {p : x.Buttons} {s : ℕ → ℕ}

section

variable {q : y.Buttons} {b : U.Branch V} {k : Shift x b y}

/-- Air lens deal. Choose any Plugged proof. -/
lemma Deal.air [Solver]
    (r : Ready U p s t m) (r' : Ready V q s t n)
    (a : k.Air p q s t.face m n R)
    (h : (k.calendar.harbor t.face m n).Plugged)
    (Z : Type) [GeneralizedBooleanAlgebra Z] :
    Deal t (Feed.lens h Z) R := by
  have e := a.ignited.stable.accepts a.links a.src.choose_spec.sound a.tgt.choose_spec.sound
  exact deal r.xy.geo r'.xy.geo
    (Solver.lens r r' e a.ignited.replicate h Z) a.rate.pos <|
    fun _ w => Geo.rate_match _ _ r.xy.adjusted r.xy r'.xy
      a.ignited.stable.calendar e a.rate w
end

lemma Deal.rise [Solver] {n : S.Records}
    (r : Ready U p s t m) (r' : Ready U p s t n)
    (a : Theme.Records.Augment U t.face m t.face n R)
    (Z : Type) [GeneralizedBooleanAlgebra Z] :
    Deal t (Feed.rise x U t.face m t.face n Z) R :=
  deal r.xy.geo r'.xy.geo (Solver.rise r r' (augments_rise a) Z) a.pos <|
    fun _ w => Geo.rate_augment _ _ r.xy r'.xy a w

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
