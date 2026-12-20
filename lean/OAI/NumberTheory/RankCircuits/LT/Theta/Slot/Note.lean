module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Tremolo
public import OAI.NumberTheory.RankCircuits.LT.Theta.Slot.Sustain
public import OAI.NumberTheory.RankCircuits.LT.Amp.Group

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

namespace Theta

open Filter Topology XL Seed North
open scoped Classical
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Nat.Primes}

namespace Duet
variable (t : Duet K L)

open Auto GL2 MeasureTheory
open scoped ComplexOrder
variable (v : Spot K r)

@[no_expose] def ping (d : v.F) (y x : t.J v) := v.ψ (- t.cross v y x / d)

lemma ping_def (d : v.F) (y x : t.J v) :
    t.ping v d y x = v.ψ (- t.cross v y x / d) := by rfl

@[fun_prop] lemma continuous_ping (d : v.F)
    {X : Type} [TopologicalSpace X] {y x : X → t.J v}
    (hy : Continuous y) (hx : Continuous x) :
    Continuous fun z => t.ping v d (y z) (x z) := by
  unfold ping
  exact v.continuous_ψ.comp ((t.continuous_cross v hy hx).neg.div_const _)

lemma norm_ping (d : v.F) (y x : t.J v) : ‖t.ping v d y x‖ = 1 := v.norm_ψ _

lemma ping_comm (d : v.F) (y x : t.J v) : t.ping v d y x = t.ping v d x y := by
  rw [ping_def,ping_def,cross_comm]

lemma ping_add (d : v.F) (y x z : t.J v) :
    t.ping v d y (x+z) = t.ping v d y x * t.ping v d y z := by
  simp only [ping_def,cross_add,neg_add,add_div, AddChar.map_add_eq_mul]

@[no_expose] def whirl (d : v.F) (f : t.J v → ℂ) (y : t.J v) :=
  ∫ x, t.ping v d y x * f x ∂(t.breath v)

lemma whirl_def (d : v.F) (f : t.J v → ℂ) (y : t.J v) :
    t.whirl v d f y = ∫ x, t.ping v d y x * f x ∂(t.breath v) := by rfl

/-- Local packet. -/
structure Note where
  play : GL2 v.F → t.J v → ℂ
  cont : Continuous (Function.uncurry play)
  integrable (g : GL2 v.F) : Integrable (play g) (t.breath v)
  play_diagA (u : v.Fˣ) (g : GL2 v.F) (x : t.J v) : play (diagA u * g) x = play g x
  play_upper (u : v.F) (g : GL2 v.F) (x : t.J v) :
    play (upper u * g) x = v.ψ (u * t.q v x / (det g : v.F)) * play g x
  play_lower (u : v.F) (g : GL2 v.F) (y : t.J v) :
    t.whirl v (det g) (play (lower u * g)) y =
      v.ψ (-u * t.q v y / (det g : v.F)) * t.whirl v (det g) (play g) y
  nonneg (x : t.J v) : 0 ≤ play 1 x
  pos : 0 < play 1 1

@[fun_prop] lemma Note.continuous_play {t : Duet K L} {v : Spot K r} (n : t.Note v)
    {X : Type} [TopologicalSpace X] {g : X → GL2 v.F} {x : X → t.J v}
    (hg : Continuous g) (hx : Continuous x) :
    Continuous (fun z => n.play (g z) (x z)) :=
  n.cont.comp (hg.prodMk hx)

end Duet
end Theta
end OAI.NumberTheory.RankCircuits.LT
