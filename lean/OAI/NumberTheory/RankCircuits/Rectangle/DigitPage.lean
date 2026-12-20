/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.HotPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096
variable {plain : Bool}

/-- Hot middle-window digit slots. Projectors on frequency circle modulo
p-shift (log frequency modulo log prime). Prefix comparisons in both
directions under thickness inequalities. -/
class DigitPage (z : Plates plain) : Prop where

  cut_vy {p x y} :
    z.Has p → z.Width x → z.Width y → (x ≤ₐ[z.sharp.v] y) →
    (z.cut p y x).comp (z.vy p x y 1) = Hom.id _

  cut_comp {p x y w} :
    z.Has p → z.Width x → z.Width y → z.Width w →
    (x ≤ₐ[z.sharp.v] y) → (y ≤ₐ[z.sharp.v] w) →
    (z.cut p y x).comp (z.cut p w y) = z.cut p w x

  arc_on {p x a} :
    z.Has p → z.Width x → 0 < a →
    (z.arc p x a).On a (a*p.num)

  arc_step {p x a b c} :
    z.Has p → z.Width x → 0 < a → a ≤ b → b ≤ c → c ≤ a*p.num →
    (z.arc p x a).slice b c = z.arc p x b c

  arc_shift {p x a} :
    z.Has p → z.Width x → 0 < a → ∀ b (k : ℤˢ),
    z.arc p x (a * p.num ^ k) (b * p.num ^ k) = z.arc p x a b

  arc_free_mass {p x a b} :
    z.Has p → z.Width x → 0 < a → a ≤ b → b ≤ a*p.num →
    (z.arc p x a b).range.Free z.B ((z.unit * z.G.res (x * (hlog (b/a) / p.log))))

  cut_arc {p x y a} :
    z.Has p → z.Width x → z.Width y → (x ≤ₐ[z.sharp.v] y) → 0 < a → ∀ b,
    (z.cut p y x).comp (z.arc p y a b) = (z.arc p x a b).comp (z.cut p y x)

  arc_vy {p x A a} :
    z.Has p → z.Pass x x A → 0 < a → ∀ b,
    (z.arc p x a b).comp (z.vy p x x A) = (z.vy p x x A).comp (z.arc p x a b)

  arc_shift_vy {p x y e a} :
    z.Has p → z.Width x → z.Width y → (x + z.fare p (e : ℕˢ) =ₐ[z.sharp.v] y) →
    0 < a → ∀ b,
    (z.arc p y a b).comp (z.vy p x y (z.powMat p e)) =
      (z.vy p x y (z.powMat p e)).comp (z.arc p x a b)

  cut_shift_zero {p x y e b} :
    z.Has p → z.Width x → z.Width y →
    (x + z.fare p (e : ℕˢ) ≤ₐ[z.sharp.v] y) → z.Width b → (b ≤ₐ[z.sharp.v] z.fare p e) →
    (z.cut p y b).comp (z.vy p x y (z.powMat p e)) = 0

  ey_arc_surj {s p x} :
    z.Live s → z.Has p → z.Width x → (s.t * p.log = x) →
    ((z.ey s p x).comp (z.arc p x s.a s.b)).Surjective

  ey_prefix_eq {s p x b e h} :
    z.Live s → z.Has p → z.Width x →
    z.Width b → (b ≤ₐ[z.sharp.v] x) → (b =ₐ[z.sharp.v] z.fare p (e : ℕˢ)) →
    z.G.Mod h → (b + h * s.b ≤ₐ[z.sharp.v] s.t * p.log) →
    (z.ey s p x).preimage
      ((z.powY s p .canon e).range ⊔ (z.Y s p .canon).rollIm (z.G.res h)) =
      ((z.arc p b s.a s.b).comp (z.cut p x b)).preimage
        ((z.Vy b p).rollIm (z.G.res h))

  prefix_le_ey {s p x b h} :
    z.Live s → z.Has p → z.Width x →
    z.Width b → (b ≤ₐ[z.sharp.v] x) →
    z.G.Mod h → (s.t * p.log + h * s.b ≤ₐ[z.sharp.v] b) →
    ((z.arc p b s.a s.b).comp (z.cut p x b)).preimage
      ((z.Vy b p).rollIm (z.G.res h)) ≤
      (z.ey s p x).preimage ((z.Y s p .canon).rollIm (z.G.res h))

namespace Plates
export DigitPage (cut_vy cut_comp arc_on arc_step arc_shift arc_free_mass cut_arc arc_vy
  arc_shift_vy cut_shift_zero ey_arc_surj ey_prefix_eq prefix_le_ey)
end Plates

end OAI.NumberTheory.RankCircuits.Square
