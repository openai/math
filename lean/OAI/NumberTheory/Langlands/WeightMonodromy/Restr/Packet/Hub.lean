module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Setting
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Admit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Skin.Patch

/-!
# Hub law

Finite (single-chart) chamber data used at hubs for restriction diagrams.
`D` root width, `W` width at hub.

* Clean specialization at phase-apart profiles and against away digits.
* Own-digit comparison on full profiles.
* Wedge patch law.

Monotonicity of marks on admitted profiles is used separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

open Real Thick Fold

variable {K P : GField}
variable (r : Request K P) (D W : ℝ)
variable {R : AR (weights P)} {S : R.Stationary} {v : FinPlace P} {X : R.C}
  (Q : R.Room S v X) (mark : StepProfile K.G → Sb (R.gen X))

def chamberSkin (bend : StepProfile K.G → ℝ → Q) : Skin K.G Q where
  cap := shift (0 : Q)
  rect x t := Q.prism.strip 0 t (mark x)
  bend := bend

def ChamberLaw (bend : StepProfile K.G → ℝ → Q) : Prop :=
  ∀ ⦃B : ℝ⦄, 0 ≤ B → B * logPrime r.anchor ≤ D →
    B * ((r.phase v).L / (r.phase v).e) ≤ W →
    (chamberSkin Q mark bend).Good (r.phase v) B

structure Hub (digit : Nat.Primes → ℝ → Sb (R.gen X)) (digits : Digits → Sb (R.gen X)) :
    Prop where
  rk_mark {x} (ha : Admit r D x) (h : (r.phase v).cost x ≤ W) :
    rk (mark x) = x.mass
  apart {x y} (hx : Admit r D x) (hy : Admit r D y)
      (ha : (r.phase v).Apart x y) (h : (r.phase v).cost (x ⊔ y) ≤ W) (a b) :
    R.sp v (mark x) a b ⊓ R.sp v (mark y) a b = ⊥
  away {x} (hx : Admit r D x) {δ : Digits} (hd : 0 ≤ δ) (hq : δ v.p = 0)
      (h : (r.phase v).cost x + δ.total ≤ W) (a b) :
    R.sp v (mark x) a b ⊓ R.sp v (digits δ) a b = ⊥
  own {x l b} (hx : Admit r D x) (hb : 0 ≤ b) (hf : (r.phase v).Full b x)
      (hl : x.Above l) (h : (r.phase v).cost x ≤ W) :
    let w := b * ((r.phase v).L / (r.phase v).e)
    Match (fun t => R.sp v (mark (x.scale t))) (fun t => R.sp v (digit v.p (t*w))) (w * exp l)
  wedge : ∃ bend, ChamberLaw r D W Q mark bend

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
