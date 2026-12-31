module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn.Sections.Section
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chart
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Engine
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Surface

/-!
# Stages with capacity

`Result`: simultaneous on actual charts from our packet construction.
For a finite list of tests we secure the capacity conclusion at every listed
parameter (including prices) already on a single chart.

Units: all lengths and heights raw; divide by K.d to compare with wild-contact.
Here `mass` and `cost` of order-w masks are already normalized and
match μ and ν there. Generic height is negative of AR degree.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
open Thick Packet AR
open scoped Ac

/-- Capacity test. -/
structure Test (K : GField) where
  W : ℝ -- horizontal width
  d : ℝ -- floor degree
  T : ℝ -- total depth
  w : ℝ -- order
  J : Band K.G
  S : ℝ
  m : ℝ -- intervals per label

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D}

structure Test.OK (t : Test K) : Prop where
  width : 0 ≤ t.W
  degree : 0 ≤ t.d
  total : 0 ≤ t.T
  order : 0 < t.w
  narrow : SFR.Narrow t.J t.S t.m

def Test.error (t : Test K) (c : ℝ) : ℝ :=
  SFR.error c t.W t.d t.T t.w t.S (NumberField.rootDiscr K) t.m

def Test.packet (t : Test K) (C : Chart A) (ν : Digits) :=
  C.mark ν (t.J.profile t.w)

abbrev Ledger (A : Source s Ω D) :=
  Boxes (fun v : r.V => v.val) A.ar

/-- Project a jet of a smaller order and smaller mask from the hub at μ to the
node at ν and read to sections there. Here u is ceiling, a is floors. -/
def reading (C : Chart A) (M : Ledger A) (μ ν : Digits)
    (v : r.V) (a : r.V → ℝ) (u : ℝ) (w' : ℝ) (J' : Band K.G) :
    Sb (M.box (C.row ν) a) :=
  let jet := A.ar.sp v.val (C.mark μ (J'.profile w')) (a v) u
  let proj := ((A.ar.win v.val).map (C.proj μ ν)).seg (a v) u
  (M.read v (C.row ν) a (a v) u).push ((M.base v).sub (proj.push jet))

/-- Capacity bounds for one test. -/
structure Earned (c : ℝ) (C : Chart A) (M : Ledger A) (t : Test K) : Prop where
  listed : t.w * logPrime r.anchor ≤ D
  /-- A common space of small rank containing even *all* indicated readings. -/
  joint {ν : Digits} (hν : FitsCut D ν) (hW : rest D ν = t.W)
      {a b : r.V → ℝ} (hab : a ≤ b)
      (hd : Boxes.degree (weights P) Subtype.val a = t.d)
      (hT : Boxes.dot (weights P) Subtype.val (b - a) = t.T) :
    ∃ U : Sb (M.box (C.row ν) a),
      rk U ≤ K.d * (t.W * cost t.w t.J + t.d * mass t.w t.J + t.error c) ∧
      ∀ {μ : Digits}, FitsCut D μ → μ ≤ ν → ∀ v {u w' J'}, u ≤ b v → 0 ≤ w' → w' ≤ t.w →
        J' ≤ t.J → reading C M μ ν v a u w' J' ≤ U
  /-- Pricing with x=d, y=T−d. -/
  price {ν : Digits} (hν : FitsCut D ν) (hW : rest D ν = t.W)
      (h : t.w * logPrime r.anchor ≤ t.W) (hk : t.d ≤ t.T) :
    ∃ U, -A.ar.d (C.row ν) U +
      ((t.d * gap U (t.packet C ν) + (t.T-t.d) * gap (t.packet C ν) U : ℝ) : EReal) ≤
      (K.d * (t.W * cost t.w t.J + t.error c) : ℝ)

def Result : Prop :=
  ∀ anchor : Nat.Primes, ∃ c : ℝ, 8 ≤ c ∧
    ∀ {K P : GField} (r : Request K P), r.anchor = anchor → r.Valid →
      ∀ (tests : Finset (Test K)) (d₀ : ℝ),
        ∃ (D : ℝ) (s : Press r) (L : Panel.Law Unit) (A : Source s Unit D)
            (C : Chart A) (M : Ledger A),
          d₀ ≤ D ∧ A.Good L ∧ C.Law ∧ Sections M ∧
          ∀ t ∈ tests, t.OK → Earned c C M t

open Filter in
def ForReels : Prop :=
  ∀ c₀ : ℝ, 1 ≤ c₀ → ∀ anchor : Nat.Primes, ∃ c : ℝ, 8 ≤ c ∧
    ∀ {K P : GField} {r : Request K P}, r.anchor = anchor →
      ∀ {Ω : Type} {L : Panel.Law Ω} (g : Reel r Ω), g.Ready L c₀ →
        ∀ tests : Finset (Test K), ∀ᶠ i in g.U.f,
          (∃ C : Chart (g.A i), C.Law) ∧
            (∃ M : Ledger (g.A i), Sections M) ∧
            ∀ (C : Chart (g.A i)) (M : Ledger (g.A i)),
              C.Law → Sections M → ∀ t ∈ tests, t.OK → Earned c C M t

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Earn
