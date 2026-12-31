module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.FanColor
public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Arc
public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Berry
public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Sweep

/-!
# Reader earnings on a site

On- and off-axis amplitudes: rewriting from Ribbon earnings
with clock measured additively across any two supported faces.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open PIT Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall Mandate

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  (P : Site l y)

/-- Clock span at packed, then realified width. -/
def reach (G : Face) (x : Qty) : S.clock.Panel → ℝ :=
  P.span G (qr (G.pack x))

lemma reach_join {G G' : Face} (l : G ⊆ P.F) (r : G' ⊆ P.F)
    {x y : Qty} (hx : G.supports x) (hy : G'.supports y) :
    reach P P.F (x+y) = reach P G x + reach P G' y := by
  have aux {G : Face} (l : G ⊆ P.F) {x : Qty} (hx : G.supports x) :
      reach P P.F x = reach P G x := by
    rw [reach,← hx.extendTo_pack,← Face.extendTo_qr]
    exact P.feather_cover l _
  rw [← aux l hx,← aux r hy]
  unfold reach
  rw [map_add,map_add,map_add]

variable {s : Spire l}
  {t : EaglePath s} {Ω : Set (Offset S.n K)} {σ : Summit t Ω}
  {I : Type} {M : Machine I}
  (C : Course σ M) (m : Brocade t.air.shape) (U : Set t.D.A.D.Stone)

lemma Course.earn_eq (r : ℝ) (w : Qty) (j z : ℚ) {u : S.clock.Panel → ℝ}
    (hu : S.clock.span (C.horiz w) = u) :
    C.earn r m U w j z =
      r * (gross s j u - loss t.air m (leg t U) j u z) := by
  rw [← hu,mul_sub]
  rfl

lemma Course.earn_join (coherent : ∀ w, S.clock.span (C.horiz w) = reach P P.F w)
    {G G' : Face} (l : G ⊆ P.F) (k : G' ⊆ P.F)
    {x y : Qty} (hx : G.supports x) (hy : G'.supports y)
    (r : ℝ) (j z : ℚ) :
    C.earn r m U (x+y) j z =
      let u := reach P G x + reach P G' y
      r * (gross s j u - loss t.air m (leg t U) j u z) :=
  C.earn_eq _ _ _ _ _ _ ((coherent _).trans (reach_join _ l k hx hy))


open Peak Pillar
namespace Course
variable {C m U}
  {L : Lamps M} {b : Bool} {G : Face} {P : C.arena.Envelope L} {r : ℝ}

/-- Peak earnings on a slot crate, including its unary base cost bounds. -/
theorem Pays.pair [Serre.Available.{0}]
    (pay : C.Pays P r) (blanket : Blanket σ m)
    (zero : ∀ x j, m.discharge t.fan x 0 j = 0)
    (X : Crate t G) (dock : σ.Deck b X.Y C.i)
    (good : C.arena.m.IsRamp (C.ramp X dock))
    {c : m.Seal t.D.A.D} {n e} (price : m.Prices c n U X.Y e)
    (clopen : IsClopen U) (trade : m.Trade t.D.A c n)
    {ι : Type} {O : Orchard ι} {card : O.Prices X.Q} (valid : card.Good)
    {ray : ℚ → X.Q.Yaw} (raycost : ∀ z, X.Q.costs.cost (qr (ray z)) = (z : ℝ) • e)
    {d : ℚ} (pos : 0 ≤ d) :
    Hue card ray n ∧
    Duty C.arena (lease P) P.reader (C.earn r m U)
      (fun z => (C.ramp X dock).yaw (ray z))
      ((C.ramp X dock).yaw (beat X.Q (d * (n:ℕ)))) d :=
  ⟨⟨valid,e,raycost,(trade.eff price).effective,(trade.below price).effective⟩,
    pay.duty X dock blanket zero good price clopen ray _ pos raycost
      (by rw [cost_beat,Rat.cast_mul,Rat.cast_natCast])⟩

end Course
end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
