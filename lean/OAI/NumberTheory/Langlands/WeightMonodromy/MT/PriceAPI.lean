module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Price

/-!
# Price rules

Interface to the ideal price theorems, Paper 7. Consumers take this
API for their bank. This is a Prop for modularity; its proof belongs
in separate implementation and closure modules.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Filter

variable {G : Geo finiteKit} {B : Bank}

/-- Realizes readings to within a given displacement error. -/
def Near {X : L} (x : State G X) (draw : X → Ω) (Q : Set (Test G)) (ε : ℝ) : Prop :=
  ∀ t ∈ Q, miss t.r x (t.f ∘ draw) ≤ ε

lemma Actual.near {X : L} {x : State G X} {draw : X → Ω}
    {Q : Set (Test G)} {ε : ℝ} (h : Actual x draw Q) (he : 0 ≤ ε) :
    Near x draw Q ε :=
  fun t ht => (sees_iff.mp (h t ht)).le.trans he

class PriceAPI (B : Bank) : Prop where
  /-- Logical implications apply on any assignment as height grows. -/
  near {b : Board} {Q R : Set (Test B.geo)}
    (hq : Supported b.slots Q) (hr : Supported b.slots R)
    (h : ∀ m, allTests B Q m → allTests B R m)
    {ε : ℝ} (he : 0 < ε) :
    ∃ η > 0, ∀ᶠ H in atTop, ∀ (X : AL) (x : State B.geo X.lab) (draw : X → Ω),
      Ready B b H x draw → Near x draw Q η → Near x draw R ε

  /-- Any residual realizing C on a tape is an upper bound. -/
  bound {δ : ℝ} (hδ : 0 ≤ δ) {b : Board} (T : Tape b.slots)
    {Q : Set (Test B.geo)} (hq : Supported b.slots Q)
    {C : Ctx B} (h : ∀ m, allTests B Q m → C m)
    {H : ℝ} {x : State B.geo T.A.lab}
    (ready : Ready B b H x T.draw) (actual : Actual x T.draw Q) :
    price δ C ≤ cost δ x - base B b H δ
  /-- Near-minimizers at all large heights. -/
  approx {δ : ℝ} (hδ : 0 ≤ δ) {b : Board} (T : Tape b.slots)
    {Q : Set (Test B.geo)} (hq : Supported b.slots Q)
    {C : Ctx B} {S} (hC : UsesCtx S C) (h : ∀ m, C m → allTests B Q m)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H in atTop, ∃ x : State B.geo T.A.lab,
      Ready B b H x T.draw ∧ Actual x T.draw Q ∧
      cost δ x - base B b H δ ≤ price δ C + ε
  nonneg {δ : ℝ} (hδ : 0 ≤ δ) (C : Ctx B) : 0 ≤ price δ C
  mono {δ : ℝ} (hδ : 0 ≤ δ) {C D : Ctx B} {S} (hC : UsesCtx S C)
    (h : ∀ m, C m → D m) :
    price δ D ≤ price δ C
  top {δ : ℝ} (hδ : 0 ≤ δ) : price δ (fun _ : Model B => True) = 0
  /-- Added cost, accounting for an earlier reading. -/
  promote {δ : ℝ} (hδ : 0 ≤ δ)
    {C D : Ctx B} {S} (hC : UsesCtx S C)
    {A : AL} {u r : Em B.geo A} (hu : Em.c B.geo A 0 ≤ u) (hr : u ≤ r)
    {f : Ω → A} {T} (hf : Uses T f)
    (earlier : ∀ m, C m → m.Read u f)
    (h : ∀ m, C m → m.Read r f → D m) :
    price δ D ≤ price δ C + (cap δ r - cap δ u)
  indep {δ : ℝ} (hδ : 0 ≤ δ)
    {C D : Ctx B} {S T} (hC : UsesCtx S C) (hD : UsesCtx T D)
    (disj : Disjoint S T) :
    price δ (fun m => C m ∧ D m) = price δ C + price δ D
  /-- Extract price D by making S hot, without losing a price L on S. -/
  decouple {δ : ℝ} (hδ : 0 ≤ δ)
    {C L D : Ctx B} {V S T}
    (hC : UsesCtx V C) (hL : UsesCtx S L) (hD : UsesCtx T D)
    (disj : Disjoint S T)
    (hl : ∀ m, C m → L m)
    (hd : ∀ m, C m → m.HotOn S → D m) :
    price δ L + price δ D ≤ price δ C
  /-- Price on one leaf from a formula for the join-with-rear capacity. -/
  fresh {δ : ℝ} (hδ : 0 ≤ δ)
    {A : AL} (i : ℕ) {s : Cut} (hs : MeasurableSet s)
    {r : Em B.geo A} (hr : Em.c B.geo A 0 ≤ r) {c : ℝ}
    (h : ∀ᶠ H in atTop,
       ∃ v, r ≤ v ∧ B.screen A sᶜ H ≤ v ∧
         (∀ w, r ≤ w → B.screen A sᶜ H ≤ w → v ≤ w) ∧
         cap δ v - cap δ (B.screen A sᶜ H) = c) :
    price δ (fun m : Model B => m.Read r (Paid.leaf i s A).eval) = c

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
