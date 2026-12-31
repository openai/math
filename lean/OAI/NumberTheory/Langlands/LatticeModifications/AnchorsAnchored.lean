module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solara.AnchorsReading
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.SilhouetteRegime

/-!
# Reading the width-change coefficient at every offset

Not to be confused with `Anchor` (singular).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Solara

open Solo Moray ArithmeticIntersections Arith Supply Wall Filigree AG AG.Space Emission KH _root_.CategoryTheory
open TraceCharge
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}
  [Serre.Available.{0}] [Reamp.{0}] [W.Installed] [Payroll W]
  (D : Daylight S) (r : Reservoir) (c : Census)
  (s : Siting W) (G₀ : Face) (K : Set S.clock.Color)
  [ChowBM s.roster.k] [Biv (Space s.roster.k)]
  [Good (pt s.roster.k)] [AG.Orientation s.roster.k]
  [MarkActionLaws s.roster.p s.roster.k s.roster.n s.roster.E]
  [ChainOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [TileOrientation s.roster.p s.roster.k s.roster.n s.roster.E]
  [WTProgram s.roster] [ChartChow s.roster.k]
  [MarkProper s.roster.p s.roster.k s.roster.n s.roster.E]

variable {Q : (s.g.shape s.g.base).Center} {J : Type} [Fintype J]
  (f : J → Segment Q)
  (C : Canvas (s.P.l.setting Unit)) (α : State s.g C)

/-- Record formula on *every* offset of this finite sum. The readings determine
the normalized width-change polynomial in any paid width deployment as below. If the
segments are on disjoint plaques we can issue a single such record on their union for
every shift; see `OperaAt.quest` / `OperaAt.skinny`, `Quest.seed_exists` and
`Quest.record_exists`. -/
structure Anchored : Prop where
  shifts (u : Offset S.n F) : ∃ v : J → S.FanMap, ∀ i, (f i).v.ShiftsTo (v i) u
  issued
    (disj : Pairwise fun i j => Disjoint ((f i).v.coin s.P.l) ((f j).v.coin s.P.l))
    {u} {v : J → S.FanMap} (shift : ∀ i, (f i).v.ShiftsTo (v i) u) :
    ∃ o, PaidAt D r s G₀ K (fun i => (f i).request) v o
  opera : OperaAt D r s G₀ K
  change (z : Visit s) (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
    {u} {v : J → S.FanMap} (shift : ∀ i, (f i).v.ShiftsTo (v i) u)
    {o} (pay : PaidAt D r s G₀ K (fun i => (f i).request) v o)
    {x x' : (z.foyerAt G₀).seed} (hx : Oriel.Ordinary x) (hx' : Oriel.Ordinary x')
    (same : x.1.val.width = x'.1.val.width)
    {y} (hy : 0 ≤ y)
    {δ} (hd : δ ∈ Set.Ioc 0 z.H)
    {W₁ W₀}
    {a : W₁ ⟶ (z.foyerAt G₀).ord mode x} {b : W₀ ⟶ (z.foyerAt G₀).ord mode x'}
    (ha : (z.foyerAt G₀).Rune (Finset.univ.sup o) mode x y δ a)
    (hb : (z.foyerAt G₀).Rune (Finset.univ.sup o) mode x' 0 δ b)
    (vol : ℝ) :
    z.invoiceAt G₀ k mode vol C α W₁ / (δ : ℂ) -
      z.invoiceAt G₀ k mode vol C α W₀ / (δ : ℂ) =
        priceCode (mid S) y / vol * ∑ i, (f i).reading C α u
  proxy (z : Dolly s G₀) {j} (hz : z.Authorizes j)
    (k : Caliber s.g c) {mode : Seal.Mode} (up : mode.up)
    {u} {v : J → S.FanMap} (shift : ∀ i, (f i).v.ShiftsTo (v i) u)
    {o} (pay : PaidAt D r s G₀ K (fun i => (f i).request) v o)
    {x x' : z.foyer.seed} (hx : Oriel.Ordinary x) (hx' : Oriel.Ordinary x')
    (same : x.1.val.width = x'.1.val.width)
    {y} (hy : 0 ≤ y)
    {δ} (hd : δ ∈ Set.Ioc 0 z.H)
    {W₁ W₀}
    {a : W₁ ⟶ z.foyer.ord mode x} {b : W₀ ⟶ z.foyer.ord mode x'}
    (ha : z.foyer.Rune (Finset.univ.sup o) mode x y δ a)
    (hb : z.foyer.Rune (Finset.univ.sup o) mode x' 0 δ b)
    (vol : ℝ) :
    ((z.H / vol) • z.salary hz k mode C α) W₁ / (δ : ℂ) -
      ((z.H / vol) • z.salary hz k mode C α) W₀ / (δ : ℂ) =
        priceCode (mid S) y / vol * ∑ i, (f i).reading C α u

variable {D r c s G₀ K} [HaveLocale]

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.RegimeAt.anchored (h : RegimeAt D r c s G₀ K)
    (stock : ∀ i, ∃ p Y, TraceCharge.Stock r s (f i).request p Y) :
    Anchored D r c s G₀ K f C α where
  shifts u := by
    choose v h using fun i => (f i).v.exists_shift s.P.l u
    exact ⟨v,h⟩
  issued disj {u} {v} shift := by
    have issued (i : J) : ∃ o, paidAt D r s G₀ K (f i).request (v i) o := by
      obtain ⟨p,Y,H⟩ := stock i
      obtain ⟨o,ho⟩ := h.fresh _ _ _ H.salon (v i)
      exact ⟨o,p,Y,H,ho⟩
    choose o ho using issued
    exact ⟨o,ho,fun i j ne => (shift i).disjoint_coin _ (shift j) (disj ne)⟩
  opera := h.toOperaAt
  change z k _ up _ _ shift _ pay _ _ hx hx' same _ hy _ hd _ _ _ _ ha hb vol := by
    refine ((h.width z k up C α).change pay hx hx' same hy hd ha hb vol).trans ?_
    exact congrArg (_ * ·) <| Finset.sum_congr rfl fun i _ =>
      ((f i).reading_eq C α (shift i)).symm
  proxy z _ hz k _ up _ _ shift _ pay _ _ hx hx' same _ hy _ hd _ _ _ _ ha hb vol := by
    refine ((h.widthProxy z hz k up C α).change pay hx hx' same hy hd ha hb vol).trans ?_
    exact congrArg (_ * ·) <| Finset.sum_congr rfl fun i _ =>
      ((f i).reading_eq C α (shift i)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Solara
