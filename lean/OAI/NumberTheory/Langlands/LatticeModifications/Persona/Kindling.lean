module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.OpenTill.Till
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Levy
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Profit
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Knapsack.Ascend
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow.Lit
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Flash
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Manifest.Cakes
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Alias
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Tempo
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Charter.Solstice

/-!
# Kindling and consistent remuneration

The change-of-choice mechanism used to guarantee quotes can also
keep remuneration invariant. Use to start the ignition for the
constant term. This helps earn Green (polynomial bills along
width lines), before any flash. To flash, reduce to
lighting display chips on larger guarding kits.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

set_option autoImplicit false
open LatticeModifications Lander Author Clearance
open ArithmeticShtukas Latitude Mountain
open Iris DG Supply PIT Cache Sweep Probe Emission
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {V : Vox R p C} {x : Tape P V}
  {b : Album x U}
  [Serre.Available.{0}] [MintLaw] [RoofLaw] [PricingAPI]

abbrev manifest (a : Persona b y) (o : Thermo a.twin) (r : b.Streets)
    (k : Knapsack)
    (wx : Award (b.crew r) U a.m a.twin.fx l.Weight)
    (wy : Award (b.crew r) U a.m a.twin.fy l.Weight) :
    Manifest l (o.dialX (a.perch r k)) (o.dialY (a.perch r k)) :=
  ⟨o.pack k (b.crew r) U a.m a.grant, wx k.X, wy k.Y⟩

variable {a : Persona b y} {d : Dealer S} {D : Domain S.clock}
  {o : Thermo a.twin} {r : b.Streets}
  (h : a.OpenTill d D o r) {k : Knapsack} {τ : Mountain.Task (Worth.Mask S)}
include h

open Mizzle MGL
variable {A : Set (AutoSpace S.n F)} {N : Set (Offset S.n F)}
  {toll : ℝ}
  {wx : Award (b.crew r) U a.m a.twin.fx l.Weight}
  {wy : Award (b.crew r) U a.m a.twin.fy l.Weight}

section

lemma OpenTill.agreeX [CharterLaw] (ok : k.Sound) (fees : Levy o.X l.bank toll wx)
    (τ : Mountain.Task (Worth.Mask S)) (pos : 0 < τ.a)
    (pm : 0 < Worth.mass τ.mask τ.mask) (t : ℚ) {v v' : ℚ}
    (e : v - τ.label = v' - t)
    {f g} (hf : f ∈ (o.gift (a.perch r k) (a.grant τ) τ).T v)
    (hg : g ∈ (o.gift (a.perch r k) (a.grant τ) {τ with label := t}).T v')
    {w} (hw : l.Bank w) (z) :
    wx k.X w (f.tgt.ob z) = wx k.X w (g.tgt.ob z) := by
  have peak := (h.positive_charter τ pos pm).apex (τ' := {τ with label := t})
    (h.positive_access τ pos pm) ok
    (h.positive_access {τ with label := t} pos pm) rfl rfl e hf hg
  have edge := ok.toFits.edge
  exact wage_apex peak (fees.grow edge w hw)
    ((fees.allowance _ edge.tgt).charge hw) z

variable [CanvasLaw] [DayLaw] [CastLaw] [Forge.DialLaw]

lemma OpenTill.agreeY [CharterLaw] (ok : k.Sound) (fees : Levy o.Y l.bank toll wy)
    (τ : Mountain.Task (Worth.Mask S)) (pos : 0 < τ.a)
    (pm : 0 < Worth.mass τ.mask τ.mask) {v : ℚ}
    {f g} (hf : f ∈ (o.gift (a.perch r k) (a.grant τ) τ).S v)
    (hg : g ∈ (o.gift (a.perch r k) (a.grant τ) τ).S v)
    {w} (hw : l.Bank w) (z) :
    wy k.Y w (f.tgt.ob z) = wy k.Y w (g.tgt.ob z) :=
  wage_iso ((fees.allowance _ ok.y).charge hw)
    ((h.positive_charter τ pos pm).uniqueS (h.positive_access τ pos pm) ok hf hg) z

variable [KiteAPI]

lemma OpenTill.spin [Price.Brody] (ok : k.Sound) (pτ : τ.Priced S) :
    (o.dialX (a.perch r k)).Spins o.d := by
  have hp := h.permit ok pτ
  obtain ⟨u, -⟩ := o.satellite _ hp.validAt τ
  have rd := (hp.kite u).x
  exact (KiteAPI.wave_sound _ rd rd.rod.some).spins

variable [HaveLocale] [PinionAPI] [Price.Brody] [CharterLaw]

/-- Green at every label from measurements and water; also retain
the spins and bounds used to earn it. The kit needn't be rich. We ask for
one thick mask witness as a way to obtain spins. -/
lemma OpenTill.green [WaterAPI] [SpritzerAPI] (ok : k.Sound)
    (lx : Levy o.X l.bank toll wx) (ly : Levy o.Y l.bank toll wy)
    (cal : (a.manifest o r k wx wy).MeasuredOn N)
    (water : ∀ t, Watered N (o.pack k (b.crew r) U a.m a.grant) t)
    (Ω₀ : Worth.Mask S) (thick₀ : Thick N Ω₀) :
    let X := o.dialX (a.perch r k)
    (∀ t, ((a.manifest o r k wx wy).field t).Green N) ∧
    X.Spins o.d ∧
    (∀ w, l.Bank w → (X.price UpperHalfPlane.I).BddCharge (wx k.X w)) := by
  intro X
  have fx := lx.allowance _ ok.x
  have fy := ly.allowance _ ok.y
  let m := a.manifest o r k wx wy
  have bound w (hw : l.Bank w) : (X.price UpperHalfPlane.I).BddCharge (wx k.X w) :=
    { charge := fx.charge hw
      bound := ⟨_, mul_nonneg (le_max_right toll _) (norm_nonneg _),
        (fx.mono (le_max_left _ _)).bound hw⟩ }
  have spin : X.Spins o.d := by
    let τ : Mountain.Task _ := ⟨1, 0, Ω₀⟩
    exact h.spin ok (τ.sold_iff.mpr ⟨⟨zero_lt_one, le_rfl⟩, thick₀⟩).1
  refine ⟨fun t => SpritzerAPI.green (m.fresh fx fy ⟨_, spin⟩ water cal ?_ t), spin, bound⟩
  obtain ⟨bid, cb⟩ := Contract.exists_bid h.coverage h.weathered.ordered.domain p
  let j := bid.threshold o.card
  refine m.ignited (r := o.d) (height := fun s => o.card.height s) j cb.good
    (h.weathered.ordered.meter h.positive) bound (fun _ _ => (h.smelt ok cb).hot) ?_ ?_
  · intro Ω thick δ pos n u iu
    let τ : Mountain.Task _ := ⟨u, 0, Ω⟩
    have pτ := (τ.sold_iff.mpr ⟨iu, thick⟩).1
    exact ⟨(h.charter _ pτ).rate, h.smolders ok cb pτ rfl pos n le_rfl⟩
  · intro Ω thick u iu t _ _ f hf
    let τ : Mountain.Task _ := ⟨u, 0, Ω⟩
    let τ' := {τ with label := t}
    have pτ := (τ.sold_iff.mpr ⟨iu, thick⟩).1
    have hv : o.High τ' (t + j * u) :=
      add_le_add_right (mul_le_mul_of_nonneg_right (bid.bar_lt o.card).le iu.1.le) _
    obtain ⟨g, hg⟩ := (h.permit ok (pτ.label t)).nonempty_T hv
    have e : j * u - τ.label = t + j * u - t := by simp [τ]
    exact ⟨rfl, g, hg, fun _ hw v => (h.agreeX ok lx τ pτ.1.1 pτ.2 t e hf hg hw v).symm⟩

end

variable [HaveLocale] [CharterLaw]

/-- Igniting the bare beacon suffices at label zero, on larger guarding kits. -/
lemma OpenTill.flashes [EnlargeLaw] [BareLaw]
    (ok : k.Sound) (rich : k.Rich) (lx : Levy o.X l.bank toll wx)
    (light : ∀ m : Set ℕ, k.Pass m → ∀ W ⊆ A, ∀ chip : l.Till W,
      ∀ τ, Mountain.Task.Sold S N τ → τ.label = 0 → ∀ v, o.High τ v →
        let j := k.ascend m
        let u := o.gift (a.perch r j) (a.grant τ) τ
        ∃ g ∈ u.T v, ∃ money_bound, ∃ s ≤ 7 / 16,
          Glow.Lit (heights (o.dialX (a.perch r j))) S.summerGrid.g
            (cashBow τ.mask g) u.rate (wx j.X (l.chip W chip)) s money_bound) :
    (a.manifest o r k wx wy).Flashes A N := by
  obtain ⟨m, pass⟩ := (show k.Reserved from ⟨ok, rich⟩).pass
  let j := k.ascend m
  have edge : k.X.Edge j.X :=
    ⟨ok.x, pass.ascend.x, Set.Subset.rfl, Set.Subset.rfl,
      ok.x.rolesTest.mono (Set.subset_inter Set.Subset.rfl Set.subset_union_left)⟩
  rintro π τ sold _ ⟨W, Wsub, chip, c, rfl⟩ v f hf
  let τ' := {τ with label := 0}
  have sold' : τ'.Sold S N := sold.label _
  have hv : o.High τ' (v - τ.label) := by
    have hh : o.High τ v := ((o.mem_T_iff _ _ _).mp hf).1
    change 0 + o.card.bar * τ.a ≤ _
    rw [zero_add]
    exact le_sub_iff_add_le'.mpr hh
  obtain ⟨g, hg, _, _, hs, lit⟩ := light m pass W Wsub chip τ' sold' rfl _ hv
  have ch := h.charter τ sold.1
  have bb := bareBeacon_project lit le_rfl ch.rate.le hs π c
  -- Pull down, identifying payment first.
  let w := l.chip W chip
  have money :
      π ∘ (wx k.X (c • w)) =
        (fun z => π (c * wx j.X w z)) ∘
          (k.X.grow j.X (b.crew r) U a.twin.fx a.m).obj := by
    have hw : w ∈ l.bank := FieldSetup.Scope.chip_bank chip
    funext z
    rw [Function.comp_apply, (lx.allowance _ ok.x).smul hw c z, lx.grow edge w hw z]
    rfl
  apply (congrArg (fun z => BareBeacon (heights (o.dialX (a.perch r k))) _ _ z _) money).mpr
  exact ch.flash (τ' := τ') (h.access sold.1) ok pass.ascend rfl edge
    (h.access sold'.1) rfl rfl (sub_zero _).symm hf hg bb

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
