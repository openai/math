module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Basin
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pack
public import OAI.NumberTheory.Langlands.Layout.Stitch
public import OAI.NumberTheory.Langlands.Layout.Carves
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Settings
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Wild
public import OAI.NumberTheory.Langlands.FinPlace.Phase

/-!
# Sparse incidence

Interface `Theorem`.

At a station (width H) in a diagram, using the slab on the base window:

* High sides are meshes upstairs (fine labels), required saturated at a layout
  field K₁. Slot packs (individual jets at the marked place) have low defect;
  see also `PackingAPI` for stronger and local facts.
* Low sides are indexed just by a coarse label (K₀). They have layouts independent
  of high partner, with a common tap scale M. Their vertices are K₁-labels.
* A high-low pair has a common refinement satisfying a Frobenius constraint;
  on the high side we compare after grouping to K₁-labels (with cells).
  One can additionally ban any number of primes, paying a log(q)/q penalty.
* Age prefixes and (independently) sums of cells are nearly blockwise on
  low layouts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse

open Real Incidence Restr

variable {K F K₀ K₁ : GField} {ι : Type}

/-- Saturation of a mesh at K₁. -/
def Saturated (h : K₁ ≤ K) (Q : Meshed K.G ι) : Prop :=
  ∀ a a', GField.res h a = GField.res h a' → (a ∈ Q.S ↔ a' ∈ Q.S)

/-- Grouping that factors through projected labels and cells. -/
def Groups (h : K₁ ≤ K) (Q : Meshed K.G ι) {κ : Type} (tag : Q.Vert → κ) : Prop :=
  ∀ i j, i.1 = j.1 → GField.res h (Q.label i) = GField.res h (Q.label j) → tag i = tag j

/-- Edge condition, high slot to low label, with Frobenius witness. -/
def Link (bad ban : Finset Nat.Primes) (h : K₁ ≤ K) (Q : Meshed K.G ι)
    (a : K₁.G) (i : Q.Vert) : Prop :=
  ∃ w : FinPlace K₁,
    w.p ∉ bad ∧ w.p ∉ ban ∧
    -Q.I.hi ≤ logPrime w.p ∧ logPrime w.p ≤ -Q.I.lo + 1 / 16 ∧
    GField.res h (Q.label i) = w.arFrob ℚ * a

/-- Fee if banning further primes. -/
def fee (T H : ℝ) (K₀ : GField) (ban : Finset Nat.Primes) : ℝ :=
  H / T + H * (10000 * lowOrder K₀) * ∑ p ∈ ban, logPrime p / p.val

@[simp] theorem fee_empty (T H : ℝ) (K₀ : GField) : fee T H K₀ ∅ = H / T := by simp [fee]

variable (r : Request K F)
variable {C : Ac} [Abel C] [Measured C]

/-- Sparse conclusions, for a single high mesh against all low partners.
We permit a station parameter rather than fixing width and hub expressions
definitionally. -/
structure Works [Fintype ι]
    (D : Diagram C r.V r.A K.G) (bad : Finset Nat.Primes) (v : r.V)
    (T M : ℝ) (h₀ : K₀ ≤ K₁) (h : K₁ ≤ K) (z : Station r.A) (Q : Meshed K.G ι) :
    Prop where
  slot_defect : ((D.loc v).slotLayout z Q (r.base v) (r.top v)).defect (len C) ≤ z.H / T
  low (g) : ∃ L, Basin r D v z.x T M h₀ h g L
  stitch {g L} (hL : Basin r D v z.x T M h₀ h g L)
      {κ : Type} {tag : Q.Vert → κ} (hp : Groups h Q tag) (ban : Finset Nat.Primes) :
    L.Stitch (len C) (((D.loc v).slotLayout z Q (r.base v) (r.top v)).map tag)
      (fun a j => ∃ i, tag i = j ∧ Link bad ban h Q a i) (fee T z.H K₀ ban)
  age {g L} (hL : Basin r D v z.x T M h₀ h g L)
      {s} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    L.Carves (len C) ((D.loc v).age z Q (r.place v).phaseData (r.base v) (r.top v) s)
      (z.H / T)
  cells {g L} (hL : Basin r D v z.x T M h₀ h g L) (u : Set ι) :
    L.Carves (len C) ((D.loc v).cells z Q (r.place v).phaseData (r.base v) (r.top v) u)
      (z.H / T)

/-- Requirements on request and exclusion, at scale T. -/
structure Setup (T : ℝ) (bad : Finset Nat.Primes) : Prop where
  request : r.Valid
  anchor : logPrime r.anchor ≤ T
  primes : need K T ⊆ r.primes
  unram : ∀ p, p ∉ bad → (FinPlace.ratEquiv.symm p).Unram K
  bad_anchor : r.anchor ∈ bad
  bad_card : (bad.card : ℝ) ≤ T

/-- Law at a diagram with distinguished wild place. -/
def Service (D : Diagram C r.V r.A K.G) (T : ℝ) (bad : Finset Nat.Primes)
    (v : r.V) : Prop :=
  ∀ ⦃K₀ K₁ : GField⦄ (h₀ : K₀ ≤ K₁) (h : K₁ ≤ K),
    lowOrder K₀ ≤ T → log (NumberField.rootDiscr K₁) ≤ T →
    ∀ ⦃z : Station r.A⦄, z.Ok r.world v →
      ∀ ⦃M⦄, Size T z.H M →
      ∀ ⦃ι : Type⦄ [Fintype ι] ⦃Q : Meshed K.G ι⦄ ⦃f k⦄,
        Q.Sheet (r.place v).phaseData f k → Fits T z.H M Q →
        (r.place v).phaseData.ContactLE Q.S T → Saturated h Q →
        Works r D bad v T M h₀ h z Q

/-- A sufficient threshold. -/
def Threshold (c : ℝ) : Prop :=
  ∀ ⦃K F : GField⦄ ⦃r : Request K F⦄ ⦃T : ℝ⦄, c ≤ T →
    ∀ ⦃bad⦄, Setup r T bad →
    ∀ ⦃C : Ac.{0}⦄ [Abel C] [Measured C] ⦃D : Diagram C r.V r.A K.G⦄, D.Valid r.world →
    ∀ ⦃b⦄, D.Bounded r.world (r.budget b) → b ≤ T →
    ∀ ⦃v⦄, (D.loc v).Wild r.world v (r.place v).phaseData (r.world.n v) →
      Service r D T bad v

/-- Sparse incidence theorem. -/
def Theorem : Prop := ∃ c : ℝ, 2 ≤ c ∧ Threshold c

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse
