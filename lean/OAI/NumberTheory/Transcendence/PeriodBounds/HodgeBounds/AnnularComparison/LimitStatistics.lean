module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.Ideal

/-!
# LimitStatistics: the ideal measurements in the macroscopic limit

More on *Arithmetic estimates* Prop H.7 and the extensions following it, in
the one-threshold case (external reading at amplitudes 0 and T).
Statements.

* Signal measurements and estimates.
* Limit clauses for reading the estimates macroscopically.
* Classical entropy estimate for hot baseline.

Credits to the manuscripts and project (esp. D).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.LimitStatistics

open Real Equiv Filter _root_.Topology
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet

/-- Hot observation: the main labels and high external digits. -/
def seeHot [Digit] {I X Y : Type} (K : Region) (e : Y ≃ (I → Word K)) (c : ℤ)
    (z : X × Y) := (z.1, (cutExt K e c z.2).2)

/-- Width in play: high digits from cold, low digits from hot. -/
def length [Digit] (I : Type) [Finite I] (hot : Bool) (K : Region) (c : ℤ) : ℝ :=
  width (I → Word (cond hot (K.low c) (K.high c)))

section

variable [Digit] {I X Y : Type} [Fintype I] [Alphabet X] [Alphabet Y]

/-- Hot entropy assertions. Even if we read just the new main label
(or something finer). Permutation forward on the pair; for the
opposite direction apply this with the inverse permutation. -/
structure Glint (K : Region) (e : Y ≃ (I → Word K))
    (p : Perm (X × Y)) (N : ℕ) (c : ℤ) : Prop where
  /-- Main input and transformed main label together determine external
  up to ≤N possibilities. Explicit encoding by an additional label of
  ≤N possibilities, depending only on the external input. -/
  ambiguity : ∃ (B : Type) (tag : Y → B), Finite B ∧ Nat.card B ≤ N ∧
    ∀ (x : X) (y y' : Y), (p (x,y)).1 = (p (x,y')).1 → tag y = tag y' → y = y'
  rate {Z : Type} (new : X × Y → Z) (h : Refines new (fun z => (p z).1)) :
    0 ≤ length I true K c - (unif _).CE new (seeHot K e c) ∧
    length I true K c - (unif _).CE new (seeHot K e c) ≤ log N

end

/-- Classical hot claim. -/
def Heat : Prop :=
  ∀ [Digit] {I X Y A : Type} [Fintype I] [DecidableEq I] [Alphabet X] [Alphabet Y]
    {K : Region} {m : X ≃ (I → Word K) × A} {e : Y ≃ (I → Word K)}
    {p : Perm (X × Y)} {N : ℕ},
    Made true K m e p N → ∀ c, Glint K e p N c

/-- Single tangent displacement estimate. In signal units. w = active
width, a = external length, s = tangent displacement. -/
structure ArchEmbedding (d N : ℕ) (k w a s : ℝ) : Prop where
  size : a = √(w / log k)
  side : a ^ 2 = w / log k
  nonneg : 0 ≤ s
  upper : s ≤ 2 * a
  lower : √2 * a ≤ s + idealFrac d N k

/-- Tangent rectangle estimate. e = twice the one-site classical
conditional entropy divided by log k. -/
structure Sightglass (d N : ℕ) (H J k w a e s : ℝ) : Prop where
  size : a = √(w / log k)
  nonneg : 0 ≤ s
  gain : 0 ≤ e
  upper : s ≤ (2 + H + J) * a
  lower : √((H ^ 2 + J ^ 2) * a ^ 2 + e) ≤ s + Rect.blur a (idealFrac d N k)

universe u

/-- Macroscopic clauses. -/
structure Horizon : Prop where
  shift {ι : Type u} (l : Ultrafilter ι) (d N : ℕ) {k w a s : ι → ℝ}
      (hk : Tendsto k l atTop)
      (hw : ∃ B, ∀ᶠ i in (l : Filter ι), w i / log (k i) ≤ B)
      (h : ∀ᶠ i in (l : Filter ι), ArchEmbedding d N (k i) (w i) (a i) (s i)) :
    ∃ A S, Tendsto a l (𝓝 A) ∧ Tendsto s l (𝓝 S) ∧ 2 * A ^ 2 ≤ S ^ 2 ∧
      Tendsto (fun i => w i / log (k i)) l (𝓝 (A ^ 2)) ∧
      -- Also for hot entropy (rate bounds):
      ∀ v : ι → ℝ, (∀ᶠ i in (l : Filter ι),
        0 ≤ w i - v i ∧ w i - v i ≤ log N) →
        Tendsto (fun i => v i / log (k i)) l (𝓝 (A ^ 2))
  cross {ι : Type u} (l : Ultrafilter ι) (d N : ℕ) (H J : ℝ) {k w a e s : ι → ℝ}
      (hk : Tendsto k l atTop)
      (hw : ∃ B, ∀ᶠ i in (l : Filter ι), w i / log (k i) ≤ B)
      (h : ∀ᶠ i in (l : Filter ι), Sightglass d N H J (k i) (w i) (a i) (e i) (s i)) :
    ∃ A E S, Tendsto a l (𝓝 A) ∧ Tendsto e l (𝓝 E) ∧ Tendsto s l (𝓝 S) ∧
      E ≤ S ^ 2 - (H ^ 2 + J ^ 2) * A ^ 2

/-- Tangent measurement clauses. -/
class Scale : Prop extends OperatorBounds where
  line [Digit] {I X Y A : Type} [Fintype I] [DecidableEq I] [Alphabet X] [Alphabet Y]
    {F : ThermalInput} (hl : FlagTests.FlagTemplateLaws F.C) (hk : 1 < F.k)
    {K : Region} {m : X ≃ (I → Word K) × A} {e : Y ≃ (I → Word K)}
    {n : ℕ} {S : Safe F.C.mood}
    {p : ∀ i, Perm (Rect.ax (F.page n X) (F.page n Y) S i)}
    {hot : Bool} {N : ℕ}
    (hp : Paint F n S p (fun σ => Made hot K m e σ N))
    (c : ℤ) {T : ℝ} (hT : 0 < T) :
    let x := F.stepRead n (cutExt K e c) 0 T
    let bm := anchor F (F.page n X) hot T
    let be := anchor F (F.page n Y) hot T
    ArchEmbedding (Nat.card I) N F.k (length I hot K c) (dist be x / uSig F.k n T)
      (Rect.tanShift p bm x (hallO F.C S) / uSig F.k n T)
  cross [Digit] {I X Y A : Type} [Fintype I] [DecidableEq I] [Alphabet X] [Alphabet Y]
    {F : ThermalInput} (hl : FlagTests.FlagTemplateLaws F.C) (hk : 1 < F.k)
    {K : Region} {m : X ≃ (I → Word K) × A} {e : Y ≃ (I → Word K)}
    {n : ℕ} {S : Safe F.C.mood}
    {p q : ∀ i, Perm (Rect.ax (F.page n X) (F.page n Y) S i)}
    {N : ℕ}
    (hp : Paint F n S p (fun σ => Ready K m e σ N))
    (hq : Paint F n S q (fun σ => Ready K m e σ N))
    (c : ℤ) {T H J : ℝ} (hT : 0 < T) (hH : 2 ≤ H) (hJ : 2 ≤ J)
    (g : Perm X) :
    let x := F.stepRead n (cutExt K e c) 0 T
    let xh := F.stepRead n (cutExt K e c) 0 (H * T)
    let xj := F.stepRead n (cutExt K e c) 0 (J * T)
    Sightglass (Nat.card I) N H J F.k (length I false K c)
      (dist (hallO _ _) x / uSig F.k n T) (entropyGain F.k (mainObs K m c) g)
      (Rect.tanCross p q (rowMap (pageLen F.B n) g) (hallO _ _) x xh xj (hallO F.C S) /
        uSig F.k n T)

-- Backing: relabeling is pointed at Q.
-- Adapts AuxiliaryCompletion.perm_origin in MetricCompletion.ReferenceChoice.
lemma permQ [OperatorBounds] {ι : Type} {C : PriceSystem ι} {X Y : Safe C.mood}
    (e : ∀ i, X i ≃ Y i) :
    run (AdmissibleGate.perm e) (hallO C X) = hallO C Y := by
  apply Zone.ext
  rw [Hall.val_run]
  exact (DisplacementTheory.ok C).fixes (AdmissibleGate.twist (AdmissibleGate.perm e))
    (.of_on (.of_forall fun _ => .perm _)) (.of_on (.of_forall fun _ => .perm _))

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.LimitStatistics
