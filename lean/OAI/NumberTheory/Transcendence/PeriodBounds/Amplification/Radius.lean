module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.AmplifiedCompletion
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Policy

/-!
# Slot types: how finely must one specify an auxiliary register?

For amplification with C's auxiliary register allowance and
D's, can take the growth bounds uniformly on all indices or
only along the ultrafilter.

Here we furnish the needed `Nook`s. The slots can even just
represent each uniformly allowed *dimension*, without having
to literally include some of the registers; they still suffice
to recover the whole of AuxiliaryCompletion by stabilization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply
open OAI.NumberTheory.Transcendence.Schanuel Circuit
open Filter

/-- Evacuating an auxiliary register. -/
class Evac : Prop where
  evacuate {ι : Type} [OperatorBounds] (C : PriceSystem ι)
    (X A B : Safe C.mood) (h : A.dim =ᶠ[C.U] B.dim)
    (z : Hall C (X ◇ A)) :
    ∃ (g : A ◇ B ⇝ B ◇ A) (y : Hall C (X ◇ B)),
      run g (hallO C A ⊠ hallO C B) = hallO C B ⊠ hallO C A ∧
      run (assocG ⨟ idG ⨷ g ⨟ invG assocG) (z ⊠ hallO C B) = y ⊠ hallO C A

variable {ι : Type} {m : ValuedScale ι}

/-- The slot types recover the dimensions (up to eventual equality)
of an allowed register. -/
def Models {D : Type 1} (r : D → Safe m) (A : Safe m) : Prop :=
  ∃ d : D, A.dim =ᶠ[m.U] (r d).dim

variable {D : Type 1}

structure Replicates (r : D → Safe m) (S : Mask (Safe m)) : Prop where
  ok (d : D) : S.ok (r d)
  spans {A : Safe m} (h : S.ok A) : ∃ B : Safe m, Generates r B ∧ A.dim =ᶠ[m.U] B.dim

def Replicates.nook [OperatorBounds] [Stabilize.{1,1}] [Evac] (C : PriceSystem ι)
    {r : D → Safe C.mood} {S : Mask (Safe C.mood)}
    (hr : Replicates r S) : Nook C S where
  Radius := generated r
  cat := Catalog.free r
  le := generated_le hr.ok
  onto X := by
    intro x
    refine ⟨⟨x.view, ?_⟩, rfl⟩
    intro ε h
    obtain ⟨A,ha,z,d⟩ := x.admits h
    obtain ⟨B,hb,e⟩ := hr.spans ha
    obtain ⟨g,y,hg,hy⟩ := Evac.evacuate C X A B e z
    refine ⟨B,hb,y,?_⟩
    have hz := (gallery C).extend x.view (hallO C A) z (hallO C B) g
    have k : run (assocG ⨟ idG ⨷ g) (z ⊠ hallO C B) =
        run assocG (y ⊠ hallO C A) := by
      rw [← hy]
      repeat rw [run_seq]
      rw [run_inv']
    rw [hg, k] at hz
    rw [Gallery.send_run, Gallery.send_pack, Gallery.send_pack,
        ← run_assoc, dist_run, dist_pack_right] at hz
    exact hz.trans_lt d

def param (m : ValuedScale ι) (i) := max 1 (((m.step i)⁻¹)^2)

/-- Polynomial dimension, uniformly on **all** indices. -/
def Slow (A : Safe m) : Prop :=
  ∃ (k : ℕ) (c : ℝ), 1 ≤ c ∧ ∀ i, A.dim i ≤ c * param m i ^ k

lemma poly_iff (A : Safe m) :
    (Mask.poly m).ok A ↔ ∃ (k : ℕ) (c : ℝ), 1 ≤ c ∧
      ∀ᶠ i in m.U, A.dim i ≤ c * param m i ^ k := by
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k,1,le_rfl,?_⟩
    filter_upwards [h, m.step_grows.eventually (eventually_ge_atTop 1)] with i hi hi'
    rw [one_mul]
    exact hi.trans (pow_le_pow_left₀ (zero_le_one.trans hi')
      ((le_self_pow₀ hi' (by decide : 2 ≠ 0)).trans (le_max_right ..)) k)
  · rintro ⟨k,c,_,h⟩
    apply ChargeScale.Polyn.of_pow (k := 2*k) (C := c)
    filter_upwards [h, m.step_grows.eventually (eventually_ge_atTop 1)] with i hi hi'
    rw [pow_mul, ← max_eq_right (one_le_pow₀ hi' (n := 2))]
    exact hi

lemma Slow.allowed {A : Safe m} (h : Slow A) : (Mask.poly m).ok A := by
  obtain ⟨k,c,hc,p⟩ := h
  exact (poly_iff A).2 ⟨k,c,hc,.of_forall p⟩

private lemma hush (A : Safe m) (p : ι → Prop) (h : ∀ᶠ i in m.U, p i) :
    ∃ B : Safe m, A.dim =ᶠ[m.U] B.dim ∧
      ∀ i, (p i ∧ Fintype.card (A i) = Fintype.card (B i)) ∨ Fintype.card (B i) = 1 := by
  classical
  let size i := if p i then Fintype.card (A i) else 1
  have : ∀ i, Nonempty (Fin (size i)) := fun i => ⟨⟨0, by unfold size; split <;> positivity⟩⟩
  let B := Safe.mkOf m (fun i => Fin (size i))
  have e i : Fintype.card (B i) = size i := Fintype.card_fin _
  refine ⟨B, ?_, fun i => ?_⟩
  · filter_upwards [h] with i hi
    simp [Presentation.Frame.dim, e, size, hi]
  · rw [e i]
    by_cases hi : p i <;> simp [size, hi]

theorem slow_rep {A : Safe m} (h : (Mask.poly m).ok A) :
    ∃ B : Safe m, Slow B ∧ A.dim =ᶠ[m.U] B.dim := by
  obtain ⟨k,c,hc,e⟩ := (poly_iff A).1 h
  obtain ⟨B,d,g⟩ := hush A _ e
  refine ⟨B, ⟨k,c,hc,fun i => ?_⟩, d⟩
  rcases g i with ⟨f,p⟩|p
  · simpa only [Presentation.Frame.dim, p] using f
  · rw [Presentation.Frame.dim, p, Nat.cast_one]
    exact one_le_mul_of_one_le_of_one_le hc (one_le_pow₀ (le_max_left ..))

section
variable [Digit]

theorem radix_iff (A : Safe m) :
    (Mask.radix m).ok A ↔
      (∀ i, Alphabet (A i)) ∧
      ∃ c, ∀ᶠ i in m.U, m.step i ^ 2 * Real.log (A.dim i) ≤ c := by
  constructor
  · rintro ⟨a,c,h⟩
    exact ⟨a,c+1,h.eventually (ge_mem_nhds (lt_add_one _))⟩
  · rintro ⟨a,c,h⟩
    exact ⟨a,_,Safe.hasRate_of_bound _ h⟩

theorem neat_rep {A : Safe m} (h : (Mask.radix m).ok A) :
    ∃ B : Safe m, (Mask.neat m).ok B ∧ A.dim =ᶠ[m.U] B.dim := by
  obtain ⟨a,c,h⟩ := (radix_iff A).1 h
  obtain ⟨B,d,g⟩ := hush A _ h
  refine ⟨B, ⟨fun i => ?_, max c 0, fun i => ?_⟩, d⟩
  · apply Alphabet.of_dvd (Y := A i)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    rcases g i with ⟨-,p⟩|p
    · rw [p]
    · rw [p]; exact one_dvd _
  · rcases g i with ⟨f,p⟩|p
    · apply le_max_of_le_left
      simpa only [Presentation.Frame.dim, p] using f
    · rw [Presentation.Frame.dim, p, Nat.cast_one, Real.log_one, mul_zero]
      exact le_max_right ..

end

private lemma model_of {r : D → Safe m} {A : Safe m} {p : Safe m → Prop}
    (f : ∀ B, p B → Models r B) (h : ∃ B, p B ∧ A.dim =ᶠ[m.U] B.dim) :
    ∃ B, Generates r B ∧ A.dim =ᶠ[m.U] B.dim := by
  obtain ⟨B,b,g⟩ := h
  obtain ⟨d,e⟩ := f B b
  exact ⟨_,.one d,g.trans e⟩

theorem replicates_poly (r : D → Safe m) (allow : ∀ d, (Mask.poly m).ok (r d))
    (poly : ∀ A, Slow A → Models r A) :
    Replicates r (Mask.poly m) :=
  ⟨allow, fun h => model_of poly (slow_rep h)⟩

theorem replicates_library [Digit] (r : D → Safe m)
    (allow : ∀ d, (Mask.library m).ok (r d))
    (poly : ∀ A, Slow A → Models r A)
    (bin : ∀ A, (Mask.neatTwo m).ok A → Models r A)
    (neat : ∀ A, (Mask.neat m).ok A → Models r A) :
    Replicates r (Mask.library m) where
  ok := allow
  spans {A} h := by
    change Mask.Library A at h
    induction h with
    | pol g => exact model_of poly (slow_rep g)
    | bin g => exact model_of bin (@neat_rep _ _ Mask.baseTwo _ g)
    | radix g => exact model_of neat (neat_rep g)
    | pair _ _ ih jh =>
      obtain ⟨B,b,e⟩ := ih
      obtain ⟨C,c,f⟩ := jh
      refine ⟨_,.pair b c, ?_⟩
      filter_upwards [e,f] with i ei fi
      rw [Presentation.Frame.dim_prod, Presentation.Frame.dim_prod, ei, fi]

/-- Choice of uniform or along-ultrafilter bounds (the dimension
predicate for radix slots remains pointwise a power of the digit). -/
inductive Range where
  | uniform | along

def poly (m : ValuedScale ι) (u : Range) (A : Safe m) : Prop :=
  match u with
  | .uniform => Slow A
  | .along => (Mask.poly m).ok A

def repertoire (p : Safe m → Prop) : {A // p A} → Safe m := Subtype.val

lemma poly_slow (u : Range) {A : Safe m} (h : Slow A) : poly m u A := by
  cases u
  · exact h
  · exact h.allowed

lemma poly_ok (u : Range) {A : Safe m} : poly m u A → (Mask.poly m).ok A := by
  cases u
  · exact Slow.allowed
  · exact id

lemma repertoire_models (p : Safe m → Prop) {A} (h : p A) : Models (repertoire p) A :=
  ⟨⟨A,h⟩,.refl _ _⟩

theorem c_supply (m : ValuedScale ι) (u : Range) :
    Replicates (repertoire (poly m u)) (Mask.poly m) :=
  replicates_poly _ (fun d => poly_ok u d.property)
    (fun _ h => repertoire_models _ (poly_slow u h))

section
variable [Digit]

def radix (m : ValuedScale ι) (u : Range) (A : Safe m) : Prop :=
  match u with
  | .uniform => (Mask.neat m).ok A
  | .along => (Mask.radix m).ok A

lemma radix_neat (u : Range) {A : Safe m} (h : (Mask.neat m).ok A) : radix m u A := by
  cases u
  · exact h
  · exact Mask.neat_le_radix _ h

lemma radix_ok (u : Range) {A : Safe m} : radix m u A → (Mask.radix m).ok A := by
  cases u
  · exact fun h => Mask.neat_le_radix _ h
  · exact id

/-- C's slots, also binary slots, also digit-power slots.
With digit 2 and v=w just poly and binary. -/
def stockroom (m : ValuedScale ι) (u v w : Range) (A : Safe m) :=
  poly m u A ∨ @radix _ Mask.baseTwo m v A ∨ radix m w A

theorem d_supply (m : ValuedScale ι) (u v w : Range) :
    Replicates (repertoire (stockroom m u v w)) (Mask.library m) := by
  apply replicates_library
  · rintro ⟨_,h|h|h⟩
    · exact Mask.Library.pol (poly_ok u h)
    · exact Mask.Library.bin (@radix_ok _ _ Mask.baseTwo v _ h)
    · exact Mask.Library.radix (radix_ok w h)
  · exact fun _ h => repertoire_models _ (.inl (poly_slow u h))
  · exact fun _ h => repertoire_models _ (.inr (.inl (@radix_neat _ _ Mask.baseTwo v _ h)))
  · exact fun _ h => repertoire_models _ (.inr (.inr (radix_neat w h)))

end

end OAI.NumberTheory.Transcendence.PeriodBounds.Supply

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Nook
open Supply OAI.NumberTheory.Transcendence.Schanuel Circuit

variable {ι : Type} [OperatorBounds] [Stabilize.{1,1}]

class Broad {C : PriceSystem ι} {S : Mask (Safe C.mood)} (L : Nook C S) : Prop where
  slow {A} (h : Slow A) : L.Radius.ok A

variable [Evac] (C : PriceSystem ι)

/-- Auxiliary registry using all polynomial types. -/
def bowl (u : Range) : Nook C (Mask.poly C.mood) :=
  (c_supply C.mood u).nook C

instance (u : Range) : Broad (bowl C u) where
  slow h := Generates.one (r := repertoire (poly C.mood u)) ⟨_,poly_slow u h⟩

variable [Digit]

/-- Shelf for `Mask.library`, including binary and digit slots,
with uniform or along-ultrafilter bounds. -/
def store (u v w : Range) : Nook C (Mask.library C.mood) :=
  (d_supply C.mood u v w).nook C

instance (u v w : Range) : Broad (store C u v w) where
  slow h := Generates.one (r := repertoire (stockroom C.mood u v w)) ⟨_,.inl (poly_slow u h)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Nook
