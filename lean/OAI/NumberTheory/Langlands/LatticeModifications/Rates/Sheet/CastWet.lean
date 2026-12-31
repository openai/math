module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.CastFlow
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Paint
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Gauge

/-!
# Shears at one site

The `Sheet.Feeds` condition is transport from one row to another.
Use it on lower triangular packets (Paper 4, `rates:coarse`).
Build two actions of such a brush: on the period lattices and on the
digits. Prove their compatibility.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet


open Matrix Period

variable {ρ : Type} {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev mark (X : Sheet p ι) := X.T.Λ.mark X.g X.b
abbrev Rel (X : Sheet p ι) := Period.Rel X.g X.b

variable {X Y : Sheet p ι} {a : ℚ}

lemma arch_zero : X.arch Y 0 = 0 := by simp [arch]

lemma arch_one : X.arch X 1 = 1 := by simp [arch]

namespace Feeds

lemma one (X : Sheet p ι) : X.Feeds X 1 := by
  constructor <;> simp

lemma zero (X Y : Sheet p ι) : X.Feeds Y 0 := by
  constructor <;> simp

omit [Fintype ι] in
lemma mapQ_scalar (K : Type*) [Field K] [CharZero K] (a : ℚ) :
    mapQ K (a • (1 : Matrix ι ι ℚ)) = (a : K) • 1 := by
  ext i j
  by_cases he : i = j <;> simp [he]

lemma mapQ_scalar_mulVec (K : Type*) [Field K] [CharZero K] (a : ℚ) (x : ι → K) :
    mapQ K (a • 1) *ᵥ x = a • x := by
  rw [mapQ_scalar, smul_mulVec, one_mulVec, Rat.cast_smul_eq_qsmul]

lemma arch_eq : X.arch Y a = X.T.Λ.transR Y.T.Λ (a • 1) := by
  simp [arch, transR, mapQ_scalar]

variable (h : X.Feeds Y a)

include h

lemma carryAway : X.T.Λ.CarryAway Y.T.Λ p (a • 1) := by
  intro q _ hq x hx
  rw [mapQ_scalar_mulVec]
  exact h.away q hq x hx

lemma carryG : Carries (mapQ _ (a • 1)) X.g Y.g := by
  intro x hx
  rw [mapQ_scalar_mulVec]
  exact h.g x hx

lemma carryB : Carries (mapQ _ (a • 1)) X.b Y.b := by
  intro x hx
  rw [mapQ_scalar_mulVec]
  exact h.b x hx

def lattice : X.mark.J →+ Y.mark.J :=
  (h.carryAway.atP h.carryG).mlMap

def digit : X.Rel →+ Y.Rel :=
  (relMap _ h.carryG h.carryB).toAddMonoidHom

lemma compat (x : X.mark.J) :
    Y.mark.digit (h.lattice x) = h.digit (X.mark.digit x) :=
  h.carryAway.mark_digit h.carryG h.carryB x

lemma lattice_val (x : X.mark.J) : (h.lattice x).val.1 = X.arch Y a *ᵥ x.val.1 := by
  rw [arch_eq, lattice]
  rfl

lemma digit_on {x : lat X.g} {y : lat Y.g} (hy : y.val = a • x.val) :
    h.digit (Period.digit X.g X.b x) = Period.digit Y.g Y.b y := by
  rw [digit, LinearMap.toAddMonoidHom_coe, relMap_digit]
  congr 1
  exact Subtype.ext ((mapQ_scalar_mulVec ..).trans hy.symm)

end Feeds

variable (v : ρ → Sheet p ι)

/-- A lower triangular brush acting on the packet. -/
structure Wet (l : ρ → ℕ) (B : Matrix ρ ρ ℚ) : Prop extends CastFlow l B where
  feeds (i j : ρ) : (v j).Feeds (v i) (B i j)

variable {v} {l : ρ → ℕ} {B : Matrix ρ ρ ℚ}

lemma Ready.wet {s : ℝ} {F : Swatch ρ ι} (h : Ready v s B F) (hc : CastFlow l B) :
    Wet v l B where
  toCastFlow := hc
  feeds i j := by
    rcases eq_or_ne i j with rfl|hne
    · rw [hc.diag]
      exact Feeds.one _
    rcases eq_or_ne (B i j) 0 with hb|hb
    · rw [hb]
      exact Feeds.zero ..
    exact h.feeds hne hb

namespace Wet

variable [Fintype ρ] (h : Wet v l B)

/-- The action on the period lattices. -/
def lattice : (∀ i, (v i).mark.J) ≃+ (∀ i, (v i).mark.J) :=
  h.toCastFlow.cast (fun i j => (h.feeds i j).lattice)
    (by
      intro i x e
      refine Subtype.ext <| Prod.ext ?_ rfl
      rw [Feeds.lattice_val, e, arch_one, one_mulVec])
    (by
      intro i j x e
      refine Subtype.ext <| Prod.ext ?_ rfl
      rw [Feeds.lattice_val, e, arch_zero, zero_mulVec]
      rfl)

/-- The action on the packet digit. -/
def digit : (∀ i, (v i).Rel) ≃+ (∀ i, (v i).Rel) :=
  h.toCastFlow.cast (X := fun i => (v i).Rel) (fun i j => (h.feeds i j).digit)
    (by
      intro i x e
      obtain ⟨x,rfl⟩ := digit_surjective x
      apply Feeds.digit_on
      rw [e, one_smul])
    (by
      intro i j x e
      obtain ⟨x,rfl⟩ := digit_surjective x
      rw [Feeds.digit_on (y := 0), map_zero]
      rw [e, zero_smul]
      rfl)

lemma lattice_val (x : ∀ i, (v i).mark.J) (i : ρ) :
    (h.lattice x i).val.1 = ∑ j, (v j).arch (v i) (B i j) *ᵥ (x j).val.1 := by
  rw [lattice, CastFlow.cast_apply]
  change ((v i).mark.J.subtype _).1 = _
  rw [map_sum, Prod.fst_sum]
  exact Finset.sum_congr rfl fun j _ => (h.feeds i j).lattice_val _

lemma digit_apply (y : ∀ i, (v i).Rel) (i : ρ) :
    h.digit y i = ∑ j, (h.feeds i j).digit (y j) := rfl

lemma compat (x : ∀ i, (v i).mark.J) (i : ρ) :
    (v i).mark.digit (h.lattice x i) = h.digit (fun j => (v j).mark.digit (x j)) i := by
  rw [lattice, CastFlow.cast_apply, digit_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => (h.feeds i j).compat _

end Wet

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.Sheet
