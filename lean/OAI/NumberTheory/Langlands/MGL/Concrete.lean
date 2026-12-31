module

public import OAI.NumberTheory.Langlands.Plaque.Geo
public import OAI.NumberTheory.Langlands.MGL.AtPrime.Prime
public import OAI.NumberTheory.Langlands.Offset
public import OAI.MeasureTheory.Langlands.HaarProb
import OAI.NumberTheory.Langlands.MGL.Topology

/-!
# Concrete labels

Away-level changes are the noise. We give right actions through the
product at all places above one prime. Normalization uses volume 1 for
the level group; thus one should assume the prime is good
for the level to use the usual maximal-compact normalization at the donor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.MGL

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory

variable {n : ℕ} {F : Type} [Field F] [NumberField F] {p : Nat.Primes}

/-- Projection at a rational prime. -/
def primePart (p : Nat.Primes) : MGL n (Adele F) →* AtPrime n F p where
  toFun g v := eval v.1.toPlace g
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

lemma continuous_primePart (p : Nat.Primes) : Continuous (primePart (n := n) (F := F) p) :=
  continuous_pi fun v => continuous_eval v.1.toPlace

def factorsPrime (g : AtPrime n F p) : (v : Place F) → MGL n v.Comp
  | .infinite _ => 1
  | .finite v => if h : v.p = p then g ⟨v,h⟩ else 1


lemma eventually_factorsPrime (n : ℕ) (F : Type) [Field F] [NumberField F] (p : Nat.Primes) :
    ∀ᶠ v in cofinite, ∀ g : AtPrime n F p, factorsPrime g v ∈ maxK n v.Comp := by
  rw [Place.eventually_iff_finite]
  have h : {v : FinPlace F | v.p = p}ᶜ ∈ cofinite := by
    rw [mem_cofinite, compl_compl]
    exact FinPlace.finite_over F p
  filter_upwards [h] with v hv g
  change v.p ≠ p at hv
  rw [factorsPrime, dite_eq_right hv]
  exact Subgroup.one_mem _

def insertPrime : AtPrime n F p →* MGL n (Adele F) where
  toFun g := assemble (factorsPrime g)
    ((eventually_factorsPrime n F p).mono fun _ h => h g)
  map_one' := ext_eval fun v => by
    rw [map_one, eval_assemble]
    cases v <;> simp [factorsPrime]
  map_mul' g h := ext_eval fun v => by
    rw [map_mul, eval_assemble, eval_assemble, eval_assemble]
    cases v with
    | infinite => exact (one_mul _).symm
    | finite v =>
      by_cases hv : v.p = p <;> simp [factorsPrime,hv]

lemma eval_insertPrime (g : AtPrime n F p) (v : Place F) :
    eval v (insertPrime g) = factorsPrime g v := eval_assemble _ _ _

@[simp]
lemma primePart_insertPrime (g : AtPrime n F p) : primePart p (insertPrime g) = g := by
  funext v
  change eval (.finite v.1) _ = _
  rw [eval_insertPrime, factorsPrime, dite_eq_left v.property]

lemma continuous_insertPrime :
    Continuous (insertPrime (n := n) (F := F) (p := p)) := by
  refine continuous_iff_continuousAt.mpr fun g => tendsto_adelic_iff.mpr ⟨?_, ?_⟩

  · intro v
    simp_rw [eval_insertPrime]
    cases v with
    | infinite => exact tendsto_const_nhds
    | finite v =>
      by_cases h : v.p = p
      · simpa only [factorsPrime,dite_eq_left h] using (continuous_apply ⟨v,h⟩).tendsto g
      · simp_rw [factorsPrime,dite_eq_right h]
        exact tendsto_const_nhds
  · simp_rw [eval_insertPrime]
    exact (tendsto_snd.eventually (eventually_factorsPrime n F p)).mono fun z h => h z.1

/-- The level is compact open in the finite factors. -/
structure LevelOK (b : Subgroup (MGL n (Adele F))) : Prop where
  le : b ≤ FinGL n F
  compact : IsCompact (b : Set (MGL n (Adele F)))
  isOpen : IsOpen ((b.comap (FinGL n F).subtype) : Set (FinGL n F))

/-- At a good prime the level includes the full maximal compact as factor. -/
structure PrimeOK (b : Subgroup (MGL n (Adele F))) (p : Nat.Primes)
    : Prop extends LevelOK b where
  max {g} : g ∈ b → primePart p g ∈ AtPrime.maxK n F p
  insert {x} : x ∈ AtPrime.maxK n F p → insertPrime x ∈ b

section

variable (n F p) (b : Subgroup (MGL n (Adele F)))

def awayK : Subgroup (MGL n (Adele F)) :=
  b ⊓ (primePart p).ker

open Classical in
def awayProb : Measure (awayK n F p b) :=
  if _h : CompactSpace (awayK n F p b) then haarProb _ else 0

variable {J : Type} [MeasurableSpace J]

def markGeo (vol : Measure J) : Plaque.Geo J (AutoSpace n F) (Offset n F) where
  μ := markMeasure n F
  ν := Offset.Haar n F b
  vol := vol
  V := awayK n F p b
  noiseMass := awayProb n F p b
  shift d g := (Offset.adel g)⁻¹ • d
  blur d k := k.val⁻¹ • d

end

variable {J : Type} [Group J]

open MulOpposite

/-- Right action by a rigidification of the marking group. -/
@[instance_reducible] def markAction (j : J →* AtPrime n F p) : MulAction Jᵐᵒᵖ (AutoSpace n F) where
  smul g d := (insertPrime (j g.unop))⁻¹ • d
  one_smul d := by
    change (insertPrime (j 1))⁻¹ • d = _
    simp
  mul_smul g h d := by
    change (insertPrime (j (unop (g*h))))⁻¹ • d =
      (insertPrime (j g.unop))⁻¹ • ((insertPrime (j h.unop))⁻¹ • d)
    rw [unop_mul,map_mul,map_mul,mul_inv_rev,mul_smul]

lemma insertPrime_commute (g : AtPrime n F p) {k : MGL n (Adele F)}
    (h : primePart p k = 1) : Commute (insertPrime g) k := by
  refine ext_eval fun v => ?_
  rw [map_mul,map_mul,eval_insertPrime]

  cases v with
  | infinite => simp [factorsPrime]
  | finite v =>
    by_cases hv : v.p = p
    · have : eval (.finite v) k = 1 := congrFun h ⟨v,hv⟩
      rw [this,mul_one,one_mul]
    · simp [factorsPrime,hv]

@[simp]
lemma primePart_ofArch (p : Nat.Primes) (g : ArchGL n F) :
    primePart p (ofArch g) = 1 := rfl

@[simp]
lemma arch_insertPrime (g : AtPrime n F p) : arch (insertPrime g) = 1 := rfl

lemma isEmbedding_insertPrime :
    Topology.IsEmbedding (insertPrime (n := n) (F := F) (p := p)) := by
  exact (show Function.LeftInverse (primePart p) insertPrime from primePart_insertPrime).isEmbedding
    (continuous_primePart _) continuous_insertPrime

end OAI.NumberTheory.Langlands.MGL
