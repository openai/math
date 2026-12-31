module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar.Keys

/-!
# Semantic incidence

When the same hot result is read on two labels, their difference obeys
a silence condition. For a high endpoint this refers to reading the hot
complement; silence means the difference is in the image of the stack columns.
Here we define the conditions directly on semantic words.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar

open Noise Fwd

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {s : Setup E K} {υ I : Type} [Fintype υ]
  {ι : Type} [Fintype ι]
  {κ : Type} [Fintype κ]

variable (c : Calendar s υ I) [Fact c.Valid] [Thermal]

/-- A (stem) vector on the auxiliary wires. -/
abbrev StemVec (ι : Type) := ι → c.J

/-- One graph probe. -/
abbrev Pin (κ ι : Type) := c.Mark κ × c.StemVec ι

/-- Semantic register difference. -/
abbrev FieldCell (ι : Type) :=
  (υ → c.Atom) × (ι → c.Atom) × (ι → c.Atom)

/-- Apply a hot wire. -/
def listenPin (R : c.Keys κ) (p : c.Pin κ ι) : c.FieldCell ι →+ c.Atom where
  toFun z := c.listen R p.1 z.1 + ∑ i, star (p.2 i) • z.2.1 i
  map_zero' := by simp
  map_add' _ _ := by simp [smul_add, Finset.sum_add_distrib]; abel

/-- Write one column. -/
def speakPin (R : c.Keys κ) (p : c.Pin κ ι) : c.Atom →+ c.FieldCell ι where
  toFun t := (c.speak R p.1 t, fun i ↦ p.2 i • t, 0)
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp [smul_add]

theorem listenPin_eq (R : c.Keys κ) (p : c.Pin κ ι) (z) :
    c.listenPin R p z = c.listen R p.1 z.1 + ∑ i, star (p.2 i) • z.2.1 i := rfl

omit [Fintype ι] in
theorem speakPin_eq (R : c.Keys κ) (p : c.Pin κ ι) (t) :
    c.speakPin R p t = (c.speak R p.1 t, fun i ↦ p.2 i • t, 0) := rfl

variable {n m : Type} [Fintype n] [Fintype m]

def Silence (R : c.Keys κ) (b : Ori) (p : n → c.Pin κ ι) (z : c.FieldCell ι) : Prop :=
  match b with
  | .low => ∀ i, c.listenPin R (p i) z = 0
  | .high => ∃ t : n → c.Atom, ∑ i, c.speakPin R (p i) (t i) = z

def Sublist (p : n → c.Pin κ ι) (q : m → c.Pin κ ι) : Prop :=
  ∀ i, ∃ w : m → c.J, ∑ j, w j • q j = p i

theorem listenPin_comb (R : c.Keys κ) (p : n → c.Pin κ ι) (w : n → c.J) (z) :
    c.listenPin R (∑ i, w i • p i) z =
      ∑ i, star (w i) • c.listenPin R (p i) z := by
  simp only [listenPin_eq, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, map_sum,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum, star_mul,
    AddMonoidHom.finsetSum_apply, listen_smul, smul_add, Finset.sum_add_distrib]
  simp_rw [Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_smul, mul_comm]

omit [Fintype ι] in
theorem speakPin_comb (R : c.Keys κ) (p : n → c.Pin κ ι) (w : n → c.J) (t) :
    c.speakPin R (∑ i, w i • p i) t =
      ∑ i, c.speakPin R (p i) (w i • t) := by
  ext <;> simp only [speakPin_eq, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst,
    Prod.smul_snd, map_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    AddMonoidHom.finsetSum_apply, speak_smul]
  · simp only [Finset.sum_smul, ← mul_smul, mul_comm]
  · simp

variable {c} {R T : c.Keys κ} {p : n → c.Pin κ ι} {q : m → c.Pin κ ι} {z : c.FieldCell ι}

theorem Silence.low_sub (h : c.Silence R .low q z) (hpq : c.Sublist p q) :
    c.Silence R .low p z := by
  intro i
  obtain ⟨w, hw⟩ := hpq i
  rw [← hw, listenPin_comb]
  exact Finset.sum_eq_zero (fun j _ ↦ by rw [h j, smul_zero])

theorem Silence.high_sub (h : c.Silence R .high p z) (hpq : c.Sublist p q) :
    c.Silence R .high q z := by
  choose w hw using hpq
  obtain ⟨t, rfl⟩ := h
  refine ⟨fun j ↦ ∑ i, w i j • t i, ?_⟩
  simp_rw [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [← hw i, speakPin_comb]

def CutAcross (c : Calendar s υ I) [Fact c.Valid] (R T : c.Keys κ)
    (p : n → c.Pin κ ι) (q : m → c.Pin κ ι) : Prop :=
  ∀ i j t, c.listenPin R (p i) (c.speakPin T (q j) t) = 0

theorem Silence.cross (h : c.Silence T .high q z) (hpq : c.CutAcross R T p q) :
    c.Silence R .low p z := by
  intro i
  obtain ⟨t, rfl⟩ := h
  rw [map_sum]
  exact Finset.sum_eq_zero (fun j _ ↦ hpq i j _)

variable (c)

theorem listen_speak_pin (R T : c.Keys κ) (p q : c.Pin κ ι) (t : c.Atom) :
    c.listenPin R p (c.speakPin T q t) =
      c.listen R p.1 (c.speak T q.1 t) + (star p.2 ⬝ᵥ q.2) • t := by
  rw [listenPin_eq, speakPin_eq, dotProduct, Finset.sum_smul]
  exact congrArg _ (Finset.sum_congr rfl (fun _ _ ↦ (mul_smul ..).symm))

theorem silence_high_iff (R : c.Keys κ) (p : n → c.Pin κ ι) (z : c.FieldCell ι) :
    c.Silence R .high p z ↔ z.2.2 = 0 ∧
      ∃ t : n → c.Atom, z.1 = ∑ i, c.speak R (p i).1 (t i) ∧
        ∀ j, z.2.1 j = ∑ i, (p i).2 j • t i := by
  constructor
  · rintro ⟨t, rfl⟩
    simp only [speakPin_eq, Prod.snd_sum, Finset.sum_const_zero, Prod.fst_sum,
      Finset.sum_apply]
    exact ⟨trivial, t, rfl, fun _ ↦ rfl⟩
  · rintro ⟨hs, t, ht, hz⟩
    refine ⟨t, Prod.ext ?_ (Prod.ext (funext fun j ↦ ?_) ?_)⟩
    · rw [Prod.fst_sum, ht]
      rfl
    · rw [Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, hz]
      rfl
    · simp [speakPin_eq, Prod.snd_sum, hs]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Calendar
