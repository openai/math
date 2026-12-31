module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shape

/-!
# Uniform time bands

A slot for which the mass in the chosen ranking is uniform on a time
interval times the district.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open MeasureTheory.Langlands

open Set Real

/-- The district of the labels. -/
structure District (K : Sky) where
  H : Subgroup K.G
  normal : H.Normal
  clopen : IsClopen (H : Set K.G)
  factor : ℝ
  ge : 1 ≤ factor
  le : factor ≤ 2
  prob : (haarProb K.G).real (H : Set K.G) = factor⁻¹

attribute [instance] District.normal

theorem District.pos {K : Sky} (D : District K) : 0 < D.factor := zero_lt_one.trans_le D.ge

/-- A uniform time band. -/
@[ext] structure Band where
  /-- left endpoint -/
  t : ℝ
  /-- width -/
  w : ℝ
  /-- mass -/
  m : ℝ

namespace Band

variable {K : Sky}

def times (b : Band) : Set ℝ := Ioc b.t (b.t + b.w)

def support (b : Band) (D : District K) : Set K.Z :=
  (fun z => z.1.toAdd) ⁻¹' b.times ∩ (Prod.snd ⁻¹' (D.H : Set K.G))

theorem measurableSet_support (b : Band) (D : District K) : MeasurableSet (b.support D) :=
  (measurableSet_Ioc.preimage (by fun_prop)).inter (D.clopen.isOpen.measurableSet.preimage measurable_snd)

theorem compact_support (b : Band) (D : District K) : IsCompact (closure (b.support D)) := by
  let s := Multiplicative.ofAdd '' Icc b.t (b.t + b.w)
  have h : IsCompact (s ×ˢ (univ : Set K.G)) := (isCompact_Icc.image (by fun_prop)).prod isCompact_univ
  refine h.of_isClosed_subset isClosed_closure (closure_minimal ?_ h.isClosed)
  intro z hz
  exact ⟨⟨_, Ioc_subset_Icc_self hz.1, rfl⟩, trivial⟩

/-- Exponent 0 if low, −1 if high. -/
def coeff : Side → ℝ
  | .low => 0
  | .high => -1

def shape (b : Band) (D : District K) (s : Side) : Shape K :=
  ⟨s, (Profile.strip (b.measurableSet_support D) (b.compact_support D)
    (D.factor * b.m / b.w).toNNReal).weight (coeff s)⟩

@[simp] theorem side_shape (b : Band) (D : District K) (s : Side) : (b.shape D s).side = s := rfl

/-- Reference mass in opposite ranking, using left endpoint. -/
def other (b : Band) : Side → ℝ
  | .low => exp b.t * b.m
  | .high => exp (-b.t) * b.m

def vol (b : Band) (s : Side) : ℝ := b.m * b.other s

/-- Positive, short window. -/
structure Good (b : Band) : Prop where
  wp : 0 < b.w
  ws : b.w ≤ 1/10
  mp : 0 < b.m

theorem Good.other_pos {b : Band} (h : b.Good) (s : Side) : 0 < b.other s := by
  cases s <;> exact mul_pos (exp_pos _) h.mp

theorem Good.vol_pos {b : Band} (h : b.Good) (s : Side) : 0 < b.vol s := mul_pos h.mp (h.other_pos s)

theorem mem_support {b : Band} {D : District K} {s : Side} {z : K.Z} (hz : (b.shape D s).thick z ≠ 0) :
    z ∈ b.support D := by
  by_contra h
  simp [shape, h] at hz

theorem Good.thick_of_mem {b : Band} {D : District K} (h : b.Good) (s : Side) {z : K.Z}
    (hz : z ∈ b.support D) :
    (b.shape D s).thick z = exp (coeff s * z.1.toAdd) * (D.factor * b.m / b.w) := by
  simp [shape, hz, (div_pos (mul_pos D.pos h.mp) h.wp).le]

theorem inBand (b : Band) (D : District K) (s : Side) :
    (b.shape D s).InBand b.t (b.t + b.w) :=
  .of_forall fun _ hz => Ioc_subset_Icc_self (mem_support hz).1

theorem Good.short {b : Band} (h : b.Good) (D : District K) (s : Side) : (b.shape D s).Short :=
  ⟨b.t, (b.inBand D s).mono fun _ hz hs => Icc_subset_Icc le_rfl (by gcongr; exact h.ws) (hz hs)⟩

theorem apart {b c : Band} (h : Disjoint b.times c.times) (D : District K) (s s' : Side) :
    (b.shape D s).Apart (c.shape D s') := by
  refine .of_forall ?_
  by_contra! e
  obtain ⟨_,he,hf⟩ := e
  exact disjoint_left.mp h (mem_support he).1 (mem_support hf).1

/-- Window cut to times `(t',t'+len]`. -/
def slice (b : Band) (t' len : ℝ) : Band := ⟨t', len, b.m / b.w * len⟩

end Band

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
