module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.BandLaw

/-!
# Time bands over a coset

As `Tiles.Band`, allowing a fixed left translate of the district.
In applications (angular synthesis of Paper 8), this lets us work
also on the second component when the district has index two.

We need only the pooled balance law on such ribbons.
The proposition `Ribbon.Theorem` here is an input to synthesis.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open Tiles Set Real _root_.MeasureTheory

/-- A based coset. Carry the set as data so its special case
`Ribbon.home` computes to the original district by definition. -/
structure Ribbon (K : Sky) where
  D : District K
  g : K.G
  carrier : Set K.G
  mem {h : K.G} : h ∈ carrier ↔ g⁻¹ * h ∈ D.H

namespace Ribbon

open MeasureTheory.Langlands

variable {K : Sky}

def home (D : District K) : Ribbon K where
  D := D
  g := 1
  carrier := D.H
  mem := by simp

def shift (D : District K) (g : K.G) : Ribbon K where
  D := D
  g := g
  carrier := {h | g⁻¹ * h ∈ D.H}
  mem := Iff.rfl

variable (r : Ribbon K)

theorem g_mem : r.g ∈ r.carrier := r.mem.mpr (by simp)

theorem carrier_eq : r.carrier = (r.g⁻¹ * ·) ⁻¹' (r.D.H : Set K.G) :=
  Set.ext fun _ => r.mem

theorem clopen : IsClopen r.carrier := by
  rw [r.carrier_eq]
  exact r.D.clopen.preimage (by fun_prop)

theorem prob : (haarProb K.G).real r.carrier = r.D.factor⁻¹ := by
  rw [r.carrier_eq, ← r.D.prob, measureReal_def, measureReal_def, measure_preimage_mul]

theorem mul_mem_iff {g h : K.G} (hg : g ∈ r.carrier) :
    g * h ∈ r.carrier ↔ h ∈ r.D.H := by
  rw [r.mem, ← mul_assoc, Subgroup.mul_mem_cancel_left _ (r.mem.mp hg)]

def support (b : Band) : Set K.Z :=
  (fun z => z.1.toAdd) ⁻¹' b.times ∩ (Prod.snd ⁻¹' r.carrier)

theorem mem_support_iff {b : Band} {z : K.Z} :
    z ∈ r.support b ↔ z.1.toAdd ∈ b.times ∧ z.2 ∈ r.carrier :=
  Iff.rfl

theorem measurableSet_support (b : Band) : MeasurableSet (r.support b) :=
  (measurableSet_Ioc.preimage (by fun_prop)).inter (r.clopen.isOpen.measurableSet.preimage measurable_snd)

theorem compact_support (b : Band) : IsCompact (closure (r.support b)) := by
  let s := Multiplicative.ofAdd '' Icc b.t (b.t + b.w)
  have h : IsCompact (s ×ˢ (univ : Set K.G)) := (isCompact_Icc.image (by fun_prop)).prod isCompact_univ
  refine h.of_isClosed_subset isClosed_closure (closure_minimal ?_ h.isClosed)
  intro z hz
  exact ⟨⟨_, Ioc_subset_Icc_self hz.1, rfl⟩, trivial⟩

def slot (s : Side) (b : Band) : Shape K :=
  ⟨s, (Profile.strip (r.measurableSet_support b) (r.compact_support b)
    (r.D.factor * b.m / b.w).toNNReal).weight (Band.coeff s)⟩

@[simp] theorem slot_home (D : District K) (s : Side) (b : Band) :
    (home D).slot s b = b.shape D s := rfl

@[simp] theorem side_slot (s : Side) (b : Band) : (r.slot s b).side = s := rfl

variable {b c : Band}

theorem mem_support {s : Side} {z : K.Z} (hz : (r.slot s b).thick z ≠ 0) : z ∈ r.support b := by
  by_contra h
  simp [slot, h] at hz

theorem thick_of_mem (h : b.Good) (s : Side) {z : K.Z} (hz : z ∈ r.support b) :
    (r.slot s b).thick z = exp (Band.coeff s * z.1.toAdd) * (r.D.factor * b.m / b.w) := by
  simp [slot, hz, (div_pos (mul_pos r.D.pos h.mp) h.wp).le]

theorem thick_ne_zero (h : b.Good) (s : Side) {z : K.Z} :
    (r.slot s b).thick z ≠ 0 ↔ z ∈ r.support b := by
  refine ⟨r.mem_support, fun hz => ?_⟩
  rw [r.thick_of_mem h s hz]
  exact (mul_pos (exp_pos _) (div_pos (mul_pos r.D.pos h.mp) h.wp)).ne'

theorem inBand (s : Side) (b : Band) :
    (r.slot s b).InBand b.t (b.t + b.w) :=
  .of_forall fun _ hz => Ioc_subset_Icc_self (r.mem_support hz).1

theorem short (h : b.Good) (s : Side) : (r.slot s b).Short :=
  ⟨b.t, (r.inBand s b).mono fun _ hz hs => Icc_subset_Icc le_rfl (by gcongr; exact h.ws) (hz hs)⟩

theorem apart (h : Disjoint b.times c.times) (s s' : Side) :
    (r.slot s b).Apart (r.slot s' c) := by
  refine .of_forall ?_
  by_contra! e
  obtain ⟨_, he, hf⟩ := e
  exact disjoint_left.mp h (r.mem_support he).1 (r.mem_support hf).1

/-- Balance law on a fixed coset for pooled unit-exponent shots,
as in `Tiles.Band.Law`. -/
structure Law {S : Static} (C : ℝ) (F : Surface K S) (r : Ribbon K) : Prop where
  mass {b : Band} (hb : b.Good) (s : Side) : (r.slot s b).mass = b.m
  other {b : Band} (hb : b.Good) (s : Side) :
    (r.slot s b).otherMass ≤ 2 * b.other s
  pooled (s : Side) {b c : Band} (hb : b.Good) (hc : c.Good)
      (P : Finset Nat.Primes) (h : Covers K P (Band.gap s b c)) (hC : C ≤ Band.gap s b c) :
    Balanced F (spray s P) (r.slot s b) (r.slot s.flip c)
      (b.m * c.m) (exp (-(Band.gap s b c) / 3) / (b.w * c.w))

theorem Law.mono {S : Static} {C C' : ℝ} {F : Surface K S} {r : Ribbon K}
    (h : Law C F r) (e : C ≤ C') : Law C' F r where
  mass := h.mass
  other := h.other
  pooled s _ _ hb hc P hp hg := h.pooled s hb hc P hp (e.trans hg)

/-- Uniform pooled balance from a PNT on split primes. -/
def Theorem : Prop :=
  ∀ B : ℝ, ∃ C : ℝ, ∀ {K : Sky} {S : Static} (F : Surface K S) (r : Ribbon K),
    Band.PrimeLaw B r.D → F.Sound → Law C F r

end Ribbon
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

