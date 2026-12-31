module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Stable
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Charges
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Receipts
import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Calibration

/-! Calibration applied to sticker rates. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
open Filter

variable {I : Type*} {U : UFrame I} {L : I → Type} [∀ i, Fintype (L i)]
  {S α : Type} [Fintype S] {p : Pitches L S} {d : ℕ} {G : ℝ}

def Tuned (U : UFrame I) (d : ℕ) (p : Pitches L S) :=
  ∀ k {g}, 0 ≤ g →
    Stable U (fun i l ↦ (p i l k).atGap g) ((gammaPitch d).atGap g)

lemma Tempered.tuned (hp : Tempered U d p) : Tuned U d p := by
  obtain ⟨_, ht, he⟩ := hp
  intro k g hg
  constructor
  · refine ⟨1, zero_le_one, Eventually.of_forall fun i l ↦ ?_⟩
    rw [abs_of_nonneg ((p i l k).nonneg g)]
    exact (p i l k).le_one g
  · rw [gammaPitch_atGap d hg]
    exact ht.pitch he k hg

lemma Tuned.swell (hp : Tuned U d p) (hg : 0 ≤ G) :
    Stable U (swell p G) (poly d G ^ Fintype.card S) := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Stable.prod _ fun k ↦ ?_
  rw [← exp_mul_gamma, ← gammaPitch_atGap d hg]
  exact (Stable.const _).mul (hp k hg)

lemma Tuned.bill (hp : Tuned U d p) {B : Box S} (hb : B.Valid) :
    Stable U (fun i l ↦ B.bill (p i l)) (B.bill (fun _ ↦ gammaPitch d)) := by
  refine Stable.prod _ fun k ↦ ?_
  by_cases hk : k ∈ B.across
  · simp only [Box.share, ite_eq_left hk]
    exact (hp k (hb.1 k)).sub (hp k ((hb.1 k).trans (hb.2 k hk)))
  · simp only [Box.share, ite_eq_right hk]
    exact hp k (hb.1 k)

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  {b : I → Tempo}

lemma Fast.rate {r : (i : I) → Reed (C i) (L i)} {x}
    (hr : Fast U b d p G r x) (hne : ∀ᶠ i in U.f, Nonempty (L i)) (hg : 0 ≤ G) :
    Stable U (fun i l ↦ max ((r i).rate l) (poly d G ^ Fintype.card S))
      (poly d G ^ Fintype.card S) :=
  (hr.tempered.tuned.swell hg).cap hr.cap hne

variable {r : (i : I) → Bow (C i) (L i) S}

lemma Envelope.rate {k v}
    (hr : Envelope U b r p k) (hne : ∀ᶠ i in U.f, Nonempty (L i))
    (hp : Tuned U d p) (hk : Stable U k v) (c : Cells S α) (a : α) :
    Stable U (fun i l ↦ max ((r i).rate c a l) (v * c.mass d a))
      (v * c.mass d a) :=
  (hk.mul (hp.bill (c.valid a))).cap (hr.cells (c.valid a)) hne

lemma Slow.tempered {y} (hr : Slow U b d p r y) : Tempered U d p := by
  obtain ⟨t, _, ht, he, _⟩ := hr.reaches
  exact ⟨t, ht, he⟩

lemma Slow.rate {y} (hr : Slow U b d p r y) (hne : ∀ᶠ i in U.f, Nonempty (L i))
    (c : Cells S α) (a : α) :
    Stable U (fun i l ↦ max ((r i).rate c a l) (c.mass d a)) (c.mass d a) := by
  simpa using hr.envelope.rate hne hr.tempered.tuned (Stable.const 1) c a

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
