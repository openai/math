module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Island

/-!
# Packed island yields cartogram
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open Annuli
open scoped Classical
variable {p : Nat.Primes} {F : GField}
open basin
variable {I Z : Type}

section
variable {p : ℕ} [Fact p.Prime] (K : LExt p)

/-- Contact row restricted to a subgroup. -/
def keel (L : Subgroup K.G) := ∑ᶠ g : L, K.contact g

def dock (L : Subgroup K.G) (q : ℝ) :=
  (K.diff - keel K L) + K.ht q * Nat.card L

lemma keel_nonneg (L : Subgroup K.G) : 0 ≤ keel K L :=
  finsum_nonneg fun _ => K.contact_nonneg _

lemma keel_tail (q : ℝ) : keel K (K.tail q) = K.row q := rfl

lemma dock_tail [LExt.Theory p] {q} (hq : 0 ≤ q) : dock K (K.tail q) q = q := by
  rw [dock,keel_tail,K.row_eq hq,LExt.tax]
  ring

end

namespace Leaf

variable (α : Localizer p) (c : I → Leaf F Z) (q : ℝ) (L : Subgroup (basin F α).G)

/-- Complete on each coset met at the terminal level. -/
structure Packed : Prop extends Island α c where
  confined {i j} : tight α c q i j → arc α c i j ∈ L
  full i (t) : t ∈ L → ∃ j, tight α c q i j ∧ arc α c i j = t
  amp {i j} : tight α c q i j → (c i).amp = (c j).amp

namespace Island

def chart {α : Localizer p} {c : I → Leaf F Z} (h : Island α c)
    (q : ℝ) (L : Subgroup (basin F α).G) : Cartogram I where
  E := h.blocks q
  ht := (basin F α).ht q
  n := Nat.card L
  row := keel (basin F α) L
  d := bar α c q


variable {α c}

lemma tab (h : Island α c) {r : Rates} (hr : r.δ = (basin F α).diff) :
    (h.chart q L).tab r = dock (basin F α) L q := by rw [Cartogram.tab,hr]; rfl

end Island

variable {α c q L}

lemma tight_mono {q'} (hle : q ≤ q') {i j} (e : tight α c q' i j) :
    tight α c q i j := ⟨e.1,(basin F α).tail_anti hle e.2⟩

lemma Island.tight_zero [LExt.Theory p] (h : Island α c) {i j} :
    tight α c 0 i j ↔ (c i).x = (c j).x :=
  ⟨fun e => e.1,fun e => ⟨e,(h.sea ..).tail e⟩⟩

namespace Packed

variable (h : Packed α c q L)
include h

lemma crop {q'} (hle : q ≤ q') : Packed α c q' (L ⊓ (basin F α).tail q') := by
  refine ⟨h.toIsland,fun e => ⟨h.confined (tight_mono hle e),e.2⟩,?_,
    fun e => h.amp (tight_mono hle e)⟩
  intro i t ht
  obtain ⟨j,e,rfl⟩ := h.full i t ht.1
  exact ⟨j,⟨e.1,ht.2⟩,rfl⟩

variable {i : I} {J : Type} {f : J → I} (hf : Tray (tight α c q i) f)
include hf

/-- Every endpoint appears exactly once. -/
lemma tray_arc : Tray (· ∈ L) (arc α c i ∘ f) := by
  refine ⟨fun j k e => hf.inj (h.arc_inj i ((hf.lands j).1.symm.trans (hf.lands k).1) e),
    fun j => h.confined (hf.lands j),fun t ht => ?_⟩
  obtain ⟨k,e,rfl⟩ := h.full i t ht
  obtain ⟨j,rfl⟩ := hf.surj k e
  exact ⟨j,rfl⟩

def equiv : J ≃ L :=
  Equiv.ofBijective (fun j => ⟨_,(h.tray_arc hf).lands j⟩)
    ⟨fun _ _ e => (h.tray_arc hf).inj (congrArg Subtype.val e), fun t => by
      obtain ⟨j,e⟩ := (h.tray_arc hf).surj t t.prop
      exact ⟨j,Subtype.ext e⟩⟩

lemma card : Nat.card J = Nat.card L :=
  Nat.card_congr (h.equiv hf)

lemma sum [Fintype J] :
    ∑ j, d (bank F α) (c i) (c (f j)) / scale (bank F α).p (c i).x =
      keel (basin F α) L := by
  rw [bank_eq, keel, ← finsum_comp_equiv (h.equiv hf), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(h.sea _ _).d_eq (hf.lands j).1,mul_div_cancel_left₀ _ (scale_pos ..).ne']
  rfl

omit hf

variable [LExt.Theory p]

lemma sound (hl : Level c q) : (h.chart q L).Sound (bank F α) c := by
  refine ⟨h.cap hl,(basin F α).ht_nonneg hl.low,?_,h.lower q,h.across hl.low,
    fun e => e.1,h.amp,?_⟩
  · intro i j e
    rw [bank_eq]
    exact tight_bar hl.low e
  · intro i J _ f hf
    exact ⟨by rw [← Nat.card_eq_fintype_card,h.card hf];rfl,h.sum hf⟩

end Packed

lemma Packed.same_card [LExt.Theory p] (h : Packed α c 0 L) (i) :
    Nat.card {j // (c j).x = (c i).x} = Nat.card L :=
  h.card (i := i) (f := Subtype.val) ⟨Subtype.val_injective,
    fun j => h.tight_zero.mpr j.prop.symm,
    fun k e => ⟨⟨k,e.1.symm⟩,rfl⟩⟩

end Leaf

namespace Rates

variable (r : Rates)

/-- Curvature control sufficient at q. Even for vouchers. At good
primes (q=0) impose no smallness. -/
structure Sized (α : Localizer p) (F : GField) (q A B : ℝ) : Prop where
  diff : r.δ = (basin F α).diff
  bend : q ≠ 0 →
    (r.ρ-1) * ((basin F α).ht q * A * B * r.round.Q^2 + r.δ) ≤ r.ε

variable {r} {α : Localizer p} {c : I → Leaf F Z}
  {q A B : ℝ}

lemma Sized.fold [LExt.Theory p] (hs : r.Sized α F q A B) (hr : r.Ok)
    (h : Leaf.Island α c) (L : Subgroup (basin F α).G)
    (hz : q = 0 → L = (basin F α).tail 0) :
    (h.chart q L).bend r A B := by
  change (r.ρ-1) * ((basin F α).ht q * A * B * r.round.Q^2 +
    max (r.δ - keel (basin F α) L) 0) ≤ _
  by_cases hq : q = 0
  · rw [hz hq,hq,LExt.ht_zero,keel_tail,LExt.row_zero,hs.diff]
    simpa using hr.error
  refine le_trans ?_ (hs.bend hq)
  exact mul_le_mul_of_nonneg_left
    (by
      gcongr
      exact max_le (sub_le_self _ (keel_nonneg ..))
        (hs.diff.symm ▸ (basin F α).diff_nonneg))
    (sub_nonneg.mpr hr.rho)

end Rates

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
