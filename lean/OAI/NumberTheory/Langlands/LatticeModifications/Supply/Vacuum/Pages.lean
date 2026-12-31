module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Tuned
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Blank

/-!
# Pages of the calendar
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


section
variable {X Y : Badges} {L : Face}

lemma slots_face (X : Badges) : X.face.slots = X.slots := image_image

lemma face_union : (X ∪ Y : Badges).face = X.face ∪ Y.face := image_union ..

lemma slots_union : (X ∪ Y : Badges).slots = X.slots ∪ Y.slots := image_union ..

lemma width_union (d : Disjoint X Y) : width (X ∪ Y) = width X + width Y := by
  ext; simp [width,Badges.width,sum_union d]

lemma width_mono (s : X ⊆ Y) : width X ≤ width Y :=
  fun _ => Rat.cast_le.mpr (sum_le_sum_of_subset_of_nonneg s fun b _ _ => ite_nonneg b.pos.le le_rfl)

lemma width_nonneg (X : Badges) : 0 ≤ width X :=
  fun _ => Rat.cast_nonneg.mpr (sum_nonneg fun b _ => ite_nonneg b.pos.le le_rfl)

lemma width_zero {c} (n : c ∉ X.face) : width X c = 0 :=
  Rat.cast_eq_zero.mpr (sum_eq_zero fun _ m => ite_eq_right fun e => n (mem_image.mpr ⟨_,m,e⟩))

lemma width_pos {c} : 0 < width X c ↔ c ∈ X.face := by
  constructor
  · intro p; by_contra n
    exact p.ne' (width_zero n)
  · intro m; obtain ⟨b,bX,rfl⟩ := mem_image.mp m
    exact Rat.cast_pos.mpr (sum_pos' (fun x _ => ite_nonneg x.pos.le le_rfl)
      ⟨_,bX,by rw [Badge.width,ite_eq_left rfl]; exact b.pos⟩)

lemma face_sub (s : L.supports (width X)) : X.face ⊆ L :=
  fun _ m => by_contradiction fun n => (width_pos.mpr m).ne' (s _ n)

lemma width_image (f : Col → Badge) (g : Col → ℚ) (col : ∀ c, (f c).col = c)
    (q : ∀ c, (f c).q = g c) (x) :
    width (L.image f) x = if x ∈ L then (g x : ℝ) else 0 := by
  have i : Function.Injective f := Function.LeftInverse.injective (g := Badge.col) col
  simp [width,Badges.width,sum_image i.injOn,Badge.width,col,q]
  split <;> simp

variable {a b : ℝ}

lemma ray_add : ray L (a+b) = ray L a + ray L b := by
  ext c; by_cases h : c ∈ L <;> simp [ray,h]

lemma ray_face (e : width X = ray L a) (p : 0 < a) : X.face = L := by
  ext c; rw [←width_pos,e]; by_cases h : c ∈ L <;> simp [ray,h,p]

lemma ray_le (p : a ≤ b) (q : 0 ≤ b) (c) : ray L a c ≤ b := by
  rw [ray]; split <;> assumption

lemma ray_nonneg (p : 0 ≤ a) : 0 ≤ ray L a := fun _ => ite_nonneg p le_rfl

lemma UpTo.sub (s : X ⊆ Y) (h : UpTo a Y) : UpTo a X :=
  fun c => (width_mono s c).trans (h c)

lemma UpTo.mono (h : UpTo a X) (m : a ≤ b) : UpTo b X := fun c => (h c).trans m

lemma UpTo.union (h : UpTo a X) (g : UpTo b Y) (d : Disjoint X Y) :
    UpTo (a+b) (X ∪ Y) := fun c => by rw [width_union d]; exact add_le_add (h c) (g c)

end

variable {T : Tray} {F : Face} {s : ℕ} {p q : Ticket}


lemma page_mono (h : p ≤ q) : page p s ⊆ page q s := filter_subset_filter _ h.2.2

lemma page_col {c} (h : c ∈ page p s) : c ∈ p.shape ∧ c.1 = s := Face.onSlots_singleton.mp h

lemma n_le (h : level s p ≤ level s q) : p.draft.n ≤ q.draft.n :=
  (Prod.Lex.le_iff.mp h).elim le_of_lt (fun h => h.1.le)

namespace Calendar
variable (c : Calendar T F)
include c

lemma page_le (hp : p ∈ T) (hq : q ∈ T) (h : level s p ≤ level s q) : page p s ⊆ page q s := by
  rcases c.chain hp hq with k|k
  · exact page_mono k
  · rcases Prod.Lex.le_iff.mp h with m|m
    · exact ((not_lt_of_ge k.1) m).elim
    · exact (eq_of_subset_of_card_le (page_mono k) m.2).ge

lemma page_eq (hp : p ∈ T) (hq : q ∈ T) (h : level s p = level s q) :
    page p s = page q s ∧ p.draft = q.draft :=
  ⟨Subset.antisymm (c.page_le hp hq h.le) (c.page_le hq hp h.ge),
    c.agree hp hq (le_antisymm (n_le h.le) (n_le h.ge))⟩

lemma page_slots (hp : p ∈ T) (m : s ∈ F.slots) : (page p s).slots = {s} := by
  obtain ⟨a,u,rfl⟩ := mem_image.mp m
  apply Subset.antisymm
  · exact image_subset_iff.mpr fun _ h => mem_singleton.mpr (page_col h).2
  · exact singleton_subset_iff.mpr (mem_image_of_mem _
      (Face.onSlots_singleton.mpr ⟨c.covers hp u,rfl⟩))

end Calendar

/-- Pad and fee prices for a pitch. -/
def sheet (p : Ticket) (s : ℕ) : Pad := pad p.draft (page p s).card

def batch (p : Ticket) (s : ℕ) := p.draft.count (page p s).card

def bonus (p : Ticket) (s : ℕ) := β p.draft (page p s).card

def bite (p : Ticket) (s : ℕ) := crumb p.draft (page p s).card

lemma batch_pos (p s) : 0 < batch p s := count_pos ..
lemma bonus_pos (p s) : 0 < bonus p s := β_pos ..
lemma bonus_le (p s) : bonus p s ≤ 1 := β_le ..
lemma bite_pos (p s) : 0 < bite p s := crumb_pos ..
lemma batch_bite (p s) : (batch p s : ℝ)*bite p s = 1 := count_crumb ..

lemma bite_le (p s) : bite p s ≤ 1 := by
  have k : (1:ℝ) ≤ batch p s := by exact_mod_cast batch_pos p s
  simpa [batch_bite] using mul_le_mul_of_nonneg_right k (bite_pos p s).le

lemma price_eq (e : page p s = page q s) (d : p.draft = q.draft) :
    batch p s = batch q s ∧ bonus p s = bonus q s ∧ bite p s = bite q s := by
  simp [batch,bonus,bite,d,e]

lemma Calendar.batch_lt (c : Calendar T F) (hp : p ∈ T) (hq : q ∈ T)
    (m : s ∈ F.slots) (h : level s p < level s q) :
    batch p s ≤ (sheet q s).limit := by
  rcases Prod.Lex.lt_iff.mp h with n|⟨n,k⟩

  · exact (c.count hp hq n s m).trans (Nat.le_add_right ..)
  · rw [batch,c.agree hp hq n]
    exact (le_sup (f := q.draft.count) (mem_range.mpr k)).trans (Nat.le_add_left ..)


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
