module

public import OAI.NumberTheory.Langlands.LatticeModifications.ContactTake

/-!
# Grouping the stock by patch color
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
open Finset Classical

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} (L : Patch l)

def post (a : Supply.Col) : ℕ × S.clock.Color :=
  (a.1, L.color a)

abbrev Shop := ↥(L.active.image L.post)

def shopWidth (d : L.Shop) :=
  ∑ a ∈ L.active with L.post a = d, L.width a

def slot : Bool → ℕ
  | false => L.base
  | true => L.arm

lemma slot_mem (z) : L.slot z ∈ L.slots := by
  cases z <;> simp [slots,slot]

variable {L}

lemma slot_injective (h : L.Fit) : Function.Injective L.slot := by
  rintro (_|_) (_|_) <;> simp [slot, h.ne,h.ne.symm]

lemma shop_rep (d : L.Shop) : ∃ a ∈ L.face, L.post a = d ∧ 0 < L.width a := by
  obtain ⟨a,ha,e⟩ := mem_image.mp d.2
  exact ⟨a,(mem_filter.mp ha).1,e,(mem_filter.mp ha).2⟩

lemma shop_strict (h : L.Fit) (d : L.Shop) :
    S.clock.Strict (L.q.shape.order false) d.val.2 := by
  obtain ⟨a,ha,e,_⟩ := shop_rep d
  rw [← e]
  exact h.strict a ha

lemma shop_spread (h : L.Fit) (d : L.Shop) : S.clock.Spread (Real.log p) d.val.2 := by
  obtain ⟨a,ha,e,_⟩ := shop_rep d
  rw [← e]
  exact h.spread a ha


lemma shop_slot (h : L.Fit) (d : L.Shop) : d.val.1 ∈ L.slots := by
  obtain ⟨a,ha,e,_⟩ := shop_rep d
  rw [← e]
  exact h.slot a ha

lemma shop_pos (d : L.Shop) : 0 < L.shopWidth d := by
  obtain ⟨a,ha,e,pa⟩ := shop_rep d
  exact sum_pos (fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2)
    ⟨a,mem_filter.mpr ⟨mem_filter.mpr ⟨ha,pa⟩,e⟩⟩

lemma sum_active (h : L.Fit) (g : Supply.Col → ℝ)
    (dead : ∀ a, L.width a = 0 → g a = 0) :
    ∑ a ∈ L.active, g a = ∑ a ∈ L.face, g a :=
  sum_subset (filter_subset ..) fun a ha hna => dead a
    ((h.nonneg a ha).eq_of_not_lt (fun e => hna (mem_filter.mpr ⟨ha,e⟩))).symm

def center (h : L.Fit) (z : Bool) : L.Shop :=
  ⟨(L.slot z,L.hub), by
    obtain ⟨a,ha,s,c,p⟩ := h.occurs (L.slot_mem z)
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,p⟩,Prod.ext s c⟩⟩

lemma center_width (h : L.Fit) (z) :
    L.shopWidth (center h z) = L.hubWidth (L.slot z) := by
  rw [shopWidth,sum_filter,sum_active h _ (by intro a e; simp [e])]
  simp [center,post,hubWidth]



def route (h : L.Fit) (a : Supply.Col) : L.Shop :=
  if ha : a ∈ L.active then ⟨L.post a,mem_image_of_mem _ ha⟩ else center h false

lemma route_val (h : L.Fit) {a} (ha : a ∈ L.active) :
    (route h a).val = L.post a := by rw [route,dite_eq_left ha]

lemma shop_sum (h : L.Fit) (d : L.Shop) :
    L.shopWidth d = ∑ a ∈ L.active with route h a = d, L.width a := by
  rw [shopWidth]
  refine sum_congr (filter_congr fun a ha => ?_) (by intros; rfl)
  rw [← route_val h ha,Subtype.val_inj]

lemma shop_polar (h : L.Fit) (i) :
    ∑ d : L.Shop, L.shopWidth d * S.clock.len d.val.2 i = L.polar i := by
  rw [polar, ← sum_active h _ (fun a e => by simp [e])]
  conv_rhs => rw [← sum_fiberwise L.active (route h)]
  refine sum_congr rfl fun d _ => ?_
  rw [shop_sum h,sum_mul]
  exact sum_congr rfl fun a ha => by
    obtain ⟨ha0,rfl⟩ := mem_filter.mp ha
    rw [route_val h ha0]
    rfl

variable {I : Type*} {y : ℕ → S.QuakeShape} {r : Station I l y} {A : Badges} {δ f : ℝ}

namespace Deletion

variable (T : L.Deletion r A δ f)

lemma deletes_shop (h : L.Fit) (d : L.Shop) :
    ∑ b ∈ T.core with route h b.col = d, (r.x b).width * (1 - WorkerSet.width (T.keep b)) =
      f * L.shopWidth d := by

  have m : ∀ b ∈ T.core.filter (fun b => route h b.col = d),
      b.col ∈ L.active.filter (fun a => route h a = d) :=
    fun b hb => mem_filter.mpr ⟨T.act b (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
  rw [← sum_fiberwise_of_maps_to m,shop_sum h,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  obtain ⟨ha0,rfl⟩ := mem_filter.mp ha
  rw [← T.deleted a ha0,filter_filter]
  exact sum_congr (filter_congr fun b _ =>
    ⟨And.right, fun e => ⟨congrArg _ e,e⟩⟩) (by intros; rfl)

end Deletion
end OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
