/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA
open Growth
set_option synthInstance.maxSize 4096

@[ext] structure Grain (G : Scale) where
  points : HFinset ℝˢ
  light : G.Light points
  nonempty : ∃ x, x ∈ points
  mod : ∀ {x}, x ∈ points → G.Mod x

namespace Grain
variable {G : Scale}

attribute [instance] light
instance : Law (Grain G) (internalSpace Dyn.{0}) := Law.pull points
instance : AllLegal (Grain G) := ⟨fun s => legal_all s.points⟩

@[legal] theorem legal_points : Legal (@points G) := by legal_intro I x hx; exact hx
@[legal] theorem legal_mk : Legal (@Grain.mk G) := by
  legal_intro I x hx l hl e he m hm; exact hx

variable {s t : Grain G} {x y : ℝˢ}

instance : Membership ℝˢ (Grain G) := ⟨fun s x => x ∈ s.points⟩

/-- Index weights. -/
@[internal] def index (s : Grain G) := ISub (HFinset.pred s.points)

@[internal] def weight (s : Grain G) (i : s.index) := ival i

instance : G.Small s.index := G.light_small _

@[simp] theorem weight_mem (i : s.index) : s.weight i ∈ s :=
  HFinset.mem_pred.mp (ival_mem i)

@[trop_trigger weight] theorem weight_mod (i : s.index) : G.Mod (s.weight i) :=
  s.mod (weight_mem i)

theorem exists_weight_eq (h : x ∈ s) : ∃ i, s.weight i = x :=
  ⟨isub x (HFinset.mem_pred.mpr h), ival_isub ..⟩

@[internal] def card (s : Grain G) := hcard s.index

theorem card_mod (s : Grain G) : G.Mod s.card := G.small_mod _

def low (s : Finset ℝ) : ℝ := if h : s.Nonempty then s.min' h else 0
def high (s : Finset ℝ) : ℝ := if h : s.Nonempty then s.max' h else 0

@[internal] def lo (s : Grain G) : ℝˢ := ★[p := s.points](low p)
@[internal] def hi (s : Grain G) : ℝˢ := ★[p := s.points](high p)

@[simp] theorem lo_mem (s : Grain G) : s.lo ∈ s := by
  have h := s.nonempty
  standardize with h
  rw [low, dite_eq_left (by exact h)]
  exact Finset.min'_mem ..

@[simp] theorem hi_mem (s : Grain G) : s.hi ∈ s := by
  have h := s.nonempty
  standardize with h
  rw [high, dite_eq_left (by exact h)]
  exact Finset.max'_mem ..

@[trop_trigger lo] theorem lo_mod (s : Grain G) : G.Mod s.lo := s.mod s.lo_mem
@[trop_trigger hi] theorem hi_mod (s : Grain G) : G.Mod s.hi := s.mod s.hi_mem

theorem lo_le (h : x ∈ s) : s.lo ≤ x := by
  standardize with h
  rw [low, dite_eq_left ⟨_,h⟩]
  exact Finset.min'_le _ _ h

theorem le_hi (h : x ∈ s) : x ≤ s.hi := by
  standardize with h
  rw [high, dite_eq_left ⟨_,h⟩]
  exact Finset.le_max' _ _ h

theorem lo_le_hi (s : Grain G) : s.lo ≤ s.hi := lo_le s.hi_mem

instance : Nonempty s.index := (exists_weight_eq s.lo_mem).nonempty

instance : HasSubset (Grain G) := ⟨fun s t => ∀ ⦃x⦄, x ∈ s → x ∈ t⟩

def single (x : ℝˢ) (m : G.Mod x) : Grain G :=
  ⟨{x}, inferInstance, ⟨x, HFinset.mem_singleton.mpr rfl⟩,
    fun h => (HFinset.mem_singleton.mp h).symm ▸ m⟩

@[legal] theorem legal_single : Legal (@single G) := by unfold single; legal

@[simp] theorem mem_single (m : G.Mod x) : y ∈ single x m ↔ y = x :=
  HFinset.mem_singleton

@[simp] theorem single_lo (m : G.Mod x) : (single x m).lo = x :=
  (mem_single m).mp (lo_mem _)
@[simp] theorem single_hi (m : G.Mod x) : (single x m).hi = x :=
  (mem_single m).mp (hi_mem _)

instance : Union (Grain G) := ⟨fun s t =>
  ⟨s.points ∪ t.points, inferInstance,
    ⟨_, HFinset.mem_union.mpr (.inl s.lo_mem)⟩,
    fun h => (HFinset.mem_union.mp h).elim s.mod t.mod⟩⟩

@[simp] theorem mem_union : x ∈ s ∪ t ↔ x ∈ s ∨ x ∈ t :=
  HFinset.mem_union

@[legal] theorem legal_union : Legal (fun s t : Grain G => s ∪ t) := by legal

theorem subset_union_left : s ⊆ s ∪ t := fun _ h => mem_union.mpr (.inl h)
theorem subset_union_right : t ⊆ s ∪ t := fun _ h => mem_union.mpr (.inr h)

section
variable {I : Obj.{0}}

@[internal] def imagePoints [HFinite I] (f : I → ℝˢ) : HFinset ℝˢ :=
  ★[u := HFinset.univ I,g := opack f](u.image g)

theorem mem_imagePoints [HFinite I] [Testable I] {f : I → ℝˢ} (l : Legal f) :
    x ∈ imagePoints f ↔ ∃ i, f i = x := by
  obtain ⟨f,rfl⟩ := l.internal
  standardize; simp

theorem card_imagePoints [HFinite I] (f : I → ℝˢ) :
    (HFinset.card (imagePoints f) : ℝˢ) ≤ hcard I := by
  standardize
  let := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact_mod_cast Finset.card_image_le

variable [G.Small I] [Nonempty I]

def image (f : I → ℝˢ) (m : ∀ i, G.Mod (f i)) (l : Legal f := by legal) : Grain G :=
  have := G.small_hFinite I
  ⟨imagePoints f,
    ⟨by trop [card_imagePoints f, G.small_mod I]⟩,
    ⟨_,(mem_imagePoints l).mpr ⟨Classical.ofNonempty,rfl⟩⟩,
    fun h => let ⟨i,e⟩ := (mem_imagePoints l).mp h; e ▸ m i⟩

@[legal] theorem legal_image : Legal (@image G) := by unfold image; legal

@[simp] theorem mem_image {f : I → ℝˢ} {m l} :
    x ∈ image (G := G) f m l ↔ ∃ i, f i = x :=
  have := G.small_hFinite I
  mem_imagePoints l

end

def map (s : Grain G) (f : ℝˢ → ℝˢ) (m : ∀ x ∈ s, G.Mod (f x))
    (l : Legal f := by legal) : Grain G :=
  image (fun i => f (s.weight i)) (fun i => m _ (weight_mem i))

@[legal] theorem legal_map : Legal (@map G) := by unfold map; legal

@[simp] theorem mem_map {f : ℝˢ → ℝˢ} {m l} :
    y ∈ s.map f m l ↔ ∃ x ∈ s, f x = y := by
  rw [map,mem_image]
  refine ⟨fun ⟨i,e⟩ => ⟨_,weight_mem i,e⟩, ?_⟩
  rintro ⟨x,h,e⟩
  obtain ⟨i,rfl⟩ := exists_weight_eq h
  exact ⟨i,e⟩

local instance : Nonempty (s.index ×ᵢ t.index) :=
  ⟨ipair Classical.ofNonempty Classical.ofNonempty⟩
instance : Add (Grain G) := ⟨fun s t =>
  image (I := s.index ×ᵢ t.index)
    (fun p => s.weight (ifst p) + t.weight (isnd p))
    (fun _ => (weight_mod _).add (weight_mod _))⟩

@[legal] theorem legal_add : Legal (fun s t : Grain G => s+t) := by legal

@[simp] theorem mem_add : x ∈ s+t ↔ ∃ a ∈ s, ∃ b ∈ t, a+b = x := by
  refine mem_image.trans ⟨fun ⟨p,e⟩ => ⟨_,weight_mem _,_,weight_mem _,e⟩, ?_⟩
  rintro ⟨a,h,b,k,rfl⟩
  obtain ⟨i,rfl⟩ := exists_weight_eq h
  obtain ⟨j,rfl⟩ := exists_weight_eq k
  exact ⟨ipair i j,by simp⟩

theorem add_mem (hx : x ∈ s) (hy : y ∈ t) : x+y ∈ s+t :=
  mem_add.mpr ⟨_,hx,_,hy,rfl⟩

/-- Least weight ≥ x if exists (else junk). -/
@[internal] def ceil (s : Grain G) (x : ℝˢ) : ℝˢ :=
  ★[p := s.points](low (p.filter (x ≤ ·)))

theorem ceil_spec (h : x ≤ s.hi) :
    s.ceil x ∈ s ∧ x ≤ s.ceil x ∧ ∀ y ∈ s, x ≤ y → s.ceil x ≤ y := by
  obtain ⟨a,ha,b⟩ : ∃ a ∈ s, x ≤ a := ⟨_,s.hi_mem,h⟩
  standardize with ha b
  rw [low,dite_eq_left ⟨_,Finset.mem_filter.mpr ⟨ha,b⟩⟩]
  rw [← and_assoc]
  exact ⟨Finset.mem_filter.mp (Finset.min'_mem ..),
    fun _ hy c => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hy,c⟩)⟩

theorem ceil_mem (h : x ≤ s.hi) : s.ceil x ∈ s := (ceil_spec h).1
theorem le_ceil (h : x ≤ s.hi) : x ≤ s.ceil x := (ceil_spec h).2.1
theorem ceil_le (hy : y ∈ s) (h : x ≤ y) : s.ceil x ≤ y :=
  (ceil_spec (h.trans (le_hi hy))).2.2 _ hy h
theorem ceil_of_mem (h : x ∈ s) : s.ceil x = x :=
  le_antisymm (ceil_le h le_rfl) (le_ceil (le_hi h))

end Grain
end OAI.NumberTheory.RankCircuits.NSA
