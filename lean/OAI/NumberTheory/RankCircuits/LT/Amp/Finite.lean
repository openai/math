module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Split
public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Bank

open Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G]
variable {ι : Type} {X : ι → Type} [∀ i, Group (X i)] [∀ i, TopologicalSpace (X i)]
variable (b : Bank G X) {s t : Set ι}

section Batch
variable {α : Type} (f : α → ι) (hf : Function.Injective f)

def read : G →* (∀ a, X (f a)) where
  toFun x a := b.get (f a) x
  map_one' := funext fun _ => map_one _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

lemma read_apply (x a) : b.read f x a = b.get (f a) x := rfl

@[fun_prop] lemma continuous_read : Continuous (b.read f) :=
  continuous_pi fun _ => b.continuous_get _

variable (l : Finset α) (x : ∀ a, X (f a))

variable {f}
include hf

def batch : G :=
  l.noncommProd (fun a => b.send (f a) (x a)) (fun _ _ _ _ h => b.commute_send (hf.ne h) _ _)

lemma batch_mem : b.batch hf l x ∈ b.zone (f '' (l : Set α)) :=
  l.noncommProd_induction _ _ (· ∈ b.zone _) (fun _ _ => mul_mem) (one_mem _)
    (fun a ha => b.send_mem (s := f '' (l : Set α)) ⟨a,ha,rfl⟩ _)

lemma batch_insert [DecidableEq α] {a} (ha : a ∉ l) :
    b.batch hf (insert a l) x = b.send (f a) (x a) * b.batch hf l x :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ ha

lemma get_batch {a} (ha : a ∈ l) : b.get (f a) (b.batch hf l x) = x a := by
  classical
  have h : f a ∉ f '' (l.erase a : Set α) := by
    rintro ⟨c,hc,e⟩
    exact (Finset.mem_erase.mp hc).1 (hf e)
  rw [← Finset.insert_erase ha, b.batch_insert _ _ _ (Finset.notMem_erase _ _),
    map_mul, get_send, b.batch_mem hf _ x _ h, mul_one]

lemma batch_clip (g) : b.batch hf l (b.read f g) = b.clip (f '' (l : Set α)) g := by
  refine b.agree_zone (b.batch_mem _ _ _) (b.clip_mem _ _) ?_
  intro i hi
  rw [b.get_clip_of_mem hi]
  obtain ⟨a,ha,rfl⟩ := hi
  rw [b.get_batch _ _ _ ha, b.read_apply]

@[fun_prop] lemma continuous_batch : Continuous (b.batch hf l) := by
  refine b.continuous_of_late (fun i => ?_) ?_
  · by_cases h : i ∈ f '' (l : Set α)
    · obtain ⟨a,ha,rfl⟩ := h
      simp only [b.get_batch _ _ _ ha]
      exact continuous_apply _
    · simp only [fun x => b.batch_mem hf l x i h]; exact continuous_const
  · have : ∀ᶠ i in cofinite, i ∉ f '' (l : Set α) := by simpa only [eventually_cofinite, not_not, Set.ofPred_mem_eq] using (l.finite_toSet.image f)
    exact this.mono fun i hi x => by rw [b.batch_mem _ _ x i hi]; exact one_mem _

variable [Finite α] {s : Set ι}

def zoneBatch (e : Set.range f = s) : b.zone s ≃ₜ* (∀ a, X (f a)) := by
  letI := Fintype.ofFinite α
  exact {
    toFun := fun g => b.read f g
    invFun := fun x => ⟨b.batch hf Finset.univ x, by simpa [e] using b.batch_mem hf Finset.univ x⟩
    left_inv := fun g => Subtype.ext (by
      dsimp only
      rw [b.batch_clip, Finset.coe_univ, Set.image_univ, e, b.clip_of_mem g.property])
    right_inv := fun x => funext fun _ => b.get_batch hf _ _ (Finset.mem_univ _)
    map_mul' := fun _ _ => map_mul _ _ _
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

lemma zoneBatch_apply (e : Set.range f = s) (g) : b.zoneBatch hf e g = b.read f g := rfl

lemma surjective_read : Function.Surjective (b.read f) := by
  intro x
  obtain ⟨g,h⟩ := (b.zoneBatch hf rfl).surjective x
  exact ⟨g,h⟩

variable [ContinuousMul G]

lemma openMap_read : IsOpenMap (b.read f) := by
  have e : (b.read f : G → _) = b.zoneBatch hf rfl ∘ Prod.fst ∘ b.split (Set.range f) :=
    funext fun g => funext fun a => (b.get_clip_of_mem (Set.mem_range_self a) _).symm
  rw [e]
  exact (b.zoneBatch hf rfl).toHomeomorph.isOpenMap.comp
    (isOpenMap_fst.comp (b.split _).toHomeomorph.isOpenMap)

lemma proper_read (e : Set.range f = s) :
    IsProperMap (fun g : b.window s => b.read f g) := by
  subst s
  have e : (fun g : b.window (Set.range f) => b.read f g) =
      b.zoneBatch hf rfl ∘ Prod.fst ∘ b.splitWindow (Set.range f) :=
    funext fun g => funext fun a => (b.get_clip_of_mem (Set.mem_range_self a) _).symm
  rw [e]
  have : CompactSpace (b.tail (Set.range f)) :=
    isCompact_iff_compactSpace.mp (b.compact_patch _)
  exact (b.zoneBatch hf rfl).toHomeomorph.isProperMap.comp
    (isProperMap_fst_of_compactSpace.comp (b.splitWindow _).toHomeomorph.isProperMap)

end Batch

lemma clip_noncommProd (s : Finset ι) (g) :
    b.clip s g = s.noncommProd (fun i => b.send i (b.get i g))
      (fun _ _ _ _ h => b.commute_send h _ _) := by
  simpa only [Set.image_id] using! (b.batch_clip Function.injective_id s g).symm

abbrev view (s : Set ι) : G →* (∀ i : s, X i) := b.read Subtype.val

lemma view_apply (s : Set ι) (g i) : b.view s g i = b.get i g := rfl

def zoneView (h : s.Finite) : b.zone s ≃ₜ* (∀ i : s, X i) :=
  letI : Finite s := h
  b.zoneBatch Subtype.val_injective Subtype.range_val

lemma zoneView_apply (h : s.Finite) (g) : b.zoneView h g = b.view s g := rfl

lemma continuous_view (s) : Continuous (b.view s) := b.continuous_read _

lemma surjective_view (h : s.Finite) : Function.Surjective (b.view s) :=
  letI : Finite s := h
  b.surjective_read Subtype.val_injective

variable [ContinuousMul G]

lemma openMap_view (h : s.Finite) : IsOpenMap (b.view s) :=
  letI : Finite s := h
  b.openMap_read Subtype.val_injective

lemma proper_view (h : s.Finite) :
    IsProperMap (fun g : b.window s => b.view s g) :=
  letI : Finite s := h
  b.proper_read Subtype.val_injective Subtype.range_val

end OAI.NumberTheory.RankCircuits.LT.Bank
