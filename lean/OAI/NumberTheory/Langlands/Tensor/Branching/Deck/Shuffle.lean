module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Twist

/-!
# Sorting within bundles

An expansion pattern is one bit per position. Within each bundle
we shuffle according to the local pattern to put it in canonical form.
Hence the shuffle commutes with relabeling the bundles.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching.Deck

open Finset Classical

section Slots

variable {α : Type} [DecidableEq α]

private def canon (d : Finset α) (n : ℕ) :=
  if h : ∃ s ⊆ d, #s = n then h.choose else ∅

private theorem toCanon (d s : Finset α) :
    ∃ f : α → α, s ⊆ d → (∀ x ∈ d, f x ∈ d ∧ (f x ∈ canon d #s ↔ x ∈ s)) ∧
      Set.InjOn f d := by
  by_cases h : s ⊆ d
  swap; · exact ⟨id, fun k => (h k).elim⟩
  let t := canon d #s
  obtain ⟨ht,e⟩ : t ⊆ d ∧ #t = #s := by
    have k : ∃ t ⊆ d, #t = #s := ⟨s,h,rfl⟩
    simpa [t,canon,k] using k.choose_spec
  let a : s ≃ t := Fintype.equivOfCardEq (by simp [e])
  let b : ↥(d \ s) ≃ ↥(d \ t) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_coe,card_sdiff_of_subset h,card_sdiff_of_subset ht,e])
  let f x := if k : x ∈ s then (a ⟨x,k⟩).val
    else if k : x ∈ d \ s then (b ⟨x,k⟩).val else x
  have hf (x) (hx : x ∈ d) : f x ∈ d ∧ (f x ∈ t ↔ x ∈ s) := by
    by_cases k : x ∈ s
    · simp [f,k,ht (a ⟨x,k⟩).property]
    · have j := mem_sdiff.mpr ⟨hx,k⟩
      simpa [f,k,hx] using mem_sdiff.mp (b ⟨x,j⟩).property
  refine ⟨f, fun _ => ⟨hf,?_⟩⟩
  intro x hx y hy k
  have m : x ∈ s ↔ y ∈ s := by rw [←(hf x hx).2,←(hf y hy).2,k]
  dsimp [f] at k
  by_cases i : x ∈ s
  · rw [dite_eq_left i,dite_eq_left (m.mp i)] at k
    exact congrArg Subtype.val (a.injective (Subtype.ext k))
  · have j := mt m.mpr i
    rw [dite_eq_right i,dite_eq_right j,dite_eq_left (mem_sdiff.mpr ⟨hx,i⟩),
      dite_eq_left (mem_sdiff.mpr ⟨hy,j⟩)] at k
    exact congrArg Subtype.val (b.injective (Subtype.ext k))

end Slots

variable {ι : Type} (d : Deck ι)

private def slots (b : d.B) :=
  (univ.filter fun p => d.bundle p = b).image d.slot

private def hits (x : d.P → Bool) (b : d.B) :=
  (univ.filter fun p => d.bundle p = b ∧ x p).image d.slot

private theorem hits_sub (x b) : d.hits x b ⊆ d.slots b :=
  image_subset_image (by intro p; simp; tauto)

public def counts (x : d.P → Bool) (b : d.B) : Fin (d.length+1) :=
  ⟨#(d.hits x b),Nat.lt_succ_of_le (by simpa using card_le_univ (d.hits x b))⟩

public def mask (c : d.B → Fin (d.length+1)) (p : d.P) : Bool :=
  decide (d.slot p ∈ canon (d.slots (d.bundle p)) (c (d.bundle p)))

private theorem slot_mem (p) : d.slot p ∈ d.slots (d.bundle p) :=
  mem_image.mpr ⟨p, by simp,rfl⟩

private theorem exists_shuffle (x : d.P → Bool) :
    ∃ e : Equiv.Perm d.P, ∀ p,
      d.bundle (e p) = d.bundle p ∧
      d.slot (e p) =
        (toCanon (d.slots (d.bundle p)) (d.hits x (d.bundle p))).choose (d.slot p) := by
  have ex (p) : ∃ q, d.bundle q = d.bundle p ∧ d.slot q =
      (toCanon (d.slots (d.bundle p)) (d.hits x (d.bundle p))).choose (d.slot p) := by
    have := ((toCanon _ _).choose_spec (d.hits_sub x (d.bundle p))).1 _ (d.slot_mem p)
    simpa [slots] using this.1
  choose f hf using ex
  have inj : Function.Injective f := by
    intro p q e
    have k : d.bundle p = d.bundle q := by rw [←(hf p).1,e,(hf q).1]
    apply d.sep _ _ k
    have sp : d.slot p ∈ d.slots (d.bundle q) := k ▸ d.slot_mem p
    apply ((toCanon _ _).choose_spec (d.hits_sub x (d.bundle q))).2 sp (d.slot_mem q)
    rw [←(hf q).2,←k,←(hf p).2,e]
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj),hf⟩

public def shuffle (x : d.P → Bool) : Equiv.Perm d.P :=
  (d.exists_shuffle x).choose

public theorem bundle_shuffle (x p) : d.bundle (d.shuffle x p) = d.bundle p :=
  ((d.exists_shuffle x).choose_spec p).1

private theorem slot_shuffle (x p) :
    d.slot (d.shuffle x p) =
      (toCanon (d.slots (d.bundle p)) (d.hits x (d.bundle p))).choose (d.slot p) :=
  ((d.exists_shuffle x).choose_spec p).2

public theorem mask_shuffle (x p) : d.mask (d.counts x) (d.shuffle x p) = x p := by
  unfold mask
  rw [bundle_shuffle,slot_shuffle,Bool.eq_iff_iff,decide_eq_true_eq]
  refine (((toCanon _ _).choose_spec (d.hits_sub x _)).1 _ (d.slot_mem p)).2.trans ?_
  simp only [hits,mem_image,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨q,⟨h,k⟩,e⟩ => d.sep q p h e ▸ k,fun h => ⟨p,⟨rfl,h⟩,rfl⟩⟩

public theorem shuffle_local {x y : d.P → Bool} {p}
    (h : ∀ q, d.bundle q = d.bundle p → x q = y q) :
    d.shuffle x p = d.shuffle y p := by
  have eq : d.hits x (d.bundle p) = d.hits y (d.bundle p) := by
    unfold hits
    congr 1
    exact filter_congr fun q _ => and_congr_right (fun k => by rw [h q k])
  exact d.sep _ _ (by rw [bundle_shuffle,bundle_shuffle]) (by rw [slot_shuffle,slot_shuffle,eq])

public theorem shuffle_perm (x l p) :
    d.shuffle x (d.perm l p) = d.perm l (d.shuffle (x ∘ d.perm l) p) := by
  apply d.sep
  · rw [bundle_shuffle,d.perm_bundle,bundle_shuffle]
  · have eq : d.slots (d.bundle (d.perm l p)) = d.slots (d.bundle p) := by
      ext
      simp only [slots,mem_image,mem_filter,mem_univ,true_and]
      rw [←(d.perm l).exists_congr_right]
      simp only [d.perm_bundle,d.perm_slot]
    have eq' : d.hits x (d.bundle (d.perm l p)) = d.hits (x ∘ d.perm l) (d.bundle p) := by
      ext
      simp only [hits,mem_image,mem_filter,mem_univ,true_and]
      rw [←(d.perm l).exists_congr_right]
      simp only [d.perm_bundle,d.perm_slot,Function.comp_apply]
    rw [d.perm_slot,slot_shuffle,slot_shuffle,eq,eq',d.perm_slot]

/-- Slice identifier, recording counts before and after permutation. -/
public abbrev Slice := (d.B → Fin (d.length+1)) × (d.B → Fin (d.length+1))

@[expose] public def slice (l : d.Letter) (x : d.P → Bool) : d.Slice :=
  (d.counts x,d.counts (x ∘ d.perm l))

@[expose] public def Valid (s : d.Slice) (l : d.Letter) : Prop :=
  ∃ x, d.slice l x = s

public theorem mask_perm {s : d.Slice} {l} (h : d.Valid s l) (p) :
    d.mask s.1 (d.perm l p) = d.mask s.2 p := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨p,rfl⟩ := (d.shuffle (x ∘ d.perm l)).surjective p
  rw [←shuffle_perm]
  simp [slice,mask_shuffle]

variable {d} {s : d.Slice} (r : {l // d.Valid s l})

@[expose] public def rePerm (l : {l // d.Valid s l}) : Equiv.Perm d.P :=
  (d.perm r).symm.trans (d.perm l)

public theorem mask_rePerm (l : {l // d.Valid s l}) (p) :
    d.mask s.1 (rePerm r l p) = d.mask s.1 p := by
  simp [rePerm,d.mask_perm l.property,←d.mask_perm r.property]

/-- Subdeck for a fixed slice and bit-value, reindexing the second
page with a reference valid letter. -/
@[expose] public def cut (b : Bool) : Deck ι where
  P := {p // d.mask s.1 p = b}
  B := d.B
  Letter := {l // d.Valid s l}
  existsLetter := ⟨r⟩
  length := d.length
  bundle p := d.bundle p
  slot p := d.slot p
  sep p q h k := Subtype.ext (d.sep p q h k)
  index := d.index
  perm l := Equiv.subtypeEquiv (rePerm r l) (fun p => by simp [mask_rePerm])
  perm_slot l p := by
    change d.slot (d.perm l ((d.perm r).symm p)) = _
    rw [d.perm_slot,← d.perm_slot r,(d.perm r).apply_symm_apply]
  perm_bundle l p q := by
    change d.bundle (d.perm l ((d.perm r).symm p)) =
      d.bundle (d.perm l ((d.perm r).symm q)) ↔ _
    rw [d.perm_bundle,←d.perm_bundle r,(d.perm r).apply_symm_apply,(d.perm r).apply_symm_apply]
  perm_index l p := by
    change d.index (d.bundle (d.perm l ((d.perm r).symm p))) = _
    rw [d.perm_index,← d.perm_index r,(d.perm r).apply_symm_apply]


@[expose] public def pos {b} (p : (cut r b).P) : d.P :=
  (p : {p // d.mask s.1 p = b}).val

public theorem cut_cover {X Y} (f : Fold ι X Y) (x : X) (p : d.P) :
    ∃ b, ∃ q : (cut r b).P, (cut r b).site f q x = d.site f p x ∧
      ∀ l : {l // d.Valid s l},
       pos r ((cut r b).pre l (f.page x) q) = d.pre l (f.page x) p := by
  cases f.page x
  · exact ⟨d.mask s.1 p,⟨p,rfl⟩,rfl,fun _ => rfl⟩
  · refine ⟨_,⟨d.perm r p,rfl⟩,?_,?_⟩
    · change f.atSite (d.index (d.bundle (d.perm r p))) x = _
      rw [d.perm_index]; rfl
    · intro l
      change d.perm l ((d.perm r).symm (d.perm r p)) = _
      rw [(d.perm r).symm_apply_apply]; rfl

public theorem shuffle_pre (d : Deck ι) (x l b p) :
    d.shuffle x (d.pre l b p) = d.pre l b (d.shuffle (x ∘ d.pre l b) p) := by
  cases b
  · rfl
  · exact shuffle_perm ..

public theorem cut_prod {M : Type*} [CommMonoid M] (w : d.P → M) :
    ∏ b, ∏ q : (cut r b).P, w (pos r q) = ∏ p, w p := by
  exact Fintype.prod_fiberwise (d.mask s.1) w
end OAI.NumberTheory.Langlands.Tensor.Branching.Deck
