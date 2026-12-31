module

public import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.RelA
public import OAI.NumberTheory.Langlands.SbFactor

/-!
# Algebra of linear relations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W : C} {ι κ : Type*}


namespace RelA

variable {R R' : RelA X Y} {x x' : El X} {y y' : El Y}

open bip

@[simp] theorem zero (R : RelA X Y) : R 0 0 := pair_mem_sb.mp (by simp)

theorem add (R : RelA X Y) (h : R x y) (h' : R x' y') : R (x + x') (y + y') := by
  simpa using R.sb.add_mem (pair_mem_sb.mpr h) (pair_mem_sb.mpr h')

theorem sub (R : RelA X Y) (h : R x y) (h' : R x' y') : R (x - x') (y - y') := by
  simpa using R.sb.sub_mem (pair_mem_sb.mpr h) (pair_mem_sb.mpr h')

theorem neg (R : RelA X Y) (h : R x y) : R (-x) (-y) := by simpa using R.sub R.zero h

@[simp] theorem neg_iff : R (-x) (-y) ↔ R x y :=
  ⟨fun h => by simpa using R.neg h, R.neg⟩

instance : Lattice (RelA X Y) where
  sup R S := ofSb (R.sb ⊔ S.sb)
  le_sup_left R S := by rw [← sb_le, sb_ofSb]; exact le_sup_left
  le_sup_right R S := by rw [← sb_le, sb_ofSb]; exact le_sup_right
  sup_le R S T h h' := by rw [← sb_le, sb_ofSb]; exact sup_le (sb_le.mpr h) (sb_le.mpr h')
  inf R S := ⟨fun x y => R x y ∧ S x y, R.sb.isSb_inf S.sb⟩
  inf_le_left _ _ _ _ := And.left
  inf_le_right _ _ _ _ := And.right
  le_inf _ _ _ h h' _ _ ht := ⟨h ht, h' ht⟩

instance : BoundedOrder (RelA X Y) where
  top := ⟨fun _ _ => True, (⊤ : Sb (bip X Y)).isSb⟩
  le_top _ _ _ _ := trivial
  bot := ⟨fun x y => x = 0 ∧ y = 0, ((⊥ : Sb (bip X Y)).isSb.congr fun p =>
    Sb.mem_bot.trans <| by rw [← pair_eq_zero, pair_eta])⟩
  bot_le R := by rintro _ _ ⟨rfl, rfl⟩; exact R.zero

@[simp] theorem inf_rel : (R ⊓ R' : RelA X Y) x y ↔ R x y ∧ R' x y := .rfl

@[simp] theorem sb_inf (R R' : RelA X Y) : (R ⊓ R').sb = R.sb ⊓ R'.sb := rfl
@[simp] theorem sb_sup (R R' : RelA X Y) : (R ⊔ R').sb = R.sb ⊔ R'.sb := sb_ofSb _

@[simp] theorem top_rel (x y) : (⊤ : RelA X Y) x y := trivial

@[simp] theorem bot_rel : (⊥ : RelA X Y) x y ↔ x = 0 ∧ y = 0 := .rfl

@[simp] theorem sb_top : (⊤ : RelA X Y).sb = ⊤ := rfl
@[simp] theorem sb_bot : (⊥ : RelA X Y).sb = ⊥ := by
  ext; simp [← pair_eq_zero]

theorem sup_rel : (R ⊔ R' : RelA X Y) x y ↔
    ∃ a b, R a b ∧ ∃ a' b', R' a' b' ∧ a + a' = x ∧ b + b' = y := by
  rw [← pair_mem_sb, sb_sup, Sb.mem_sup]
  constructor
  · rintro ⟨p, hp, q, hq, h⟩
    exact ⟨_, _, hp, _, _, hq,
      by rw [← Mor.map_add, h, fst_pair], by rw [← Mor.map_add, h, snd_pair]⟩
  · rintro ⟨_, _, h, _, _, h', rfl, rfl⟩
    exact ⟨_, pair_mem_sb.mpr h, _, pair_mem_sb.mpr h', el_ext (by simp) (by simp)⟩

/-- View as subobjects. -/
def sbIso (X Y : C) : RelA X Y ≃o Sb (bip X Y) where
  toFun := sb
  invFun := ofSb
  left_inv := ofSb_sb
  right_inv := sb_ofSb
  map_rel_iff' := sb_le

/-- Reverse relations. -/
def flipIso (X Y : C) : RelA X Y ≃o RelA Y X where
  toFun := flip
  invFun := flip
  left_inv := flip_flip
  right_inv := flip_flip
  map_rel_iff' := flip_le_flip

@[simp] theorem flip_sup (R S : RelA X Y) : (R ⊔ S).flip = R.flip ⊔ S.flip :=
  (flipIso X Y).map_sup R S

@[simp] theorem flip_inf (R S : RelA X Y) : (R ⊓ S).flip = R.flip ⊓ S.flip := rfl

@[simp] theorem flip_top : (⊤ : RelA X Y).flip = ⊤ := rfl

@[simp] theorem flip_bot : (⊥ : RelA X Y).flip = ⊥ := ext fun _ _ => and_comm

theorem seq_mono {S S' : RelA Y Z} (h : R ≤ R') (h' : S ≤ S') :
    R ≫ᵣ S ≤ R' ≫ᵣ S' := fun _ _ ⟨_, hr, hs⟩ => ⟨_, h hr, h' hs⟩

theorem push_le_push {A A' : Sb X} (h : R ≤ R') (h' : A ≤ A') :
    R.push A ≤ R'.push A' := fun _ ⟨_, ha, hr⟩ => ⟨_, h' ha, h hr⟩

theorem push_mono (R : RelA X Y) : Monotone R.push :=
  fun _ _ h => push_le_push le_rfl h

variable (R)

@[simp] theorem push_top : R.push ⊤ = R.range := by ext; simp [mem_push, mem_range]
@[simp] theorem pull_top : R.pull ⊤ = R.dom := R.flip.push_top

@[simp] theorem push_bot : R.push ⊥ = R.mulVal := by ext; simp [mem_push, mem_mulVal]
@[simp] theorem pull_bot : R.pull ⊥ = R.ker := R.flip.push_bot

@[simp] theorem range_flip : R.flip.range = R.dom := rfl
@[simp] theorem dom_flip : R.flip.dom = R.range := rfl
@[simp] theorem ker_flip : R.flip.ker = R.mulVal := rfl
@[simp] theorem mulVal_flip : R.flip.mulVal = R.ker := rfl

theorem push_flip : R.flip.push = R.pull := rfl
@[simp] theorem pull_flip : R.flip.pull = R.push := rfl

theorem ker_le_dom : R.ker ≤ R.dom := fun _ h => ⟨_, h⟩

theorem mulVal_le_range : R.mulVal ≤ R.range := R.flip.ker_le_dom

theorem push_le_range (A : Sb X) : R.push A ≤ R.range := by
  simpa using R.push_mono (le_top (a := A))

theorem mulVal_le_push (A : Sb X) : R.mulVal ≤ R.push A :=
  fun _ h => ⟨_, A.zero_mem, h⟩

theorem push_inf_dom (A : Sb X) : R.push (A ⊓ R.dom) = R.push A :=
  le_antisymm (R.push_mono inf_le_left) fun _ ⟨_, ha, hr⟩ => ⟨_, ⟨ha, _, hr⟩, hr⟩

theorem sub_mem_ker (h : R x y) (h' : R x' y) : x - x' ∈ R.ker :=
  mem_ker.mpr <| by simpa using R.sub h h'

theorem sub_mem_mulVal (h : R x y) (h' : R x y') : y - y' ∈ R.mulVal :=
  R.flip.sub_mem_ker h h'

theorem add_of_mem_ker (h : R x y) (h' : x' ∈ R.ker) : R (x + x') y := by simpa using R.add h h'

theorem add_of_mem_mulVal (h : R x y) (h' : y' ∈ R.mulVal) : R x (y + y') :=
  R.flip.add_of_mem_ker h h'

theorem eq_of_mulVal_bot (hm : R.mulVal = ⊥) (h : R x y) (h' : R x y') : y = y' :=
  sub_eq_zero.mp (show y - y' ∈ (⊥ : Sb Y) from hm ▸ R.sub_mem_mulVal h h')

theorem pull_push (A : Sb X) : R.pull (R.push A) = A ⊓ R.dom ⊔ R.ker := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨_, ha, hr'⟩, hr⟩
    exact Sb.mem_sup_iff.mpr ⟨_, ⟨ha, _, hr'⟩, R.sub_mem_ker hr hr'⟩
  · rintro _ ⟨_, ⟨ha, _, hr⟩, _, hk, rfl⟩
    exact ⟨_, ⟨_, ha, hr⟩, R.add_of_mem_ker hr hk⟩

theorem push_pull (B : Sb Y) : R.push (R.pull B) = B ⊓ R.range ⊔ R.mulVal := R.flip.pull_push B

theorem push_sup {A B : Sb X} (h : A ≤ R.dom) :
    R.push (A ⊔ B) = R.push A ⊔ R.push B := by
  refine le_antisymm ?_ (sup_le (R.push_mono le_sup_left) (R.push_mono le_sup_right))
  rintro _ ⟨_, ⟨_, ha, _, hb, rfl⟩, hr⟩
  obtain ⟨_, hr'⟩ := h ha
  exact Sb.mem_sup_iff.mpr ⟨_, ⟨_, ha, hr'⟩, _, hb, by simpa using R.sub hr hr'⟩

theorem push_inf {A B : Sb X} (h : R.ker ≤ A) :
    R.push (A ⊓ B) = R.push A ⊓ R.push B := by
  refine le_antisymm (le_inf (R.push_mono inf_le_left) (R.push_mono inf_le_right)) ?_
  rintro _ ⟨⟨_, ha, hr⟩, _, hb, hr'⟩
  exact ⟨_, ⟨by simpa using A.add_mem (h (R.sub_mem_ker hr' hr)) ha, hb⟩, hr'⟩

@[simp] theorem push_ker : R.push R.ker = R.mulVal := by simpa using R.push_pull ⊥
@[simp] theorem push_dom : R.push R.dom = R.range := by simpa using R.push_inf_dom ⊤

theorem push_sup_ker (A : Sb X) : R.push (A ⊔ R.ker) = R.push A := by
  rw [sup_comm, R.push_sup R.ker_le_dom, push_ker, sup_eq_right.mpr (R.mulVal_le_push _)]

@[simp] theorem seq_flip_self : R ≫ᵣ R.flip ≫ᵣ R = R := by
  apply le_antisymm
  · rintro _ _ ⟨_, hr, _, hr', hr''⟩
    simpa using R.add (R.sub hr hr') hr''
  · exact fun _ _ hr => ⟨_, hr, _, hr, hr⟩

theorem seq_flip_rel : (R ≫ᵣ R.flip) x x' ↔ x ∈ R.dom ∧ x' - x ∈ R.ker := by
  constructor
  · rintro ⟨_, hr, hr'⟩
    exact ⟨⟨_, hr⟩, R.sub_mem_ker hr' hr⟩
  · rintro ⟨⟨_, hr⟩, hk⟩
    exact ⟨_, hr, flip_rel.mpr (by simpa using R.add_of_mem_ker hr hk)⟩

@[simp] theorem refl_push (A : Sb X) : (refl X).push A = A := by ext; simp [mem_push]
@[simp] theorem refl_pull (A : Sb X) : (refl X).pull A = A := by simp [pull]

@[simp] theorem dom_refl : (refl X).dom = ⊤ := by ext; simp [mem_dom]
@[simp] theorem range_refl : (refl X).range = ⊤ := by ext; simp [mem_range]
@[simp] theorem ker_refl : (refl X).ker = ⊥ := by ext; simp [mem_ker]
@[simp] theorem mulVal_refl : (refl X).mulVal = ⊥ := by simp [mulVal]

variable (S : RelA Y Z)

theorem seq_push (A : Sb X) : (R ≫ᵣ S).push A = S.push (R.push A) :=
  Sb.ext fun _ =>
    ⟨fun ⟨_, ha, _, hr, hs⟩ => ⟨_, ⟨_, ha, hr⟩, hs⟩,
     fun ⟨_, ⟨_, ha, hr⟩, hs⟩ => ⟨_, ha, _, hr, hs⟩⟩

theorem seq_pull (B : Sb Z) : (R ≫ᵣ S).pull B = R.pull (S.pull B) := by
  simp [pull, seq_push]

theorem range_seq : (R ≫ᵣ S).range = S.push R.range := by simpa using R.seq_push S ⊤

theorem range_mono : Monotone (range : RelA X Y → _) := fun _ _ h _ ⟨_, hr⟩ => ⟨_, h hr⟩

theorem dom_seq : (R ≫ᵣ S).dom = R.pull S.dom := by simpa using R.seq_pull S ⊤

theorem dom_mono : Monotone (dom : RelA X Y → _) := fun _ _ h _ ⟨_, hr⟩ => ⟨_, h hr⟩

theorem ker_seq : (R ≫ᵣ S).ker = R.pull S.ker := by simpa using R.seq_pull S ⊥

theorem ker_mono : Monotone (ker : RelA X Y → _) := fun _ _ h _ hr => h hr

theorem mulVal_seq : (R ≫ᵣ S).mulVal = S.push R.mulVal := by simpa using R.seq_push S ⊥

theorem mulVal_mono : Monotone (mulVal : RelA X Y → _) := fun _ _ h _ hr => h hr

variable (f : Mor X Y)

@[simp] theorem range_asRel : f.asRel.range = f.range := rfl
@[simp] theorem dom_asRel : f.asRel.dom = ⊤ := by ext; simp [mem_dom]
@[simp] theorem ker_asRel : f.asRel.ker = f.ker := rfl
@[simp] theorem mulVal_asRel : f.asRel.mulVal = ⊥ := by ext; simp [mem_mulVal, eq_comm]

@[simp] theorem asRel_push (A : Sb X) : f.asRel.push A = f.push A := rfl
@[simp] theorem asRel_pull (B : Sb Y) : f.asRel.pull B = f.pull B := by ext; simp [mem_pull]

theorem flip_asRel (e : IsoA X Y) : e.hom.asRel.flip = e.inv.asRel := by
  ext
  exact ⟨fun h => by rw [flip_rel, asRel_rel] at h; simp [← h],
    fun h => by rw [asRel_rel] at h; simp [← h]⟩

theorem exists_mor (hd : R.dom = ⊤) (hm : R.mulVal = ⊥) :
    ∃ f : Mor X Y, f.asRel = R := by
  have hg : R.sb.IsGraph := by
    intro x
    obtain ⟨y, hr⟩ : x ∈ R.dom := hd.symm ▸ Sb.mem_top _
    exact ⟨y, pair_mem_sb.mpr hr, fun _ h => R.eq_of_mulVal_bot hm (pair_mem_sb.mp h) hr⟩
  obtain ⟨f, hf⟩ := hg.exists_graph
  exact ⟨f, (sbIso _ _).injective hf⟩

/-- Make a morphism out of a total, single-valued relation. -/
def toMor (hd : R.dom = ⊤) (hm : R.mulVal = ⊥) : Mor X Y :=
  (R.exists_mor hd hm).choose

@[simp] theorem toMor_asRel (hd : R.dom = ⊤) (hm : R.mulVal = ⊥) :
    (R.toMor hd hm).asRel = R :=
  (R.exists_mor hd hm).choose_spec

theorem toMor_apply (hd : R.dom = ⊤) (hm : R.mulVal = ⊥) :
    R.toMor hd hm x = y ↔ R x y := by rw [← asRel_rel, toMor_asRel]

@[simp] theorem rel_toMor (hd : R.dom = ⊤) (hm : R.mulVal = ⊥) :
    R x (R.toMor hd hm x) := (R.toMor_apply hd hm).mp rfl

theorem push_eq (A : Sb X) :
    R.push A = snd.push (R.sb ⊓ fst.pull A) := by
  ext y
  constructor
  · rintro ⟨x, ha, hr⟩
    exact ⟨pair x y, by simp [ha, hr], by simp⟩
  · rintro ⟨_, ⟨hr, ha⟩, rfl⟩
    exact ⟨_, ha, hr⟩

theorem pull_eq (B : Sb Y) :
    R.pull B = fst.push (R.sb ⊓ snd.pull B) := by
  ext x
  constructor
  · rintro ⟨y, hb, hr⟩
    exact ⟨pair x y, by simpa [hb] using hr, by simp⟩
  · rintro ⟨_, ⟨hr, hb⟩, rfl⟩
    exact ⟨_, hb, hr⟩

theorem dom_eq : R.dom = fst.push R.sb := by simpa using R.pull_eq ⊤

theorem range_eq : R.range = snd.push R.sb := by simpa using R.push_eq ⊤

theorem ker_eq : R.ker = inl.pull R.sb := by ext; simp [mem_ker]

theorem mulVal_eq : R.mulVal = inr.pull R.sb := by ext; simp [mem_mulVal]

theorem sb_flip : R.flip.sb = (swap X Y).hom.push R.sb := by
  rw [IsoA.push_eq_pull]
  ext; simp [swap]

/-- Product of two relations. -/
def prod (R' : RelA Z W) : RelA (bip X Z) (bip Y W) := ⟨
  fun p q => R (fst.act p) (fst.act q) ∧ R' (snd.act p) (snd.act q),
  ((R.restrict (fst ≫ₐ fst) (snd ≫ₐ fst)).isSb_inf
    (R'.restrict (fst ≫ₐ snd) (snd ≫ₐ snd))).congr (by simp)⟩

variable (T : RelA Z W)

@[simp] theorem prod_rel (p q) : R.prod T p q ↔
    R (fst.act p) (fst.act q) ∧ T (snd.act p) (snd.act q) := .rfl

@[simp] theorem flip_prod : (R.prod T).flip = R.flip.prod T.flip := rfl

@[simp] theorem range_prod : (R.prod T).range = R.range.prod T.range := by
  ext
  constructor
  · rintro ⟨_, hr, ht⟩
    exact ⟨⟨_, hr⟩, _, ht⟩
  · rintro ⟨⟨x, hr⟩, z, ht⟩
    exact ⟨pair x z, by simp; exact ⟨hr, ht⟩⟩

@[simp] theorem dom_prod : (R.prod T).dom = R.dom.prod T.dom := R.flip.range_prod T.flip

@[simp] theorem ker_prod : (R.prod T).ker = R.ker.prod T.ker := by ext; simp [mem_ker]

@[simp] theorem mulVal_prod : (R.prod T).mulVal = R.mulVal.prod T.mulVal :=
  R.flip.ker_prod T.flip

theorem prod_push (A : RelA X Z) : (R.prod T).push A.sb = (R.flip ≫ᵣ A ≫ᵣ T).sb := by
  ext
  constructor
  · rintro ⟨_, ha, hr, ht⟩
    exact ⟨_, hr, _, ha, ht⟩
  · rintro ⟨x, hr, z, ha, ht⟩
    exact ⟨pair x z, pair_mem_sb.mpr ha, by simp; exact ⟨hr, ht⟩⟩

theorem sb_seq : (R ≫ᵣ S).sb = ((refl X).prod S).push R.sb := by simp [prod_push]

end RelA
end OAI.NumberTheory.Langlands
