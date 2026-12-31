module

public import OAI.NumberTheory.Langlands.Attr

@[expose] public section

/-!
# Elements in models of additive categories

Basic lemmas on the action of arrows and elements in biproducts.
The `pp_chase` simp set expands actions and reduces equations and quantifiers
on pair elements to their factors. Intended usage: `simp only [pp_chase]`.
-/

namespace OAI.NumberTheory.Langlands.ModelA

open scoped Ac

variable {C : Ac} (M : ModelA C) {X Y Z W : C}

attribute [pp_chase] act_aid act_seq act_add
attribute [pp_chase] map_zero map_add map_neg map_sub

@[pp_chase, simp] theorem act_zero (Y) (x : M.El X) :
    M.act (0 : Mor X Y) x = 0 :=
  add_left_cancel ((M.act_add (0 : Mor X Y) 0 x).symm.trans (by simp))

@[pp_chase, simp] theorem act_neg (f : Mor X Y) (x : M.El X) :
    M.act (-f) x = -M.act f x :=
  add_left_cancel ((M.act_add f (-f) x).symm.trans (by simp))

@[pp_chase, simp] theorem act_sub (f g : Mor X Y) (x : M.El X) :
    M.act (f - g) x = M.act f x - M.act g x := by
  simp [sub_eq_add_neg]

@[pp_chase] theorem act_inv_hom (e : IsoA X Y) (x : M.El X) :
    M.act e.inv (M.act e.hom x) = x := by
  rw [← act_seq, e.hom_inv, act_aid]

@[pp_chase, simp] theorem act_hom_inv (e : IsoA X Y) (y : M.El Y) :
    M.act e.hom (M.act e.inv y) = y := by
  rw [← act_seq, e.inv_hom, act_aid]

theorem zero_el (x : M.El 0) : x = 0 := by
  rw [← M.act_aid x, Mor.aid_zero, act_zero]

theorem zero_el_eq (x y : M.El 0) : x = y :=
  (M.zero_el x).trans (M.zero_el y).symm

@[pp_chase] theorem zero_el_eq_iff (x y : M.El 0) : x = y ↔ True :=
  iff_true_intro (M.zero_el_eq x y)

instance : Subsingleton (M.El 0) := ⟨M.zero_el_eq⟩

@[pp_chase] theorem forall_zero {P : M.El 0 → Prop} : (∀ x, P x) ↔ P 0 :=
  ⟨fun h => h 0, fun h x => (M.zero_el x).symm ▸ h⟩

@[pp_chase] theorem exists_zero {P : M.El 0 → Prop} : (∃ x, P x) ↔ P 0 :=
  ⟨fun ⟨x, h⟩ => M.zero_el x ▸ h, fun h => ⟨0, h⟩⟩

/-- Pair of elements in a biproduct. -/
def pair (x : M.El X) (y : M.El Y) : M.El (bip X Y) :=
  M.act bip.inl x + M.act bip.inr y

@[pp_chase, simp] theorem fst_pair (x : M.El X) (y : M.El Y) :
    M.act bip.fst (M.pair x y) = x := by
  rw [pair, map_add, ← act_seq, ← act_seq]
  simp

@[pp_chase, simp] theorem snd_pair (x : M.El X) (y : M.El Y) :
    M.act bip.snd (M.pair x y) = y := by
  rw [pair, map_add, ← act_seq, ← act_seq]
  simp

@[pp_chase, simp] theorem pair_eta (v : M.El (bip X Y)) :
    M.pair (M.act bip.fst v) (M.act bip.snd v) = v := by
  rw [pair, ← act_seq, ← act_seq, ← act_add, bip.total, act_aid]

@[pp_chase] theorem bip_eq (v w : M.El (bip X Y)) :
    v = w ↔ M.act bip.fst v = M.act bip.fst w ∧ M.act bip.snd v = M.act bip.snd w := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h, h'⟩
    rw [← M.pair_eta v, h, h', pair_eta]

@[simp] theorem pair_eq_pair {x x' : M.El X} {y y' : M.El Y} :
    M.pair x y = M.pair x' y' ↔ x = x' ∧ y = y' := by
  rw [bip_eq]
  simp

@[pp_chase, simp] theorem pair_zero (X Y) :
    M.pair (0 : M.El X) (0 : M.El Y) = 0 := by
  simp [pair]

@[pp_chase] theorem pair_add_pair (x x' : M.El X) (y y' : M.El Y) :
    M.pair x y + M.pair x' y' = M.pair (x+x') (y+y') := by
  rw [bip_eq]
  simp

@[pp_chase] theorem neg_pair (x : M.El X) (y : M.El Y) :
    -M.pair x y = M.pair (-x) (-y) := by
  rw [bip_eq]
  simp

@[pp_chase] theorem pair_sub_pair (x x' : M.El X) (y y' : M.El Y) :
    M.pair x y - M.pair x' y' = M.pair (x-x') (y-y') := by
  rw [bip_eq]
  simp

@[elab_as_elim] theorem bip_induction {P : M.El (bip X Y) → Prop} (h : ∀ x y, P (M.pair x y))
    (v) : P v :=
  M.pair_eta v ▸ h _ _

@[pp_chase] theorem forall_bip {P : M.El (bip X Y) → Prop} :
    (∀ v, P v) ↔ ∀ x y, P (M.pair x y) :=
  ⟨fun h _ _ => h _, fun h v => M.bip_induction h v⟩

@[pp_chase] theorem exists_bip {P : M.El (bip X Y) → Prop} :
    (∃ v, P v) ↔ ∃ x y, P (M.pair x y) :=
  ⟨fun ⟨v, h⟩ => ⟨_, _, (M.pair_eta v).symm ▸ h⟩,
   fun ⟨_, _, h⟩ => ⟨_, h⟩⟩

@[pp_chase] theorem act_inl (Y) (x : M.El X) :
    M.act bip.inl x = M.pair x (0 : M.El Y) := by
  simp [pair]

@[pp_chase] theorem act_inr (X) (y : M.El Y) :
    M.act bip.inr y = M.pair (0 : M.El X) y := by
  simp [pair]

@[pp_chase, simp] theorem act_lift (f : Mor X Y) (g : Mor X Z) (x : M.El X) :
    M.act (bip.lift f g) x = M.pair (M.act f x) (M.act g x) := by
  rw [bip.lift, pair, act_add, act_seq, act_seq]

@[pp_chase] theorem act_desc (f : Mor X Z) (g : Mor Y Z) (v : M.El (bip X Y)) :
    M.act (bip.desc f g) v =
      M.act f (M.act bip.fst v) + M.act g (M.act bip.snd v) := by
  rw [bip.desc, act_add, act_seq, act_seq]

@[simp] theorem act_desc_pair (f : Mor X Z) (g : Mor Y Z) (x : M.El X) (y : M.El Y) :
    M.act (bip.desc f g) (M.pair x y) = M.act f x + M.act g y := by
  rw [act_desc, fst_pair, snd_pair]

@[pp_chase] theorem act_map (f : Mor X Z) (g : Mor Y W) (v : M.El (bip X Y)) :
    M.act (bip.map f g) v =
      M.pair (M.act f (M.act bip.fst v)) (M.act g (M.act bip.snd v)) := by
  rw [bip.map, act_lift, act_seq, act_seq]

@[simp] theorem act_map_pair (f : Mor X Z) (g : Mor Y W) (x : M.El X) (y : M.El Y) :
    M.act (bip.map f g) (M.pair x y) = M.pair (M.act f x) (M.act g y) := by
  rw [act_map, fst_pair, snd_pair]

end OAI.NumberTheory.Langlands.ModelA
