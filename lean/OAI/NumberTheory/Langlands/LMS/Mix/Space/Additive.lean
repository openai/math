module

public import OAI.NumberTheory.Langlands.LMS.Mix.Space

/-!
# Additive coherence via arrows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Mix

open scoped Ac

universe u

variable {C : Ac.{u}} [Tensor C] [Rows C] [Rows.Mixable C]
  {X Y Z : C} {A B D : Row C} {g : Rows.Grade C}
  {S : LMS C}

namespace Space

structure Arr (x : Space S X) (f : Mor X Y) (y : Space S Y) : Prop where
  app (g : _) : Fiber.Arr (x g) f (y g)

variable {x : Space S X} {y : Space S Y} {z : Space S Z} {f : Mor X Y}

theorem Arr.seq (h : Arr x f y) {k} (h' : Arr y k z) : Arr x (f ≫ₐ k) z :=
  ⟨fun _ => (h.app _).seq (h'.app _)⟩

theorem Arr.add (h : Arr x f y) {k} (h' : Arr x k y) : Arr x (f + k) y :=
  ⟨fun _ => (h.app _).add (h'.app _)⟩

theorem Arr.shift (h : Arr x f y) (t) : Arr (shift x t) f (shift y t) :=
  ⟨fun _ => (h.app _).offset _⟩

theorem Arr.sup (h : Arr x f y) {x' y'} (h' : Arr x' f y') : Arr (x ⊔ x') f (y ⊔ y') :=
  ⟨fun _ => (h.app _).sup (h'.app _)⟩

theorem arr_zero : Arr x 0 y := ⟨fun _ => Fiber.arr_zero⟩

theorem arr_orig (f : Mor X Y) : Arr (0 : Space S X) f 0 := ⟨fun _ => Fiber.arr_zero_zero _⟩

@[simp] theorem arr_id {x' : Space S X} : Arr x (aid X) x' ↔ x ≤ x' := by
  exact ⟨fun h g => Fiber.arr_id.mp (h.app g), fun h => ⟨fun g => Fiber.arr_id.mpr (h g)⟩⟩

theorem tr_hom (e : IsoA X Y) (x : Space S X) : Arr x e.hom (tr e x) :=
  ⟨fun _ => Fiber.tr_hom _ _⟩

theorem tr_inv (e : IsoA X Y) (x : Space S X) : Arr (tr e x) e.inv x :=
  ⟨fun _ => Fiber.tr_inv _ _⟩

theorem arr_from_tr (e : IsoA X Y) {f} :
    Arr (tr e x) f z ↔ Arr x (e.hom ≫ₐ f) z :=
  ⟨fun h => (tr_hom ..).seq h, fun h => by simpa using (tr_inv e x).seq h⟩

theorem arr_to_tr (e : IsoA X Y) {f} :
    Arr z f (tr e x) ↔ Arr z (f ≫ₐ e.inv) x :=
  ⟨fun h => h.seq (tr_inv ..), fun h => by simpa using h.seq (tr_hom e x)⟩

theorem tr_eq {e : IsoA X Y} (h : Arr x e.hom y) (k : Arr y e.inv x) : tr e x = y :=
  le_antisymm (by simpa using (tr_inv e x).seq h) (by simpa using k.seq (tr_hom e x))

variable (x y)

@[simp] theorem tr_refl : tr (.refl X) x = x := tr_eq (arr_id.mpr le_rfl) (arr_id.mpr le_rfl)

theorem tr_trans (e : IsoA X Y) (i : IsoA Y Z) :
    tr (e.trans i) x = tr i (tr e x) :=
  tr_eq ((tr_hom e x).seq (tr_hom ..)) ((tr_inv ..).seq (tr_inv e x))

@[simp] theorem tr_symm_tr (e : IsoA X Y) : tr e.symm (tr e x) = x :=
  tr_eq (tr_inv ..) (tr_hom ..)

@[simp] theorem tr_tr_symm (e : IsoA X Y) : tr e (tr e.symm y) = y :=
  tr_eq (tr_inv ..) (tr_hom e.symm y)

theorem tr_surjective (e : IsoA X Y) :
    Function.Surjective (tr e : Space S X → _) :=
  fun _ => ⟨_, tr_tr_symm ..⟩

@[simp] theorem tr_zero (e : IsoA X Y) : tr e (0 : Space S X) = 0 :=
  tr_eq (arr_orig _) (arr_orig _)

theorem tr_shift (e : IsoA X Y) (t) : tr e (shift x t) = shift (tr e x) t :=
  tr_eq ((tr_hom ..).shift _) ((tr_inv ..).shift _)

theorem tr_sup (e : IsoA X Y) (x' : Space S X) :
    tr e (x ⊔ x') = tr e x ⊔ tr e x' :=
  tr_eq ((tr_hom ..).sup (tr_hom ..)) ((tr_inv ..).sup (tr_inv ..))

theorem tr_mono (e : IsoA X Y) : Monotone (tr e : Space S X → _) := by
  intro x x' h
  rw [← sup_eq_right] at h ⊢
  rw [← tr_sup, h]

theorem pair_fst : Arr (pair x y) bip.fst x := ⟨fun _ => (Fiber.isPair ..).fst⟩
theorem pair_snd : Arr (pair x y) bip.snd y := ⟨fun _ => (Fiber.isPair ..).snd⟩
theorem pair_inl : Arr x bip.inl (pair x y) := ⟨fun _ => (Fiber.isPair ..).inl⟩
theorem pair_inr : Arr y bip.inr (pair x y) := ⟨fun _ => (Fiber.isPair ..).inr⟩

variable {x y}

theorem arr_from_pair {f} : Arr (pair x y) f z ↔
    Arr x (bip.inl ≫ₐ f) z ∧ Arr y (bip.inr ≫ₐ f) z := by
  constructor
  · exact fun h => ⟨(pair_inl ..).seq h, (pair_inr ..).seq h⟩
  · rintro ⟨h, k⟩
    rw [← Mor.aid_seq f, ← bip.total, Mor.add_seq, Mor.seq_assoc, Mor.seq_assoc]
    exact ((pair_fst ..).seq h).add ((pair_snd ..).seq k)

theorem arr_to_pair {f} : Arr z f (pair x y) ↔
    Arr z (f ≫ₐ bip.fst) x ∧ Arr z (f ≫ₐ bip.snd) y := by
  constructor
  · exact fun h => ⟨h.seq (pair_fst ..), h.seq (pair_snd ..)⟩
  · rintro ⟨h, k⟩
    rw [← Mor.seq_aid f, ← bip.total, Mor.seq_add, ← Mor.seq_assoc, ← Mor.seq_assoc f bip.snd]
    exact (h.seq (pair_inl ..)).add (k.seq (pair_inr ..))

theorem eq_pair {w : Space S (bip X Y)} (hf : Arr w bip.fst x) (hs : Arr w bip.snd y)
    (hl : Arr x bip.inl w) (hr : Arr y bip.inr w) : w = pair x y := by
  apply le_antisymm
  · rw [← arr_id, arr_to_pair, Mor.aid_seq, Mor.aid_seq]
    exact ⟨hf, hs⟩
  · rw [← arr_id, arr_from_pair, Mor.seq_aid, Mor.seq_aid]
    exact ⟨hl, hr⟩

@[simp] theorem pair_zero : pair (0 : Space S X) (0 : Space S Y) = 0 :=
  (eq_pair (arr_orig _) (arr_orig _) (arr_orig _) (arr_orig _)).symm

variable (x y z)

theorem pair_shift (t) : pair (shift x t) (shift y t) = shift (pair x y) t :=
  (eq_pair ((pair_fst ..).shift _) ((pair_snd ..).shift _) ((pair_inl ..).shift _)
    ((pair_inr ..).shift _)).symm

theorem pair_sup (x' y') : pair (x ⊔ x') (y ⊔ y') = pair x y ⊔ pair x' y' :=
  (eq_pair ((pair_fst ..).sup (pair_fst ..)) ((pair_snd ..).sup (pair_snd ..))
    ((pair_inl ..).sup (pair_inl ..)) ((pair_inr ..).sup (pair_inr ..))).symm

theorem tr_pair {T : C} (e : IsoA X Z) (i : IsoA Y T) :
    tr (bip.iso e i) (pair x y) = pair (tr e x) (tr i y) := by
  apply tr_eq
  · simp [arr_to_pair, arr_to_tr, bip.iso, pair_fst, pair_snd]
  · simp [arr_from_pair, arr_from_tr, bip.iso, pair_inl, pair_inr]

theorem tr_swap : tr (bip.swap X Y) (pair x y) = pair y x := by
  apply tr_eq <;> simp [bip.swap, arr_to_pair, pair_fst, pair_snd]

theorem tr_assoc :
    tr (bip.assoc X Y Z) (pair (pair x y) z) = pair x (pair y z) := by
  apply tr_eq <;> simp [arr_from_pair, arr_to_pair, bip.assoc, arr_zero]

end Space
end OAI.NumberTheory.Langlands.LMS.Mix
