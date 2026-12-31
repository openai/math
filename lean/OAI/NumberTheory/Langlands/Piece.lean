module

public import OAI.NumberTheory.Langlands.Pole

/-!
# Pieces

A piece is a condition on `Pole B` represented by a subobject in one finite-width
window. Equivalently, it is a range of a plot: a family of pole parts, indexed by the
elements of some object and induced by an arrow into a window.

This file develops the lattice and its operations, in one abelian category.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] [Tau C] {X Y : C} {B D : FB C}

namespace Pole

def Plot (p : El X → Pole B) : Prop :=
  ∃ (a : ℝ) (f : Mor X (win a B)), ∀ x, p x = incl B a (f x)

variable {p : El X → Pole B}

theorem plot_incl (B : FB C) (a : ℝ) : Plot (incl B a) :=
  ⟨a, aid _, by simp⟩

theorem Plot.comp (hp : Plot p) (g : Mor Y X) : Plot (fun x => p (g x)) := by
  obtain ⟨a, f, h⟩ := hp
  exact ⟨a, g ≫ₐ f, fun x => by rw [Mor.seq_apply]; exact h _⟩

theorem Plot.zero (hp : Plot p) : p 0 = 0 := by
  obtain ⟨_, _, h⟩ := hp
  simp [h]

theorem Plot.add (hp : Plot p) (x y : El X) : p (x + y) = p x + p y := by
  obtain ⟨_, _, h⟩ := hp
  simp [h]

theorem Plot.neg (hp : Plot p) (x : El X) : p (-x) = -p x :=
  eq_neg_of_add_eq_zero_left (by rw [← hp.add, neg_add_cancel, hp.zero])

theorem Plot.map (hp : Plot p) (f : Mor B D) : Plot (fun x => Pole.map f (p x)) := by
  obtain ⟨a, g, h⟩ := hp
  exact ⟨a, g ≫ₐ (win a).map f, fun x => by dsimp only; rw [h, map_incl, Mor.seq_apply]⟩

theorem Plot.lower (hp : Plot p) (t : ℝ) : Plot (fun x => Pole.lower t (p x)) :=
  hp.map (tau t _)

theorem Plot.tau (hp : Plot p) (t : ℝ) (x : El X) :
    p (tau t X x) = Pole.lower t (p x) := by
  obtain ⟨a, g, h⟩ := hp
  rw [h, h, lower_incl, ← Mor.seq_apply, tau_nat, Mor.seq_apply]

theorem Plot.exists_pair {q : El Y → Pole B} (hp : Plot p) (hq : Plot q) :
    ∃ (a : ℝ) (f : Mor X (win a B)) (g : Mor Y (win a B)),
      (∀ x, p x = incl B a (f x)) ∧ (∀ y, q y = incl B a (g y)) := by
  obtain ⟨a, f, h⟩ := hp
  obtain ⟨b, g, k⟩ := hq
  exact ⟨max a b, f ≫ₐ up _ (le_max_left a b), g ≫ₐ up _ (le_max_right a b),
    fun x => by rw [h, Mor.seq_apply, incl_up], fun y => by rw [k, Mor.seq_apply, incl_up]⟩

end Pole

def IsPiece (s : Pole B → Prop) : Prop :=
  ∃ (X : C) (p : El X → Pole B), Pole.Plot p ∧ ∀ x, s x ↔ ∃ y, p y = x

structure Piece (B : FB C) where
  has : Pole B → Prop
  isPiece : IsPiece has

namespace Piece

instance : Membership (Pole B) (Piece B) := ⟨has⟩

variable {a b : ℝ}

@[ext]
theorem ext {S T : Piece B} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := by
  cases S; cases T
  congr
  exact funext fun x => propext (h x)

instance : PartialOrder (Piece B) where
  le S T := ∀ ⦃x⦄, x ∈ S → x ∈ T
  le_refl _ := fun _ h => h
  le_trans _ _ _ f g := fun _ h => g (f h)
  le_antisymm _ _ f g := ext fun _ => ⟨fun h => f h, fun h => g h⟩

theorem exists_plot (S : Piece B) :
    ∃ (X : C) (p : El X → Pole B), Pole.Plot p ∧ ∀ x, x ∈ S ↔ ∃ y, p y = x :=
  S.isPiece

section
variable (S : Piece B)

@[simp] theorem zero_mem : 0 ∈ S := by
  obtain ⟨_, _, hp, h⟩ := S.exists_plot
  exact (h 0).mpr ⟨_, hp.zero⟩

theorem add_mem {x y : Pole B} (hx : x ∈ S) (hy : y ∈ S) : x + y ∈ S := by
  obtain ⟨_, _, hp, h⟩ := S.exists_plot
  obtain ⟨a, rfl⟩ := (h _).mp hx
  obtain ⟨b, rfl⟩ := (h _).mp hy
  exact (h _).mpr ⟨_, hp.add a b⟩

theorem neg_mem {x : Pole B} (hx : x ∈ S) : -x ∈ S := by
  obtain ⟨_, _, hp, h⟩ := S.exists_plot
  obtain ⟨a, rfl⟩ := (h _).mp hx
  exact (h _).mpr ⟨_, hp.neg a⟩

theorem sub_mem {x y : Pole B} (hx : x ∈ S) (hy : y ∈ S) : x - y ∈ S := by
  rw [sub_eq_add_neg]
  exact S.add_mem hx (S.neg_mem hy)

theorem lower_mem (t : ℝ) {x : Pole B} (hx : x ∈ S) : Pole.lower t x ∈ S := by
  obtain ⟨_, _, hp, h⟩ := S.exists_plot
  obtain ⟨a, rfl⟩ := (h _).mp hx
  exact (h _).mpr ⟨_, hp.tau t a⟩

theorem isSb_pull {p : El X → Pole B} (hp : Pole.Plot p) :
    IsSb (fun x => p x ∈ S) := by
  obtain ⟨Y, q, hq, e⟩ := S.exists_plot
  obtain ⟨a, f, g, h, k⟩ := hp.exists_pair hq
  refine (f.isSb_pull g.range).congr fun x => ?_
  rw [Mor.mem_range, e]
  refine exists_congr fun y => ?_
  rw [k, h, (Pole.incl_injective ..).eq_iff]

def atWin (a : ℝ) : Sb (win a B) :=
  ⟨_, S.isSb_pull (Pole.plot_incl B a)⟩

@[simp] theorem mem_atWin (x : El (win a B)) :
    x ∈ S.atWin a ↔ Pole.incl B a x ∈ S := Iff.rfl

end

theorem _root_.OAI.NumberTheory.Langlands.IsPiece.congr {s t : Pole B → Prop} (h : IsPiece s)
    (he : ∀ x, s x ↔ t x) : IsPiece t :=
  (funext fun x => propext (he x)) ▸ h

theorem isPiece_image {p : El X → Pole B} (hp : Pole.Plot p) (S : Sb X) :
    IsPiece (fun x => ∃ y ∈ S, p y = x) := by
  refine ⟨S.obj, _, hp.comp S.incl, fun _ => ?_⟩
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨z, rfl⟩ := Sb.mem_iff.mp hy
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨_, Sb.mem_iff.mpr ⟨z, rfl⟩, rfl⟩

def ofSb {a : ℝ} (S : Sb (win a B)) : Piece B :=
  ⟨_, isPiece_image (Pole.plot_incl ..) S⟩

theorem mem_ofSb {S : Sb (win a B)} {x : Pole B} :
    x ∈ ofSb S ↔ ∃ y ∈ S, Pole.incl B a y = x := Iff.rfl

@[simp] theorem atWin_ofSb (S : Sb (win a B)) : (ofSb S).atWin a = S := by
  ext
  simp [mem_ofSb, (Pole.incl_injective ..).eq_iff]

def cap (B : FB C) (a : ℝ) : Piece B :=
  ⟨fun x => Pole.lower a x = 0, _, _, Pole.plot_incl B a, Pole.lower_eq_zero a⟩

theorem mem_cap {x : Pole B} : x ∈ cap B a ↔ Pole.lower a x = 0 := Iff.rfl

theorem cap_mono (h : a ≤ b) : cap B a ≤ cap B b :=
  fun _ => Pole.lower_killed_mono h

theorem exists_le_cap (S : Piece B) : ∃ a, S ≤ cap B a := by
  obtain ⟨X, q, ⟨a, f, h⟩, e⟩ := S.exists_plot
  refine ⟨a, fun x hx => ?_⟩
  obtain ⟨y, rfl⟩ := (e _).mp hx
  rw [h]
  exact Pole.lower_same _

theorem exists_le_cap_pair (S T : Piece B) :
    ∃ a, S ≤ cap B a ∧ T ≤ cap B a := by
  obtain ⟨a, h⟩ := S.exists_le_cap
  obtain ⟨b, k⟩ := T.exists_le_cap
  exact ⟨_, h.trans (cap_mono (le_max_left a b)), k.trans (cap_mono (le_max_right ..))⟩

theorem mem_ofSb_atWin {S : Piece B} {x : Pole B} :
    x ∈ ofSb (S.atWin a) ↔ x ∈ S ∧ x ∈ cap B a := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, Pole.lower_same _⟩
  · rintro ⟨hx, ha⟩
    obtain ⟨y, rfl⟩ := (Pole.lower_eq_zero ..).mp ha
    exact ⟨y, hx, rfl⟩

theorem ofSb_atWin {S : Piece B} (h : S ≤ cap B a) :
    ofSb (S.atWin a) = S :=
  ext fun _ => mem_ofSb_atWin.trans (and_iff_left_of_imp fun hx => h hx)

theorem ofSb_le_cap (S : Sb (win a B)) : ofSb S ≤ cap B a := by
  rintro _ ⟨_, _, rfl⟩
  exact Pole.lower_same _

theorem isPiece_sup (S T : Piece B) :
    IsPiece (fun x => ∃ y ∈ S, ∃ z ∈ T, y + z = x) := by
  obtain ⟨a, h, k⟩ := S.exists_le_cap_pair T
  refine (ofSb (S.atWin a ⊔ T.atWin a)).isPiece.congr fun _ => ?_
  constructor
  · rintro ⟨_, ⟨y, hy, z, hz, rfl⟩, rfl⟩
    exact ⟨_, hy, _, hz, (map_add _ y z).symm⟩
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨u, rfl⟩ := (Pole.lower_eq_zero ..).mp (h hy)
    obtain ⟨v, rfl⟩ := (Pole.lower_eq_zero ..).mp (k hz)
    exact ⟨_, ⟨u, hy, v, hz, rfl⟩, map_add _ u v⟩

theorem isPiece_inf (S T : Piece B) : IsPiece (fun x => x ∈ S ∧ x ∈ T) := by
  obtain ⟨a, h⟩ := S.exists_le_cap
  refine (ofSb (S.atWin a ⊓ T.atWin a)).isPiece.congr fun _ => ?_
  constructor
  · rintro ⟨_, hu, rfl⟩
    exact hu
  · rintro ⟨hx, hy⟩
    obtain ⟨u, rfl⟩ := (Pole.lower_eq_zero ..).mp (h hx)
    exact ⟨u, ⟨hx, hy⟩, rfl⟩

instance : Lattice (Piece B) where
  sup S T := ⟨_, S.isPiece_sup T⟩
  inf S T := ⟨_, S.isPiece_inf T⟩
  le_sup_left _ T := fun x h => ⟨x, h, _, T.zero_mem, add_zero x⟩
  le_sup_right S _ := fun x h => ⟨_, S.zero_mem, x, h, zero_add x⟩
  inf_le_left _ _ := fun _ h => h.1
  inf_le_right _ _ := fun _ h => h.2
  le_inf _ _ _ f g := fun _ h => ⟨f h, g h⟩
  sup_le _ _ U f g := by
    rintro _ ⟨_, hx, _, hy, rfl⟩
    exact U.add_mem (f hx) (g hy)

instance : OrderBot (Piece B) where
  bot := cap B 0
  bot_le := by
    intro S x hx
    rw [mem_cap, Pole.lower_zero] at hx
    simp [hx]

variable {S T : Piece B}

theorem mem_sup {x : Pole B} :
    x ∈ S ⊔ T ↔ ∃ y ∈ S, ∃ z ∈ T, y + z = x := Iff.rfl

@[simp] theorem mem_inf {x : Pole B} : x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl
@[simp] theorem mem_bot {x : Pole B} : x ∈ (⊥ : Piece B) ↔ x = 0 := by
  change Pole.lower 0 x = 0 ↔ _
  rw [Pole.lower_zero]

theorem ofSb_le {U : Sb (win a B)} :
    ofSb U ≤ S ↔ U ≤ S.atWin a := by
  constructor
  · exact fun h x hx => h ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h hx

theorem ofSb_le_ofSb {U V : Sb (win a B)} : ofSb U ≤ ofSb V ↔ U ≤ V := by
  rw [ofSb_le, atWin_ofSb]

def winIso (B : FB C) (a : ℝ) : Sb (win a B) ≃o Set.Iic (cap B a) where
  toFun S := ⟨ofSb S, ofSb_le_cap S⟩
  invFun S := S.val.atWin a
  left_inv := atWin_ofSb
  right_inv S := Subtype.ext (ofSb_atWin S.property)
  map_rel_iff' := ofSb_le_ofSb

/-- Pushforward under an integral map. -/
def push (f : Mor B D) (S : Piece B) : Piece D where
  has y := ∃ x ∈ S, Pole.map f x = y
  isPiece := by
    obtain ⟨X, p, hp, e⟩ := S.exists_plot
    refine ⟨X, _, hp.map f, fun _ => ?_⟩
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := (e _).mp hx
      exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, (e _).mpr ⟨y, rfl⟩, rfl⟩

theorem mem_push {f : Mor B D} {y : Pole D} :
    y ∈ S.push f ↔ ∃ x ∈ S, Pole.map f x = y := Iff.rfl

def lower (t : ℝ) (S : Piece B) : Piece B := S.push (tau t B)

theorem mem_lower {t : ℝ} {x : Pole B} :
    x ∈ lower t S ↔ ∃ y ∈ S, Pole.lower t y = x := Iff.rfl

/-- Full preimage under lowering. -/
def raise (t : ℝ) (S : Piece B) : Piece B where
  has x := Pole.lower t x ∈ S
  isPiece := by
    rcases le_total t 0 with h|h
    · exact S.isPiece.congr fun x => by rw [Pole.lower_nonpos h]; rfl
    obtain ⟨a, ha⟩ := S.exists_le_cap
    let b := max a 0
    have hb : S ≤ cap B b := ha.trans (cap_mono (le_max_left ..))
    let w : Sb (win (b + t) B) := ⟨_, S.isSb_pull ((Pole.plot_incl ..).lower t)⟩
    refine (ofSb w).isPiece.congr fun x => ?_
    constructor
    · rintro ⟨_, hx, rfl⟩
      exact hx
    · intro hx
      have h0 := hb hx
      rw [mem_cap, Pole.lower_lower (le_max_right ..) h, Pole.lower_eq_zero] at h0
      obtain ⟨y, rfl⟩ := h0
      exact ⟨y, hx, rfl⟩

@[simp] theorem mem_raise {t : ℝ} {x : Pole B} :
    x ∈ raise t S ↔ Pole.lower t x ∈ S := Iff.rfl

end Piece

end OAI.NumberTheory.Langlands
