module

public import OAI.NumberTheory.Langlands.WinDefs

/-!
# Windows, basic equations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D : Ac} {X Y Z : Win C}

namespace Mor

@[simp] theorem seg_zero (a b) : (0 : Mor X Y).seg a b = 0 := rfl
@[simp] theorem seg_add (f g : Mor X Y) (a b) : (f + g).seg a b = f.seg a b + g.seg a b := rfl
@[simp] theorem seg_neg (f : Mor X Y) (a b) : (-f).seg a b = -f.seg a b := rfl
@[simp] theorem seg_sub (f g : Mor X Y) (a b) : (f - g).seg a b = f.seg a b - g.seg a b :=
  (Win.eval C a b).map_sub f g

@[simp] theorem seg_aid (X : Win C) (a b) : (aid X).seg a b = aid _ := rfl

@[simp] theorem seg_seq (f : Mor X Y) (g : Mor Y Z) (a b) :
    (f ≫ₐ g).seg a b = f.seg a b ≫ₐ g.seg a b := rfl

end Mor

namespace Win

variable (X Y) (a b c d : ℝ)

@[simp] theorem seg_zero : (0 : Win C) a b = 0 := rfl
@[simp] theorem seg_bip : bip X Y a b = bip (X a b) (Y a b) := rfl

@[simp] theorem ch_bip : (bip X Y).ch a b c d = bip.map (X.ch a b c d) (Y.ch a b c d) := rfl

@[simp] theorem seg_fst : (bip.fst : Mor (bip X Y) X).seg a b = bip.fst := rfl
@[simp] theorem seg_snd : (bip.snd : Mor (bip X Y) Y).seg a b = bip.snd := rfl
@[simp] theorem seg_inl : (bip.inl : Mor X (bip X Y)).seg a b = bip.inl := rfl
@[simp] theorem seg_inr : (bip.inr : Mor Y (bip X Y)).seg a b = bip.inr := rfl

@[simp] theorem eval_obj : eval C a b X = X a b := rfl
@[simp] theorem eval_map (f : Mor X Y) : (eval C a b).map f = f.seg a b := rfl

variable (F : AF C D)

@[simp] theorem seg_map : map F X a b = F (X a b) := rfl
@[simp] theorem ch_map : (map F X).ch a b c d = F.map (X.ch a b c d) := rfl
@[simp] theorem seg_map_map (f : Mor X Y) :
    ((map F).map f).seg a b = F.map (f.seg a b) := rfl

variable (s : ℝ)

@[simp] theorem seg_shift : shift C s X a b = X (a+s) (b+s) := rfl
@[simp] theorem ch_shift : (shift C s X).ch a b c d = X.ch (a+s) (b+s) (c+s) (d+s) := rfl
@[simp] theorem seg_shift_map (f : Mor X Y) :
    ((shift C s).map f).seg a b = f.seg (a+s) (b+s) := rfl

end Win

namespace IsoA

@[instance_reducible]
def seg (e : IsoA X Y) (a b : ℝ) : IsoA (X a b) (Y a b) :=
  (Win.eval C a b).iso e

@[simp] theorem seg_hom (e : IsoA X Y) (a b) : (e.seg a b).hom = e.hom.seg a b := rfl
@[simp] theorem seg_inv (e : IsoA X Y) (a b) : (e.seg a b).inv = e.inv.seg a b := rfl

end IsoA

namespace Win

@[instance_reducible]
def mkIso (e : ∀ a b, IsoA (X a b) (Y a b))
    (nat : ∀ {a b c d}, a ≤ c → b ≤ d →
      X.ch a b c d ≫ₐ (e c d).hom = (e a b).hom ≫ₐ Y.ch a b c d) : IsoA X Y where
  hom := mkMor (fun a b => (e a b).hom) nat
  inv := mkMor (fun a b => (e a b).inv) fun {a b c d} h k => by
    simpa only [Mor.seq_assoc, IsoA.hom_inv, IsoA.inv_hom_seq, Mor.seq_aid]
      using congrArg (fun f => (e a b).inv ≫ₐ f ≫ₐ (e c d).inv) (nat h k).symm
  hom_inv := Mor.seg_ext fun a b => (e a b).hom_inv
  inv_hom := Mor.seg_ext fun a b => (e a b).inv_hom

/-- Assemble a window with partial change maps. -/
@[instance_reducible]
def mkLE (obj : ℝ → ℝ → C)
    (ch : ∀ {a b c d}, a ≤ c → b ≤ d → Mor (obj a b) (obj c d))
    (refl : ∀ a b, ch (le_refl a) (le_refl b) = aid _)
    (trans : ∀ {a b c d e f} (h : a ≤ c) (k : b ≤ d) (l : c ≤ e) (m : d ≤ f),
      ch h k ≫ₐ ch l m = ch (h.trans l) (k.trans m)) : Win C :=
  mk obj (fun a b c d => if h : a ≤ c ∧ b ≤ d then ch h.1 h.2 else 0)
    (fun _ _ => by simp [refl]) fun h k l m => by simp [h, k, l, m, h.trans l, k.trans m, trans]

theorem mkLE_ch (obj : ℝ → ℝ → C) ch refl trans {a b c d} (h : a ≤ c) (k : b ≤ d) :
    (mkLE obj ch refl trans).ch a b c d = ch h k :=
  dite_eq_left (And.intro h k)

/-- Natural transformation between evaluation functors. -/
@[instance_reducible]
def change (C : Ac) {a b c d} (h : a ≤ c) (k : b ≤ d) : AT (eval C a b) (eval C c d) where
  app X := X.ch a b c d
  natural f := (f.seg_nat h k).symm

@[instance_reducible]
def mapAT {F G : AF C D} (η : AT F G) : AT (map F) (map G) where
  app X := mkMor (fun a b => η.app (X a b)) fun _ _ => η.natural _
  natural f := Mor.seg_ext fun a b => η.natural (f.seg a b)

@[instance_reducible]
def mapAI {F G : AF C D} (η : AI F G) : AI (map F) (map G) where
  app X := mkIso (fun a b => η.app (X a b)) fun _ _ => η.natural _
  natural f := Mor.seg_ext fun a b => η.natural (f.seg a b)

end Win

end OAI.NumberTheory.Langlands
