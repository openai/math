module

public import OAI.NumberTheory.Langlands.PPTerm.Term
public import OAI.Combinatorics.Langlands.LatExpr
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.AcBasic

/-!
# PP terms reduce to lattice expressions using split injections

Any result predicate, mapped along some split injection, is given by
a lattice expression in images along split injections of the variables,
zero, and images along split injections of top.

This formulation (as opposed to lattice expressions with embedded
endomorphisms) is useful when comparing predicate lengths, e.g. for
windows where an input is transported by an observation.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u v

variable {C : Ac.{u}} {X Y Z : C}

/-- Split injection, with retraction. -/
structure PPSplit (X Y : C) where
  f : Mor X Y
  r : Mor Y X
  eq : f ≫ₐ r = aid X

namespace PPSplit

def refl (X : C) : PPSplit X X := ⟨aid X, aid X, by simp⟩

def trans (i : PPSplit X Y) (j : PPSplit Y Z) : PPSplit X Z :=
  ⟨i.f ≫ₐ j.f, j.r ≫ₐ i.r, by rw [Mor.seq_assoc, ← Mor.seq_assoc j.f, j.eq, Mor.aid_seq, i.eq]⟩

def inl : PPSplit X (bip X Y) := ⟨bip.inl, bip.fst, by simp⟩

def inr : PPSplit Y (bip X Y) := ⟨bip.inr, bip.snd, by simp⟩

def graph (f : Mor X Y) : PPSplit X (bip X Y) :=
  ⟨bip.lift (aid X) f, bip.fst, by simp⟩

variable (i : PPSplit X Y) (S : PP C)

theorem pre_bot : S.pre i.f ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  calc
    _ ≤ S.pre i.f (S.pre i.r ⊥) := S.pre_mono _ bot_le
    _ = ⊥ := by rw [← S.pre_seq, i.eq, S.pre_aid]

theorem pre_map (x) : S.pre i.f (S.map i.f x) = x :=
  (S.pre_map_of_le ((i.pre_bot S).le.trans bot_le))

theorem map_inf (x y) : S.map i.f (x ⊓ y) = S.map i.f x ⊓ S.map i.f y := by
  rw [← S.map_inf_pre, i.pre_map]

theorem exists_extension (j : PPSplit X Z) :
    ∃ (Y' : C) (k : PPSplit Y Y') (k' : PPSplit Z Y'), i.f ≫ₐ k.f = j.f ≫ₐ k'.f := by
  refine ⟨bip Y Z, graph (i.r ≫ₐ j.f),
    ⟨bip.lift (j.r ≫ₐ i.f) (aid _), bip.snd, by simp⟩, ?_⟩
  change i.f ≫ₐ bip.lift _ _ = j.f ≫ₐ bip.lift _ _
  rw [bip.seq_lift, bip.seq_lift, ← Mor.seq_assoc i.f, ← Mor.seq_assoc j.f, i.eq, j.eq]
  simp

end PPSplit

private theorem PP.kernel_snd_eq (S : PP C) :
    S.pre (bip.snd : Mor (bip X Y) Y) ⊥ = S.map bip.inl ⊤ := by
  apply le_antisymm
  · set k := S.pre (bip.snd : Mor (bip X Y) Y) ⊥
    have hz : S.map bip.snd k = ⊥ := le_bot_iff.mp (S.map_pre_le ..)
    have h := S.map_add_le (bip.fst ≫ₐ bip.inl) (bip.snd ≫ₐ bip.inr) k
    rw [bip.total, S.map_aid, S.map_seq, S.map_seq, hz, S.map_bot, sup_bot_eq] at h
    exact h.trans (S.map_mono _ le_top)
  · rw [← S.map_le_iff, ← S.map_seq, bip.inl_snd, S.map_zero]

private theorem PP.fill_left (S : PP C) (i : PPSplit Z (bip X Y)) (x) :
    S.pre bip.snd (S.map (i.f ≫ₐ bip.snd) x) =
    S.map bip.inl ⊤ ⊔ S.map i.f x := by
  rw [S.map_seq, S.pre_map, S.kernel_snd_eq]

private theorem PP.extract (S : PP C) (j : PPSplit Z (bip X Y)) (y) :
    S.map j.f ⊤ ⊓ S.pre bip.snd y =
    S.map j.f (S.pre (j.f ≫ₐ bip.snd) y) := by
  rw [S.pre_seq, S.map_pre]

namespace PPTerm

open Combinatorics.Langlands

inductive Tile (V : C → Type v) (X : C) : Type (max u v)
  | bot
  | top {Y : C} (i : PPSplit Y X)
  | var {Y : C} (i : PPSplit Y X) (x : V Y)

variable {V : C → Type v}

def Tile.atVar {S : RawPP C} (v : ∀ {W}, V W → S.pred W) : Tile V X → S.pred X
  | .bot => ⊥
  | .top i => S.map i.f ⊤
  | .var i x => S.map i.f (v x)

def Tile.up (j : PPSplit X Y) : Tile V X → Tile V Y
  | .bot => .bot
  | .top i => .top (i.trans j)
  | .var i x => .var (i.trans j) x

private theorem Tile.map_up (j : PPSplit X Y) (S : PP C) (v : ∀ {W}, V W → S.pred W)
    (e : LatExpr (Tile V X)) :
    (e.map (Tile.up j)).eval (Tile.atVar v) = S.map j.f (e.eval (Tile.atVar v)) := by
  induction e with
  | leaf a =>
    cases a with
    | bot => exact (S.map_bot _).symm
    | top i => exact S.map_seq i.f j.f _
    | var i x => exact S.map_seq i.f j.f _
  | sup a b ha hb => exact (congrArg₂ (· ⊔ ·) ha hb).trans (S.map_sup ..).symm
  | inf a b ha hb => exact (congrArg₂ (· ⊓ ·) ha hb).trans (j.map_inf ..).symm

private def TileReads (t : PPTerm V X) (f : Mor X Y) (e : LatExpr (Tile V Y)) : Prop :=
  ∀ (S : PP C) (v : ∀ {W}, V W → S.pred W),
    e.eval (Tile.atVar v) = S.map f (t.eval v)

private theorem TileReads.trans {t : PPTerm V X} {f : Mor X Y} {e : LatExpr (Tile V Y)}
    (h : TileReads t f e) (j : PPSplit Y Z) :
    TileReads t (f ≫ₐ j.f) (e.map (Tile.up j)) := by
  intro S v
  rw [Tile.map_up, h S v, ← S.map_seq]

private def Tiled (t : PPTerm V X) : Prop :=
  ∃ (Y : C) (i : PPSplit X Y), ∃ e, TileReads t i.f e

private theorem common {t u : PPTerm V X} (ht : Tiled t) (hu : Tiled u) :
    ∃ (Y : C) (i : PPSplit X Y), ∃ e f, TileReads t i.f e ∧ TileReads u i.f f := by
  obtain ⟨_,i,e,h⟩ := ht
  obtain ⟨_,j,f,h'⟩ := hu
  obtain ⟨_,k,k',eq⟩ := i.exists_extension j
  exact ⟨_, i.trans k, _, _, h.trans k, eq.symm ▸ h'.trans k'⟩

private theorem tiled_map {t : PPTerm V X} (ht : Tiled t) (f : Mor X Y) : Tiled (.map f t) := by
  obtain ⟨Z,i,e,h⟩ := ht
  let j : PPSplit Y (bip Z Y) := .inr
  let k := PPSplit.graph (i.r ≫ₐ f)
  refine ⟨_, j, .inf (.leaf (.top j)) (.sup (.leaf (.top .inl)) (e.map (Tile.up k))), ?_⟩
  intro S v
  change S.map j.f ⊤ ⊓ (S.map bip.inl ⊤ ⊔ (e.map _).eval _) = S.map j.f (S.map f _)
  rw [Tile.map_up, h S v, ← S.fill_left k, S.extract]
  have hj : j.f ≫ₐ bip.snd = aid Y := bip.inr_snd ..
  have hk : k.f ≫ₐ bip.snd = i.r ≫ₐ f := bip.lift_snd ..
  rw [hj, S.pre_aid, hk, ← S.map_seq i.f, ← Mor.seq_assoc i.f i.r f, i.eq, Mor.aid_seq]

private theorem tiled_pre {t : PPTerm V X} (ht : Tiled t) (f : Mor Y X) : Tiled (.pre f t) := by
  obtain ⟨Z,i,e,h⟩ := ht
  let j := PPSplit.graph (f ≫ₐ i.f)
  let k : PPSplit Z (bip Y Z) := .inr
  refine ⟨_, j, .inf (.leaf (.top j)) (.sup (.leaf (.top .inl)) (e.map (Tile.up k))), ?_⟩
  intro S v
  change S.map j.f ⊤ ⊓ (S.map bip.inl ⊤ ⊔ (e.map _).eval _) = S.map j.f (S.pre f _)
  rw [Tile.map_up, h S v, ← S.fill_left k, S.extract]
  have hk : k.f ≫ₐ bip.snd = aid Z := bip.inr_snd ..
  have hj : j.f ≫ₐ bip.snd = f ≫ₐ i.f := bip.lift_snd ..
  rw [hk, S.map_aid, hj, S.pre_seq, i.pre_map]

/-- Every PP term reduces to a lattice expression using split injections. -/
theorem exists_tiles (t : PPTerm V X) :
    ∃ (Y : C) (i : PPSplit X Y) (e : LatExpr (Tile V Y)),
      ∀ (S : PP C) (v : ∀ {W}, V W → S.pred W),
        e.eval (Tile.atVar v) = S.map i.f (t.eval v) := by
  change Tiled t
  induction t with
  | bot => exact ⟨_, .refl _, .leaf .bot, fun S _ => (S.map_bot _).symm⟩
  | top => exact ⟨_, .refl _, .leaf (.top (.refl _)), fun _ _ => rfl⟩
  | var x => exact ⟨_, .refl _, .leaf (.var (.refl _) x), fun _ _ => rfl⟩
  | sup _ _ h k =>
    obtain ⟨_,i,e,f,h,k⟩ := common h k
    exact ⟨_,i,e.sup f, fun S v => (congrArg₂ (· ⊔ ·) (h S v) (k S v)).trans
      (S.map_sup ..).symm⟩
  | inf _ _ h k =>
    obtain ⟨_,i,e,f,h,k⟩ := common h k
    exact ⟨_,i,e.inf f, fun S v => (congrArg₂ (· ⊓ ·) (h S v) (k S v)).trans
      (i.map_inf ..).symm⟩
  | map _ _ h => exact tiled_map h _
  | pre _ _ h => exact tiled_pre h _

end PPTerm
end OAI.NumberTheory.Langlands
