module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Turn
public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import OAI.NumberTheory.Langlands.RankEmb
import OAI.NumberTheory.Langlands.CutsModel
import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import Mathlib.Tactic.Linarith

/-!
# Functional PP graphs on cuts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Link
open scoped Ac
variable {C : Ac.{0}} {S T : RankPP C} {X Y : C}

lemma map_pre (f : Mor X Y) (p : S.pred X) (q : S.pred Y) :
    S.map f (p ⊓ S.pre f q) = S.map f p ⊓ q := by
  simp [pp_chase]
  intro x
  constructor
  · rintro ⟨y,⟨a,b⟩,rfl⟩
    exact ⟨⟨y,a,rfl⟩,b⟩
  · rintro ⟨⟨y,a,rfl⟩,b⟩
    exact ⟨y,⟨a,b⟩,rfl⟩

lemma mono_map (f : Mor X Y) : Monotone (S.map f) := by
  intro a b h
  refine (S.le_iff ..).mpr ?_
  simp only [RawPP.Model.mem_map]
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,S.model.mono h hx,rfl⟩

lemma mono_pre (f : Mor X Y) : Monotone (S.pre f) := by
  intro a b h
  refine (S.le_iff ..).mpr ?_
  simp only [RawPP.Model.mem_pre]
  exact fun _ => S.model.mono h

lemma unit_le (f : Mor X Y) (p : S.pred X) : p ≤ S.pre f (S.map f p) :=
  (S.le_iff ..).mpr fun _ h => (S.model.mem_pre ..).mpr (S.model.map_mem f h)

/-- A coordinate projection that embeds a cut. -/
def Solid (f : Mor X Y) (p : S.pred X) : Prop :=
  rk p ≤ rk (S.map f p)

variable {f : Mor X Y} {p : S.pred X}

lemma Solid.rank (h : Solid f p) {a} (ha : a ≤ p) : rk (S.map f a) = rk a := by
  have hp : rk p = rk (p ⊓ S.pre f ⊥) + rk (S.map f p) := S.len.add ..
  have hn := rk_mono (inf_le_inf ha (le_refl (S.pre f ⊥)))
  have : rk a = rk (a ⊓ S.pre f ⊥) + rk (S.map f a) := S.len.add ..
  unfold Solid at h
  linarith [S.rk_nonneg (a ⊓ S.pre f ⊥)]

lemma Solid.back (h : Solid f p) {a} (ha : a ≤ p) :
    p ⊓ S.pre f (S.map f a) = a := by
  refine (eq_of_le_of_rk_ge (le_inf ha (unit_le ..)) ?_).symm
  rw [← h.rank inf_le_left, map_pre, ← h.rank ha]
  exact rk_mono inf_le_right

abbrev Double (S : RankPP C) (X : C) := S.pred (bip X X)

structure Cable (g : Double S X) : Prop where
  fst : S.map bip.fst g = ⊤
  snd : S.map bip.snd g = ⊤
  rank : rk g ≤ rk (⊤ : S.pred X)

variable {g : Double S X}

lemma Cable.solid1 (c : Cable g) : Solid bip.fst g := by rw [Solid,c.fst]; exact c.rank
lemma Cable.solid2 (c : Cable g) : Solid bip.snd g := by rw [Solid,c.snd]; exact c.rank

def cast (g : Double S X) (x : S.pred X) :=
  S.map bip.snd (g ⊓ S.pre bip.fst x)
def uncast (g : Double S X) (x : S.pred X) :=
  S.map bip.fst (g ⊓ S.pre bip.snd x)

namespace Cable
variable (c : Cable g)
include c

lemma left (x) : uncast g (cast g x) = x := by
  rw [uncast,cast,c.solid2.back inf_le_left,map_pre,c.fst,top_inf_eq]

lemma right (x) : cast g (uncast g x) = x := by
  rw [cast,uncast,c.solid1.back inf_le_left,map_pre,c.snd,top_inf_eq]

def turn : Turn (S.pred X) where
  toFun := cast g
  invFun := uncast g
  left_inv := c.left
  right_inv := c.right
  map_rel_iff' {x y} := by
    change cast g x ≤ cast g y ↔ x ≤ y
    refine ⟨fun h => ?_,fun h => mono_map _ (inf_le_inf le_rfl (mono_pre _ h))⟩
    rw [← c.left x,← c.left y]
    exact mono_map _ (inf_le_inf le_rfl (mono_pre _ h))
  rank' x := by
    rw [cast,c.solid2.rank inf_le_left, ← c.solid1.rank inf_le_left,map_pre,c.fst,top_inf_eq]

lemma turn_apply (x) : c.turn x = cast g x := rfl

lemma turn_graph {a} (ha : a ≤ g) : c.turn (S.map bip.fst a) = S.map bip.snd a := by
  rw [turn_apply,cast,c.solid1.back ha]

lemma turn_map (f : S.Emb T) {g'} (e : f g = g') (d : Cable g') (x) :
    d.turn (f x) = f (c.turn x) := by
  rw [turn_apply,turn_apply,cast,cast,f.app_map,f.app_inf,f.app_pre,e]

end Cable
end Link

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
