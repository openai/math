module

public import OAI.NumberTheory.Langlands.ULPlan.Bundle
public import OAI.NumberTheory.Langlands.WinDefs

/-!
# Limits of windows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{max u v}]

@[instance_reducible]
def win (X : ∀ i, Win (C i)) (hx : ∀ a b, P.ok (fun i => X i a b)) : Win P.cat :=
  Win.mk (fun a b => P.obj _ (hx a b))
    (fun a b c d => P.map _ _ (fun i => (X i).ch a b c d))
    (fun a b => by rw [← P.map_aid]; exact P.map_congr _ _ fun i => (X i).ch_self a b)
    (fun h j k l => by
      rw [← P.map_seq]
      exact P.map_congr _ _ fun i => (X i).ch_trans h j k l)

@[simp] theorem win_rep (X : ∀ i, Win (C i)) (hx) (a b : ℝ) (i : I) :
    (P.win X hx a b).rep i = X i a b := rfl

theorem win_ch (X : ∀ i, Win (C i)) (hx) (a b c d : ℝ) :
    (P.win X hx).ch a b c d =
      P.map (P.win X hx a b) (P.win X hx c d) (fun i => (X i).ch a b c d) := rfl

variable {X Y : ∀ i, Win (C i)}

def winMap (hx hy) (f : ∀ i, Mor (X i) (Y i)) :
    Mor (P.win X hx) (P.win Y hy) :=
  Win.mkMor (fun a b => P.map _ _ (fun i => (f i).seg a b)) (fun h k => by
    rw [win_ch, win_ch, ← P.map_seq, ← P.map_seq]
    exact P.map_congr _ _ fun i => (f i).seg_nat h k)

theorem winMap_seg (hx hy) (f : ∀ i, Mor (X i) (Y i)) (a b : ℝ) :
    (P.winMap hx hy f).seg a b =
      P.map (P.win X hx a b) (P.win Y hy a b) (fun i => (f i).seg a b) := rfl

variable {D : Ac} (F : ∀ i, AF D (Win (C i)))

@[instance_reducible]
def bundleWin (h : ∀ X a b, P.ok (fun i => F i X a b)) : AF D (Win P.cat) :=
  let s a b := P.bundle (fun i => (F i).seq (Win.eval _ a b)) (fun X => h X a b)
  { obj := fun X => P.win _ (h X)
    map := fun f => P.winMap _ _ (fun i => (F i).map f)
    map_aid := fun X => Mor.seg_ext fun a b => (s a b).map_aid X
    map_seq := fun f g => Mor.seg_ext fun a b => (s a b).map_seq f g
    map_add := fun f g => Mor.seg_ext fun a b => (s a b).map_add f g }

variable (h : ∀ X a b, P.ok (fun i => F i X a b))

@[simp] theorem bundleWin_rep (X : D) (a b : ℝ) (i : I) :
    (P.bundleWin F h X a b).rep i = F i X a b := rfl

theorem bundleWin_ch (X : D) (a b c d : ℝ) :
    (P.bundleWin F h X).ch a b c d =
      P.map _ _ (fun i => (F i X).ch a b c d) := rfl

theorem bundleWin_map_seg {X Y : D} (f : Mor X Y) (a b : ℝ) :
    ((P.bundleWin F h).map f).seg a b =
      P.map _ _ (fun i => ((F i).map f).seg a b) := rfl

end OAI.NumberTheory.Langlands.ULPlan
