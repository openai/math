module

public import OAI.NumberTheory.Langlands.Search.Tile.Kit

/-!
# Routing cells to tubes

In one tuple factor fix kits (marker schedule), rigs (label choices) and
the winning scan bin. A cell plus label tuple specifies a path. We use
forward transitions up to the first non-central square, thereafter backward.
For each factor the resulting active tubes are all mutually apart.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile

abbrev Kits (g n k : ℕ) := ∀ a, Kit g n k a
abbrev Rigs (g n k : ℕ) := ∀ a, Rig g n k a

variable {g n k : ℕ} {L : Type} [CompleteLattice L]

namespace Rigs
variable (r : Rigs g n k)

def win : Labels g n := fun a => (r a).win

def test (a : Ax g) (d : Dock g n k) (θ : Θ n) : Labels g n :=
  Function.update r.win a ((r a).test d θ)

@[simp] lemma test_self (a d θ) : r.test a d θ a = (r a).test d θ :=
  Function.update_self ..

lemma test_ne {a a'} (h : a' ≠ a) (d θ) : r.test a d θ a' = r.win a' :=
  Function.update_of_ne h ..

lemma test_agree (a d θ) : Agree a.val (r.test a d θ) r.win :=
  Agree.update a _

lemma win_congr {r r' : Rigs g n k} {i} (h : Agree i r r') :
    Agree i r.win r'.win :=
  fun a ha => congrArg Rig.win (h a ha)

def Valid : Prop := ∀ a, (r a).OK

end Rigs

namespace Kits

variable (K : Kits g n k)
variable (w : World g n L)
variable (r : Rigs g n k) (b : Bin n) (x : Cell g n) (l : Labels g n)

/-- Tube after i axes. -/
def path : ℕ → Tube g n L
  | 0 => Tube.root
  | i + 1 =>
    if hi : i < g + 1 then
      let a : Ax g := ⟨i,hi⟩
      (K a).child (r a) b x w (path i) (l a)
    else path i

lemma path_zero : K.path w r b x l 0 = Tube.root := rfl

lemma path_succ (a : Ax g) :
    K.path w r b x l (a.val + 1) =
      (K a).child (r a) b x w (K.path w r b x l a) (l a) := by
  rw [path, dite_eq_left a.isLt]

/-- Path within allowed dots. -/
def Has : Prop := ∀ a, (K a).Has (r a) b x (l a)

/-- Cell query tube. -/
def cell : Tube g n L := K.path w r b x l (g+1)

/-- Virtual or actual winner path. -/
def main : ℕ → Tube g n L := K.path w r b x r.win

lemma has_win : K.Has r b x r.win := fun _ => Kit.has_win ..

lemma main_zero : K.main w r b x 0 = Tube.root := rfl

lemma main_succ (a : Ax g) :
    K.main w r b x (a.val + 1) =
      (K a).child (r a) b x w (K.main w r b x a) (r a).win :=
  K.path_succ ..

def unit : ℝ := ∏ a, (K a).zoom.unit

variable {K r b x l} {K' : Kits g n k}
variable {r' : Rigs g n k} {b' : Bin n} {x' : Cell g n} {l' : Labels g n}
variable {a : Ax g} {i j : ℕ}

lemma has_test (hr : r.Valid) {d} (θ) (hm : (K a).Mark d b x) :
    K.Has r b x (r.test a d θ) := by
  intro a'
  by_cases h : a' = a
  · subst a'
    rw [Rigs.test_self]
    exact Kit.has_test (hr a) θ hm
  rw [r.test_ne h]
  exact Kit.has_win ..

lemma path_congr (hi : i ≤ g + 1)
    (hk : Agree i K K') (hr : Agree i r r') (hh : Here i b b' x x') (hl : Agree i l l') :
    K.path w r b x l i = K'.path w r' b' x' l' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have he : i ≤ i + 1 := Nat.le_succ _
    have hg := ih (he.trans hi) (hk.mono he) (hr.mono he) (hh.mono he) (hl.mono he)
    let a : Ax g := ⟨i,hi⟩
    have ha : a.val < i + 1 := Nat.lt_succ_self _
    rw [show i = a.val from rfl, path_succ, path_succ]
    rw [show K.path w r b x l a.val = _ from hg,
      hk a ha, hr a ha, hl a ha, hh.bin (Nat.succ_ne_zero _)]
    exact Kit.child_congr _ _ _ _ hh.agree

lemma main_congr (hi : i ≤ g + 1)
    (hk : Agree i K K') (hr : Agree i r r') (hh : Here i b b' x x') :
    K.main w r b x i = K'.main w r' b' x' i :=
  path_congr w hi hk hr hh (Rigs.win_congr hr)

variable [Ranked L] (K)

structure OK : Prop where
  world : w.OK
  kit (a : Ax g) : (K a).OK w.c

namespace OK

variable {K w} (h : K.OK w)
include h

lemma unit_pos : 0 < K.unit :=
  Finset.prod_pos fun a _ => (h.kit a).zoom.unit_pos

variable [CutOK L] (hr : r.Valid) (hs : K.Has r b x l)
include hr hs

lemma path (hi : i ≤ g + 1) : (K.path w r b x l i).OK w i := by
  induction i with
  | zero => exact Tube.root_ok w h.world
  | succ i ih =>
    let a : Ax g := ⟨i,hi⟩
    rw [show i = a.val from rfl, path_succ]
    exact ((h.kit a).step (ih (Nat.le_of_succ_le hi)) (hr a) (hs a)).ok

lemma step (a : Ax g) :
    (K.path w r b x l a).Step w (K a).zoom (l a, x a)
      (K.path w r b x l (a.val + 1)) := by
  rw [path_succ]
  exact (h.kit a).step (h.path hr hs a.isLt.le) (hr a) (hs a)

lemma inside (hj : j ≤ g + 1) (hi : i ≤ j) :
    (K.path w r b x l j).Inside (K.path w r b x l i) := by
  induction j, hi using Nat.le_induction with
  | base => exact Tube.Inside.refl _
  | succ j _ ih => exact (h.step hr hs ⟨j,hj⟩).inside.trans (ih (Nat.le_of_succ_le hj))

lemma path_width (hi : i ≤ g + 1) :
    (K.path w r b x l i).width =
      den L * ∏ a : Ax g with a.val < i, (K a).zoom.unit := by
  induction i with
  | zero => simp [path_zero, Tube.root_width]
  | succ i ih =>
    let a : Ax g := ⟨i,hi⟩
    have hset :
        ({a' : Ax g | a'.val < i + 1} : Finset _) = insert a ({a' | a'.val < i} : Finset _) := by
      ext d
      simp [a, Fin.ext_iff]
      omega
    refine (h.step hr hs a).size.trans ?_
    change (K.path w r b x l i).width * _ = _
    rw [ih (Nat.le_of_succ_le hi), hset, Finset.prod_insert (by simp [a])]
    ring

lemma cell_width : (K.cell w r b x l).width = den L * K.unit := by
  simp only [cell, h.path_width hr hs le_rfl, unit]
  rw [Finset.filter_true_of_mem (fun a _ => a.isLt)]

lemma apart (hs' : K.Has r b x' l') (hne : (x,l) ≠ (x',l')) :
    (K.cell w r b x l).Apart (K.cell w r b x' l') := by
  let diff : Set (Ax g) := {a | (l a, x a) ≠ (l' a, x' a)}
  have hdiff : diff.Nonempty := by
    by_contra! hn
    have he (a) : (l a, x a) = (l' a, x' a) :=
      of_not_not fun h => (show a ∉ diff by simp [hn]) h
    exact hne (Prod.ext (funext fun a => congrArg Prod.snd (he a))
      (funext fun a => congrArg Prod.fst (he a)))

  obtain ⟨a,ha,hmin⟩ := Set.exists_min_image diff Fin.val diff.toFinite hdiff
  have he (d : Ax g) (hd : d.val < a.val) : (l d, x d) = (l' d, x' d) :=
    of_not_not fun h => hd.not_ge (hmin d h)
  have hx : Agree a x x' := fun d hd => congrArg Prod.snd (he d hd)
  have hl : Agree a l l' := fun d hd => congrArg Prod.fst (he d hd)
  have hp : K.path w r b x l a = K.path w r b x' l' a :=
    path_congr w a.isLt.le .refl .refl ⟨fun _ => rfl,hx⟩ hl
  refine Tube.Apart.mono ?_
    (h.inside hr hs le_rfl (i := a.val+1) a.isLt)
    (h.inside hr hs' le_rfl (i := a.val+1) a.isLt)
  rw [path_succ, path_succ, ← hp]
  exact (h.kit a).apart (h.path hr hs a.isLt.le) (hr a) (hs a) (hs' a) hx ha

end OK
end Kits
end OAI.NumberTheory.Langlands.Search.Tile
