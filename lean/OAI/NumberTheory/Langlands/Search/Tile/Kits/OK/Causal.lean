module

public import OAI.NumberTheory.Langlands.Search.Tile.Route

/-!
# Causality of cell queries

Even if later labels are unknown, after exiting the central region the remaining
(backward) steps give predictable query endpoints. Thus a test marker cell can
be read just from the entry data of that block (given the test assignments), and
the initial squares of the first axis can be read before deciding the bin.

On the central region the virtual winner path obtained by painting agrees
with the actual winner path, even though the latter may also read some of
the winner in the test segment.
-/

public section

namespace OAI.NumberTheory.Langlands.Search.Tile.Kits.OK

variable {g n k : ℕ} {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {K : Kits g n k} {w : World g n L}
variable {r r' : Rigs g n k} {b b' : Bin n} {x : Cell g n}
variable (h : K.OK w) (hr : r.Valid) (hr' : r'.Valid)

include h hr hr'

lemma reverse_same {l l'} (hs : K.Has r b x l) (hs' : K.Has r' b' x l')
    {i} (hi : i ≤ g + 1) (hd : ¬Live i b x) (hd' : ¬Live i b' x)
    (he : K.path w r b x l i = K.path w r' b' x l' i) :
    (K.cell w r b x l).Same (K.cell w r' b' x l') w (g + 1) := by
  suffices ∀ j, i ≤ j → j ≤ g + 1 →
      (K.path w r b x l j).Same (K.path w r' b' x l' j) w j
    from this _ hi le_rfl
  intro j hij hj
  induction j, hij using Nat.le_induction with
  | base => rw [he]; exact Tube.Same.refl ..

  | succ j hij ih =>
    have step (a : Ax g) (hia : i ≤ a.val)
        (ha : (K.path w r b x l a).Same (K.path w r' b' x l' a) w a) :
        (K.path w r b x l (a.val+1)).Same (K.path w r' b' x l' (a.val+1)) w (a.val+1) := by
      have hx : ¬Live a b x := fun e => hd (e.mono hia)
      have hx' : ¬Live a b' x := fun e => hd' (e.mono hia)
      rw [path_succ, path_succ, (K a).child_exit _ _ _ hx, (K a).child_exit _ _ _ hx']
      cases a using Fin.cases with
      | zero => exact (hx Live.zero).elim
      | succ t =>
        exact (h.path hr hs t.succ.isLt.le).back_same (h.kit t.succ).zoom
          (h.path hr' hs' t.succ.isLt.le) ha rfl
    exact step ⟨j,hj⟩ hij (ih (Nat.le_of_succ_le hj))

lemma pilot_same (hz : r 0 = r' 0) (hi : Initial (x 0).2) :
    (K.cell w r b x r.win).Same (K.cell w r' b' x r'.win) w (g + 1) := by
  have hd (s : Bin n) : ¬Live ((0 : Ax g).val + 1) s x :=
    fun e => (e 0 (Nat.lt_succ_self _)).1 hi
  refine h.reverse_same hr hr' (K.has_win _ _ _) (K.has_win _ _ _) (0 : Ax g).isLt
    (hd b) (hd b') ?_

  rw [path_succ, path_succ,
    show K.path w r b x r.win (0 : Ax g) = Tube.root from K.path_zero ..,
    show K.path w r' b' x r'.win (0 : Ax g) = Tube.root from K.path_zero ..,
    (K 0).child_live _ _ _ Live.zero, (K 0).child_live _ _ _ Live.zero,
    (K 0).sheet_congr (show Here (0 : Ax g) b b' x x from .zero),
    show r.win 0 = r'.win 0 from congrArg Rig.win hz,
    hz, Program.initial _ (b' := b') (q := (r'.win 0, x 0)) hi]

lemma test_same {a d} (θ) (hm : (K a).Mark d b x)
    (hb : a ≠ 0 → b = b') (ha : Agree a.val r r')
    (ht : (r a).Match (r' a) d.1) :
    (K.cell w r b x (r.test a d θ)).Same
      (K.cell w r' b' x (r'.test a d θ)) w (g + 1) := by
  have hh : Here a b b' x x := .same hb
  have hm' := ((K a).mark_congr d hb).mp hm
  refine h.reverse_same hr hr' (has_test hr θ hm) (has_test hr' θ hm') a.isLt
    ((h.kit a).dead hm) ((h.kit a).dead hm') ?_
  have hl := (r.test_agree a d θ).trans
    ((Rigs.win_congr ha).trans (r'.test_agree a d θ).symm)
  have hprev : K.path w r b x (r.test a d θ) a = K.path w r' b' x (r'.test a d θ) a :=
    path_congr w a.isLt.le .refl ha hh hl

  have hq := ((K a).sheet b x).test_mem (r a) hm.2 θ
  rw [path_succ, path_succ,
    (K a).child_live _ _ _ hm.1, (K a).child_live _ _ _ hm'.1, hprev,
    Rigs.test_self, Rigs.test_self, ← (K a).sheet_congr hh,
    ((h.kit a).sheet b x).before_test (b' := b') (hr a) (hr' a) ht hq,
    show (r a).test d θ = (r' a).test d θ from ht.test d.2 θ]

omit [CutOK L] in
lemma main_eq_of_paint (hp : ∀ a, (r a).paint = (r' a).paint)
    (hu : ∀ a, (r a).pick = (r' a).pick)
    {i} (hi : i ≤ g+1) (hx : Live i b x) :
    K.main w r b x i = K.main w r' b x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    let a : Ax g := ⟨i,hi⟩
    have hl : Live a b x := hx.mono (Nat.le_succ i)
    have hc := hx a (Nat.lt_succ_self i)
    have hprev : K.main w r b x a = K.main w r' b x a := ih a.isLt.le hl
    have hs := (h.kit a).sheet b x
    rw [show i = a.val from rfl, main_succ, main_succ, hprev,
      (K a).child_live _ _ _ hl, (K a).child_live _ _ _ hl,
      hs.before_central (hr a) hc, hs.before_central (hr' a) hc]
    simp only [Rig.block, Rig.win, hp a, hu a]

end OAI.NumberTheory.Langlands.Search.Tile.Kits.OK
