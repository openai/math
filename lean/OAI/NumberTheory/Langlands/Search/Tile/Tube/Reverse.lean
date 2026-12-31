module

public import OAI.NumberTheory.Langlands.Search.Tile.Tube

/-!
# Backward transitions

On a jet axis, in a region not needed for testing cost, we can split children in
reverse order. This makes interval endpoints invariant under changing labels
(also at subsequent axes). Used for common-prefix causality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search.Tile.Tube

variable {g n : ℕ} {i : Fin g} {L : Type} [CompleteLattice L]
variable (p p' : Tube g n L) (w : World g n L)

def image (k : ℕ) (d : World.Deck g n) : L :=
  p.bot ⊔ (p.raw ⊓ w.cover p.base k d)

/-- Equivalent as far as backward splits are concerned. -/
structure Same (k : ℕ) : Prop where
  bot : p.bot = p'.bot
  top : p.top = p'.top
  eq (d) : d.OK → p.image w k d = p'.image w k d

lemma Same.refl (k) : p.Same p w k :=
  ⟨rfl, rfl, fun _ _ => rfl⟩

variable (z : Zoom g n i.succ)

def suffix (j : ℕ) : L :=
  p.bot ⊔ (p.raw ⊓ w.G.opp p.base i (z.y j))

def back (q : Dot g n i.succ) : Tube g n L :=
  p.focus w z q (p.suffix w z (q.2.2.val + 1))

lemma back_bot (q) : (p.back w z q).bot = p.suffix w z (q.2.2.val + 1) := rfl

namespace OK
variable [Ranked L]
variable {p p' w z} (hp : p.OK w i.succ)
variable (hz : z.OK w.c)
include hp hz

lemma back_top (q) : (p.back w z q).top = p.suffix w z q.2.2 := by
  rw [suffix, hp.raw_even.opp_split hp.world q.1
    (hz.y_mem q.2.2.isLt.le) (hz.y_mem q.2.2.isLt)
    (hz.y_mono.monotone (Nat.le_succ _)),
    sup_comm (p.raw ⊓ _), ← sup_assoc]
  rfl

lemma suffix_anti {j k} (hk : k ≤ M g n) (he : j ≤ k) :
    p.suffix w z k ≤ p.suffix w z j :=
  sup_le_sup le_rfl (inf_le_inf le_rfl (hp.world.valid.opp_anti _ _
    (hz.y_mem (he.trans hk)) (hz.y_mem hk) (hz.y_mono.monotone he)))

lemma suffix_rank {j} (hj : j ≤ M g n) :
    rk (p.suffix w z j) = p.width * (1 - z.y j) + rk p.bot := by
  rw [suffix, sup_comm, ← sub_eq_iff_eq_add, ← gap_eq, hp.opp_gap (hz.y_mem hj)]

lemma back_step [CutOK L] (q) : p.Step w z q (p.back w z q) := by
  refine hp.step hz le_sup_left (sup_le_sup le_rfl inf_le_left)
    (fun e => (i.succ_ne_zero e).elim) ?_
  change (p.back w z q).width = _
  rw [width, hp.back_top hz, back_bot, hp.suffix_rank hz q.2.2.isLt.le,
    hp.suffix_rank hz q.2.2.isLt, hz.unit_eq, Zoom.y, Zoom.y, Nat.cast_succ]
  ring

lemma back_le {q v : Dot g n i.succ} (h : q.2.2 < v.2.2) :
    (p.back w z v).top ≤ (p.back w z q).bot := by
  rw [hp.back_top hz, back_bot]
  exact hp.suffix_anti hz v.2.2.isLt.le h

lemma back_apart {q v : Dot g n i.succ} (h : q.2 ≠ v.2) :
    (p.back w z q).Apart (p.back w z v) := by
  have : q.2.2 ≠ v.2.2 := fun he => h (Prod.ext (Subsingleton.elim ..) he)
  exact this.symm.lt_or_gt.imp (hp.back_le hz) (hp.back_le hz)

lemma suffix_image {j} (hj : j ≤ M g n) :
    p.suffix w z j = p.image w i.succ (World.Deck.unit.put i (0,0) (z.y j) 1) := by
  rw [image, World.put_cover, hp.world.opp_slice _ _ _ (hz.y_mem hj), ← inf_assoc,
    inf_eq_left.mpr (inf_le_of_left_le (hp.raw_even.le.trans (hp.world.le_unit ..)))]
  rfl

lemma back_image (q) {d : World.Deck g n} (hd : d.OK) :
    (p.back w z q).image w (i.succ.val + 1) d =
      p.suffix w z (q.2.2.val + 1) ⊔ p.image w i.succ (d.put i (0,0) (z.y q.2.2) 1) := by
  have hs := hz.y_mem q.2.2.isLt.le
  have ht := hz.y_mem q.2.2.isLt
  rw [image, back_bot, image, World.put_cover, hp.world.opp_slice _ _ _ hs, ← inf_assoc p.raw]
  let S := p.suffix w z (q.2.2.val + 1)
  have he := hp.raw_even.opp_split_cover hp.world hd q.1 hs ht
    (hz.y_mono.monotone (Nat.le_succ _))
  dsimp only at he

  have hlo : p.bot ≤ S := le_sup_left
  rw [he, ← sup_assoc S p.bot, sup_eq_left.mpr hlo,
    ← sup_assoc S (_ ⊓ _),
    sup_eq_left.mpr (show p.raw ⊓ w.G.opp p.base i (z.y (q.2.2.val + 1)) ⊓ _ ≤ S ⊔ _ from
      inf_le_of_left_le (le_trans (b := S) le_sup_right le_sup_left))]
  rfl

lemma back_same (hp' : p'.OK w i.succ) (hs : p.Same p' w i.succ)
    {q v : Dot g n i.succ} (he : q.2 = v.2) :
    (p.back w z q).Same (p'.back w z v) w (i.succ.val + 1) := by
  have hsuf (j) (hj : j ≤ M g n) : p.suffix w z j = p'.suffix w z j := by
    rw [hp.suffix_image hz hj, hp'.suffix_image hz hj]
    exact hs.eq _ (World.Deck.unit_ok.put _ _ (hz.y_mem hj) World.one_mem)
  constructor
  · rw [back_bot, back_bot, he]
    exact hsuf _ v.2.2.isLt
  · rw [hp.back_top hz, hp'.back_top hz, he]
    exact hsuf _ v.2.2.isLt.le
  · intro d hd
    rw [hp.back_image hz _ hd, hp'.back_image hz _ hd, he, hsuf _ v.2.2.isLt,
      hs.eq _ (hd.put _ _ (hz.y_mem v.2.2.isLt.le) World.one_mem)]

end OK
end OAI.NumberTheory.Langlands.Search.Tile.Tube
