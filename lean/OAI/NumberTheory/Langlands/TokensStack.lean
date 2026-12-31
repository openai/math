module

public import OAI.NumberTheory.Langlands.Spigot.SpigotMap
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Independent uses of a multiplier

Paper 4 L14–26 ("homogeneous", "simultaneous").
Stacking allows a homogeneous test to use its multiplier even on
**multiple independent slots for the auxiliary factor**, homogeneous
in **total**, not necessarily separately on each such slot.
Slots stay labeled, independently forwarded.

We state this for homogeneous tests as in `LatticeModifications.SpinFresh.Bright` over the
**direct sum** parameter (`stack`). Winner: a rotor on each slot.
Competitor: any rank-one battery per slot. In particular, same winner
(multiplier) on every slot, vs same competitor on every slot.

`SpinFresh.Match` is a syntax of these contests, including also
changes of parameter.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {N : Ac} [Tensor N] {Y Z : N}

namespace Spigot

/-- A multiplier on the left battery. -/
abbrev front (v : Spigot Y) (D) :=
  v.val ▷ₐ D ≫ₐ (tAssoc ..).hom

/-- A multiplier on the right battery. -/
abbrev tailSlot (w : Spigot Y) (D) :=
  (tBraid D w.carrier).hom ≫ₐ w.front D ≫ₐ Y ◁ₐ (tBraid ..).hom

/-- External sum on independent battery slots. -/
def plus (v w : Spigot Y) : Spigot Y :=
  ⟨_,v.front w.carrier + w.tailSlot v.carrier⟩

def stack (v : Spigot Y) (w : Spigot Z) : Spigot (bip Y Z) :=
  (v.post bip.inl).plus (w.post bip.inr)

/-! ## Slot reading -/

theorem post_post {X} (v : Spigot X) (e : Mor X Y) (f : Mor Y Z) :
    (v.post e).post f = v.post (e ≫ₐ f) := by
  simp only [post,Mor.seq_assoc,wr_seq]

theorem post_aid (v : Spigot Y) : v.post (aid _) = v := by
  simp [post]

theorem front_post (v : Spigot Y) (e : Mor Y Z) (D) :
    (v.post e).front D = v.front D ≫ₐ e ▷ₐ _ := by
  unfold front post
  dsimp only
  rw [wr_seq, Mor.seq_assoc, Mor.seq_assoc, tAssoc_nat,tMap_aid]

theorem back_post (w : Spigot Y) (e : Mor Y Z) (D) :
    (w.post e).tailSlot D = w.tailSlot D ≫ₐ e ▷ₐ _ := by
  unfold tailSlot
  simp only [front_post,Mor.seq_assoc,wr_seq_wl,wl_seq_wr]
  rfl

theorem post_plus (v w : Spigot Y) (e : Mor Y Z) :
    (v.plus w).post e = (v.post e).plus (w.post e) := by
  unfold plus
  rw [front_post,back_post]
  exact congrArg (mk _) (Mor.add_seq ..)

theorem stack_fst (v : Spigot Y) (w : Spigot Z) :
    (v.stack w).post bip.fst = ⟨_,v.front w.carrier⟩ := by
  rw [stack,post_plus,post_post,post_post,bip.inl_fst,bip.inr_fst,post_aid]
  simp [plus,post,tailSlot,front]

theorem stack_snd (v : Spigot Y) (w : Spigot Z) :
    (v.stack w).post bip.snd = ⟨_,w.tailSlot v.carrier⟩ := by
  rw [stack,post_plus,post_post,post_post,bip.inl_snd,bip.inr_snd,post_aid]
  simp [plus,post,front]

end Spigot

namespace LatticeModifications.SpinFresh

/-- A contest of multipliers, possibly with many slots. -/
inductive Match (r : N → ℝ) : {Y : N} → Spigot Y → Spigot Y → Prop
| rotor {Y : N} {v u : Spigot Y} (hv : v.Rotor r) (hu : r u.carrier = 1) :
    Match r v u
| post {Y Z : N} {v u : Spigot Y} (h : Match r v u) (e : Mor Y Z) :
    Match r (v.post e) (u.post e)
| plus {Y : N} {v u v' u' : Spigot Y} (h : Match r v u) (h' : Match r v' u') :
    Match r (v.plus v') (u.plus u')

variable {r} {v u : Spigot Y}

theorem Match.stack {v' u' : Spigot Z} (h : Match r v u) (h' : Match r v' u') :
    Match r (v.stack v') (u.stack u') :=
  (h.post _).plus (h'.post _)

theorem Match.project (hv : v.Rotor r) {e : Mor Y Z}
    (hp : ∃ i, i ≫ₐ e = aid _) {u : Spigot Z} (hu : r u.carrier = 1) :
    Match r (v.post e) u := by
  obtain ⟨i,hi⟩ := hp
  have t := (Match.rotor (u := u.post i) hv hu).post e
  rwa [Spigot.post_post,hi,Spigot.post_aid] at t

theorem Match.ranks (hr : Spigot.IsRank r) (h : Match r v u) :
    r v.carrier = 1 ∧ r u.carrier = 1 := by
  induction h with
  | rotor hv hu => exact ⟨hv.rank,hu⟩
  | post _ _ ih => exact ih
  | plus _ _ a b => simp [Spigot.plus,hr.tensor,a,b]

end LatticeModifications.SpinFresh
end OAI.NumberTheory.Langlands
