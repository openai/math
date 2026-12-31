module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pair.Support

/-!
# Synchronizing labels of two full solutions

On an optimal pair, each atom's hull being top ("full") means constantly
occurring in any flat split band. Two full labels reading the same
distinguishing table synchronise: hulls of joint atoms are flat bands on
which the two respective letters see exactly the same event.

For the later extremal probability argument, we need a complement of
each such band; we get this by applying support also to the intersection
of the two atom events.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

namespace Event

variable {L : Type} [Lattice L] [BoundedOrder L] [IsModularLattice L]
  {e f : Event L}

/-- Intersection event. -/
def Comm.meet (h : e.Comm f) : Event L where
  yes := e.yes ⊓ f.yes
  no := e.no ⊔ f.no
  both := by
    constructor
    · rw [disjoint_iff, inf_comm e.yes, inf_assoc, inf_comm e.yes,
        (e.splits_no (x := e.no) le_rfl).distrib h.2, e.both.symm.inf_eq_bot, bot_sup_eq,
        ← inf_assoc, f.both.inf_eq_bot, bot_inf_eq]
    · rw [codisjoint_iff]
      apply top_unique
      have he : e.yes ≤ (e.yes ⊓ f.yes) ⊔ f.no := by
        conv_lhs => rw [← h.symm.1]
        exact sup_le_sup le_rfl inf_le_right
      exact e.both.sup_eq_top.ge.trans (sup_le (he.trans (sup_le_sup le_rfl le_sup_right))
        (le_sup_left.trans le_sup_right))

lemma split_meet {x : L} {g : Event L}
    (hy : g.yes = e.yes ⊓ f.yes) (hn : g.no = e.no ⊔ f.no)
    (h : e.Comm f) (se : e.Splits x) (sf : f.Splits x) : g.Splits x := by
  have he := sf.inf h.symm.1
  rw [← se]
  apply Event.Splits.sup
  · rw [← he, inf_assoc, ← hy]
    exact (splits_yes inf_le_right).sup
      (splits_no (by rw [hn]; exact inf_le_right.trans le_sup_right))
  · exact splits_no (by rw [hn]; exact inf_le_right.trans le_sup_left)

end Event

namespace Pair

variable {L W : Type} [CompleteLattice L] [Ranked L] [CompleteLattice W] [Ranked W]

variable {A R : Type}

/-- Compatibility across the pair including table readings. For table
entries we ask equality on nonzero intersections (rather than carrying
around the measured "answer"). -/
structure Compatible (p : Pair L W) (table : A → A → R)
    (r s : Label L A) : Prop where
  here : r.Comm s
  there : (r.push p.hi).Comm (s.push p.lo)
  back : (s.push p.hi).Comm (r.push p.lo)
  entry {a b c d} : p.lo (r.atom a ⊓ s.atom b) ⊓ p.hi (r.atom c ⊓ s.atom d) ≠ ⊥ →
    table a c = table b d

/-- The label commutes across the pair and has full support. -/
structure Full (p : Pair L W) (r : Label L A) : Prop where
  diag : p.Diagonal r
  all (a) : p.hull (r.atom a) = ⊤

variable {p : Pair L W} {table : A → A → R} {r s : Label L A}

lemma Compatible.symm (h : p.Compatible table r s) : p.Compatible table s r where
  here := h.here.symm
  there := h.back
  back := h.there
  entry {a b c d} he := (h.entry (by
    rw [inf_comm (r.atom b), inf_comm (r.atom d)]; exact he)).symm

namespace Compatible

variable (h : p.Compatible table r s) (hr : p.Full r) (hs : p.Full s)

private def joint (a b : A) : Event L :=
  (h.here.ev {a} {b}).meet

private lemma joint_split (a b : A) {x : W}
    (h₁ : (r.push p.lo).Splits x) (h₂ : (s.push p.lo).Splits x) :
    ((h.joint a b).map p.lo).Splits x :=
  Event.split_meet (map_inf _ _ _) (map_sup _ _ _) ((h.here.ev {a} {b}).map _) (h₁ _) (h₂ _)

include h hr hs in
private lemma joint_good (a b : A) : p.Good (h.joint a b) := by
  apply Event.Comm.symm
  constructor
  · change Event.Splits _ (p.hi (r.atom a ⊓ s.atom b))
    rw [map_inf]
    exact h.joint_split a b
      ((hr.diag.symm.atom a).inf (h.back.symm.atom b))
      ((h.there.symm.atom a).inf (hs.diag.symm.atom b))
  · change Event.Splits _ (p.hi (r.cell {a}ᶜ ⊔ s.cell {b}ᶜ))
    rw [map_sup]
    exact h.joint_split a b
      ((hr.diag.symm _).sup (h.back.symm _))
      ((h.there.symm _).sup (hs.diag.symm _))

variable [RankCC L] (k : p.Optimal)

include h hs k in
lemma mark_splits (a b : A) : s.Splits (p.hull (r.atom a ⊓ s.atom b)) := by
  apply k.hull_splits
  rw [map_inf]
  exact (h.back.atom a).inf (hs.diag.atom b)

include h hr k in
lemma mark_splits_left (a b : A) : r.Splits (p.hull (r.atom a ⊓ s.atom b)) := by
  rw [inf_comm]; exact h.symm.mark_splits hr k b a

include h hr hs k

lemma mark_compl (a b : A) :
    ∃ y, IsCompl (p.hull (r.atom a ⊓ s.atom b)) y ∧
      p.Flat y ∧ r.Splits y ∧ s.Splits y := by
  refine ⟨_, k.hull_isCompl (h.joint_good hr hs a b), k.core_flat _, ?_, ?_⟩
  · have : (r.push p.hi).Splits (p.lo (h.joint a b).no) := by
      change Label.Splits _ (p.lo (r.cell {a}ᶜ ⊔ s.cell {b}ᶜ))
      rw [map_sup]; exact (hr.diag _).sup (h.there _)
    exact fun t => k.splits_core (this t)
  · have : (s.push p.hi).Splits (p.lo (h.joint a b).no) := by
      change Label.Splits _ (p.lo (r.cell {a}ᶜ ⊔ s.cell {b}ᶜ))
      rw [map_sup]; exact (h.back _).sup (hs.diag _)
    exact fun t => k.splits_core (this t)

/-- Compare table entries when a high witness lies in a mark. -/
private lemma compare (a b c d : A) {x : L}
    (hx : x ≠ ⊥) (hm : x ≤ p.hull (r.atom a ⊓ s.atom b))
    (hcell : x ≤ r.atom c ⊓ s.atom d)
    (xs : (r.push p.lo).Splits (p.hi x))
    (xt : (s.push p.lo).Splits (p.hi x)) :
    table a c = table b d := by
  apply h.entry
  rw [inf_comm]
  exact ne_bot_of_le_ne_bot
    (k.hit_event (h.joint_good hr hs a b) (h.joint_split a b xs xt) hx hm)
    (inf_le_inf (p.hi_mono hcell) le_rfl)

variable [Finite A]

/-- Two marks with a common first label and overlapping have the same
second label. -/
lemma unique (hinj : Function.Injective table) {a b b' : A}
    (hn : p.hull (r.atom a ⊓ s.atom b) ⊓ p.hull (r.atom a ⊓ s.atom b') ≠ ⊥) :
    b = b' := by
  let x := p.hull (r.atom a ⊓ s.atom b) ⊓ p.hull (r.atom a ⊓ s.atom b')
  have xf : p.Flat x := (k.hull_flat _).inf (k.hull_flat _)
  have xs : s.Splits x := (h.mark_splits hs k a b).inf (h.mark_splits hs k a b')
  have xr : r.Splits x := (h.mark_splits_left hr k a b).inf (h.mark_splits_left hr k a b')
  refine hinj (funext fun d => ?_)
  -- Hit an arbitrary d in the overlap.
  have hn' := k.hit_flat hs.diag xf xs hn (a := d) (by rw [hs.all]; exact le_top)
  obtain ⟨c, hc⟩ := (xr.inf (h.here.atom d)).hit hn'
  let v := x ⊓ s.atom d ⊓ r.atom c
  have vcell : v ≤ r.atom c ⊓ s.atom d := le_inf inf_le_right (inf_le_left.trans inf_le_right)
  have vr : (r.push p.lo).Splits (p.hi v) := by
    unfold v
    rw [map_inf, map_inf]
    exact ((xf.switch r xr).inf (h.back.symm.atom d)).inf (hr.diag.symm.atom c)
  have vs : (s.push p.lo).Splits (p.hi v) := by
    unfold v
    rw [map_inf, map_inf]
    exact ((xf.switch s xs).inf (hs.diag.symm.atom d)).inf (h.there.symm.atom c)
  have vx : v ≤ x := inf_le_left.trans inf_le_left
  exact (h.compare hr hs k a b c d hc (vx.trans inf_le_left) vcell vr vs).symm.trans
    (h.compare hr hs k a b' c d hc (vx.trans inf_le_right) vcell vr vs)

/-- Marker band recognizes its atom by just one letter. -/
lemma sync (hinj : Function.Injective table) (a b : A) :
    p.hull (r.atom a ⊓ s.atom b) ⊓ r.atom a = r.atom a ⊓ s.atom b := by
  refine le_antisymm (le_inf inf_le_right ?_) (le_inf (k.le_hull _) inf_le_left)
  refine ((h.mark_splits hs k a b).inf (h.here.symm.atom a)).test fun b' => ?_
  by_cases e : b = b'
  · subst b'; exact inf_le_right
  · have he : p.hull (r.atom a ⊓ s.atom b) ⊓ p.hull (r.atom a ⊓ s.atom b') = ⊥ :=
      not_ne_iff.mp fun hn => e (h.unique hr hs k hinj hn)
    rw [inf_assoc]
    exact (inf_le_inf le_rfl (k.le_hull _)).trans (he.le.trans bot_le)

/-- Rewriting one whole label using the other and horizontal marks. -/
lemma rewrite_atom (hinj : Function.Injective table) (b : A) :
    s.atom b = ⨆ a, p.hull (r.atom a ⊓ s.atom b) ⊓ r.atom a := by
  simp_rw [h.sync hr hs k hinj _ b]
  refine le_antisymm ?_ (iSup_le fun _ => inf_le_right)
  exact (h.here.atom b).test fun a => le_iSup_of_le a (inf_comm _ _).le

end Compatible
end Pair

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
