module

import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal
import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Primer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blueprint

/-!
# Putting blueprints into drawers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


namespace Blueprint

open Supply Filter

variable {F : Face} {p : Blueprint} {l : Lane} {b j k : ℕ} {A : Tokens}

open Classical in
theorem mem_pouch {t} :
    t ∈ pouch F l b j ↔
    t ∈ l.cell b j ∧ ({t} : Tokens).Fits F ∧ ({t} : Tokens).Regular :=
  Finset.mem_filter

theorem pouch_in : pouch F l b j ⊆ l.cell b j :=
  fun _ h => (mem_pouch.mp h).1

theorem subset_pouch (s : A ⊆ l.cell b j) (a : A.Fits F) (r : A.Regular) :
    A ⊆ pouch F l b j := by
  intro _ h
  exact mem_pouch.mpr
    ⟨s h,a.mono (Finset.singleton_subset_iff.mpr h),r.mono (Finset.singleton_subset_iff.mpr h)⟩

theorem pouch_fits : (pouch F l b j).Fits F :=
  ⟨fun _ h => (mem_pouch.mp h).2.1.1 _ (Finset.mem_singleton_self _),
   fun _ h => (mem_pouch.mp h).2.1.2 _ (Finset.mem_singleton_self _)⟩

theorem pouch_regular : (pouch F l b j).Regular :=
  fun _ h => (mem_pouch.mp h).2.2 _ (Finset.mem_singleton_self _)

theorem role_reserve {t} (h : t ∈ p.reserve F l j) : t.addr.role = j := by
  rcases Finset.mem_union.mp h with h|h <;> rw [Lane.cell_addr (pouch_in h)] <;> rfl


theorem disjoint_reserve {q : Blueprint} {G : Face} {l' : Lane} {k} (n : j ≠ k) :
    Disjoint (p.reserve F l j) (q.reserve G l' k) :=
  Finset.disjoint_left.mpr fun _ t s => n ((role_reserve t).symm.trans (role_reserve s))

theorem tendsto_cap (p : Blueprint) : Tendsto p.cap atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  have h : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (k+1), p.size i ≤ n :=
    (eventually_all_finset _).mpr fun _ _ => eventually_ge_atTop _
  filter_upwards [h,sqrt_tendsto.eventually (eventually_ge_atTop k)] with n a b
  exact Nat.le_findGreatest b (fun i t => a _ (Finset.mem_range.mpr (by omega)))

theorem cap_spec {n} (h : k ≤ p.cap n) : k ≤ n.sqrt ∧ p.size k ≤ n := by
  refine ⟨h.trans (Nat.findGreatest_le _),?_⟩
  have : ∀ i ≤ p.cap n, p.size i ≤ n :=
    Nat.findGreatest_spec (P:=fun k => ∀ i ≤ k, p.size i ≤ n) (Nat.zero_le _) (by simp [size,span])
  exact this k h

structure Open (p : Blueprint) (F : Face) (l : Lane) (j : ℕ) (K : Kit) (k : ℕ) : Prop where
  has : K.Has F l
  bat : p.batch ≤ l.n
  role : j ≤ l.n
  size : p.size k ≤ l.n
  spool : l.CanSpool F (mesh k • p.x) (p.size k)

theorem stitch_steps (i) : (p.stitch l j k i).Steps :=
  Lane.bar_steps

private theorem mark_for (i) : (p.markAt F l j i).For F :=
  (Lane.marker_for ..).copy i


private theorem stitch_mark_disjoint (i i') :
    Disjoint (p.stitch l j k i) (p.markAt F l j i').word := by
  apply Finset.disjoint_left.mpr
  intro _ t u
  obtain ⟨_,_,rfl⟩ := Marker.mem_word.mp u
  exact (stitch_steps i).unmarked _ t _ _ rfl

namespace Open
variable {K} (o : Open p F l j K k) {i i' : ℕ}
include o

private theorem stitch_in (t : i < p.size k) :
    p.stitch l j k i ⊆ l.cell p.batch j :=
  (o.spool.single_subset t).trans (o.spool.spool_subset ..)

private theorem stitch_fits (t : i < p.size k) :
    (p.stitch l j k i).Fits F :=
  (o.spool.spool_fits ..).mono (o.spool.single_subset t)

private theorem chip_in (t : i < p.size k) :
    p.chipAt F l j k i ⊆ l.cell p.batch j := by
  unfold chipAt
  split
  · exact Finset.union_subset (o.stitch_in t)
      (Lane.marker_subset o.has.2 _ _ (t.trans_le o.size))
  · exact o.stitch_in t

private theorem chip_fits (t : i < p.size k) :
    (p.chipAt F l j k i).Fits F := by
  unfold chipAt
  split
  · exact (o.stitch_fits t).union (mark_for _).2.2
  · exact o.stitch_fits t

private theorem chip_ok (t : i < p.size k) :
    Forge.Chip p.x p.mark K F (p.reserve F l j) k (p.chipAt F l j k i) where
  inside := by
    refine (subset_pouch (o.chip_in t) (o.chip_fits t) ?_).trans Finset.subset_union_left
    unfold chipAt
    split
    · exact (stitch_steps _).regular.union (mark_for _).regular
    · exact (stitch_steps _).regular
  legal := (o.chip_in t).trans ((Lane.cell_subset o.bat o.role).trans o.has.1)
  fits := o.chip_fits t
  plain := by
    unfold chipAt
    split
    · exact (stitch_steps _).plain.union (Marker.plain _)
    · exact (stitch_steps _).plain
  width := by
    have e : (p.stitch l j k i).width = mesh k • p.x := o.spool.width_single o.has.2 ..
    unfold chipAt
    split
    · rw [Tokens.width_union (stitch_mark_disjoint ..),e,Marker.width,add_zero]
    · exact e
  steps e := by
    simpa [chipAt,e] using stitch_steps (p:=p) (l:=l) (j:=j) (k:=k) i
  cell {b} e := by
    have a : p.batch = b := by simp [batch,e]
    subst b; exact ⟨_,rfl,fun _ h => Lane.cell_addr (o.chip_in t h)⟩
  batch {b} e := by
    have a : p.batch = b := by simp [batch,e]
    subst b
    have h : p.mark.isSome := by simp [e]
    rw [chipAt,ite_eq_left h]
    have t' := Lane.unmarked_before (o.stitch_in t) (stitch_steps i).unmarked K F i
    exact ⟨_,t'.marked,mark_for _,rfl,fun _ t =>
      stitch_steps i _ ((Finset.mem_union.mp (Finset.mem_sdiff.mp t).1).resolve_right
        (Finset.mem_sdiff.mp t).2)⟩

private theorem pair (t : i ≠ i') :
    Disjoint (p.chipAt F l j k i) (p.chipAt F l j k i') := by
  unfold chipAt
  split
  · refine Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨o.spool.single_disjoint t,stitch_mark_disjoint ..⟩,
       Finset.disjoint_union_right.mpr ⟨(stitch_mark_disjoint ..).symm,?_⟩⟩
    apply Finset.disjoint_left.mpr
    intro u a b
    obtain ⟨_,_,rfl⟩ := Marker.mem_word.mp a
    obtain ⟨_,_,e⟩ := Marker.mem_word.mp b
    exact t (congrArg Token.idx e.symm)
  · exact o.spool.single_disjoint t

theorem briefAnchor :
    let A := p.anchor F l j k
    A ⊆ l.makeCell (p.batch+1) j (4 * (l.n + 1)) ∧ A.Fits F ∧
      A.Unmarked ∧ A.width = -p.total k := by
  have tot : p.total k = Lane.stretch (mesh k • p.x) (center k) := by
    rw [total,Lane.stretch,Nat.cast_smul_eq_nsmul]
  have neg : F.supports (-p.total k) := by rw [tot]; exact (o.spool.stretch_supp _).neg
  have ca : center k ≤ p.size k := by
    exact (Nat.div_le_self ..).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos p.n))
  have ag (c) : Aligned l.n ((-p.total k) c) := by
    rw [tot]; exact (o.spool.stretch_aligned _ _).neg
  have bd c : |(-p.total k) c| ≤ l.n := by
    rw [tot, Pi.neg_apply, abs_neg, abs_of_nonneg (o.spool.stretch_nonneg _ _)]
    exact (o.spool.stretch_mono ca _).trans (o.spool.le _)
  unfold anchor briefAmmo
  exact Classical.epsilon_spec (p := fun A : Tokens =>
    A ⊆ l.makeCell (p.batch+1) j (4 * (l.n + 1)) ∧ A.Fits F ∧
      A.Unmarked ∧ A.width = -p.total k)
    ⟨_, Touchdown.load_here o.has.2
      (neg.mono fun _ t => Face.mem_onSlots.mpr ⟨o.has.2 t,Face.slot_mem t⟩)
      ag bd⟩

theorem supplies : p.Supplies F l j K k := by
  obtain ⟨a₀,b,c,e⟩ := o.briefAnchor
  have a := a₀.trans Touchdown.mini_sub
  refine ⟨fun i => o.chip_ok (p.index k i).isLt,
    fun _ _ t => o.pair fun e => t ((p.index k).injective (Fin.ext e)),
    (subset_pouch a b c.regular).trans Finset.subset_union_right,
    e, ?_, fun i => o.chip_in (p.index k i).isLt⟩
  refine fun i => Finset.disjoint_left.mpr fun _ t u => ?_
  exact Nat.succ_ne_self _ (congrArg Addr.batch ((Lane.cell_addr (a t)).symm.trans
    (Lane.cell_addr (o.chip_in (p.index k i).isLt u))))

end Open

variable {I : Type} {U : UFrame I} {L : I → Lane} {K : I → Kit}

/-- Proof for using this drawer role. -/
structure Reaches (U : UFrame I) (K : I → Kit) (F : Face)
    (L : I → Lane) (r : I → Set ℕ) (j : I → ℕ) : Prop where
  growing : Supply.Growing U L
  lane : ∀ᶠ i in U.f, (K i).Has F (L i)
  pocket : Pocket U L j
  role : ∀ᶠ i in U.f, j i ∈ r i

namespace Reaches

variable {r : I → Set ℕ} {j : I → ℕ} (h : Reaches U K F L r j)
include h

theorem drawer (b) : Drawer U K F L r (fun _ => b) j :=
  ⟨h.lane,Pocket.const h.growing b,h.pocket,h.role⟩

theorem pouch_usage (b) : Usage U K F r (fun i => pouch F (L i) b (j i)) :=
  (h.drawer b).usage (.of_forall fun _ => pouch_in) (.of_forall fun _ => pouch_fits)
    (.of_forall fun _ => pouch_regular)

theorem reserve_usage (p : Blueprint) :
    Usage U K F r (fun i => p.reserve F (L i) (j i)) :=
  (h.pouch_usage _).union (h.pouch_usage _)

theorem supplies (s : F.supports p.x) (g : 0 ≤ p.x) :
    ∀ᶠ i in U.f, ∀ k ≤ p.cap (L i).n, p.Supplies F (L i) (j i) (K i) k := by
  filter_upwards [h.growing.canSpool (p.n+1) s g,h.lane,h.pocket.le,
    (h.drawer p.batch).batch.le]
    with _ spool lane role bat _ hk
  have ck := cap_spec hk
  exact Open.supplies ⟨lane,bat,role,ck.2,spool _ ck.1⟩

end Reaches
end Blueprint

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
