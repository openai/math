module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Call
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reader
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer

/-!
# Reel a satellite through a fresh marker

Auxiliary token-drawer step for positive horizontal lift.
The satellite packing itself can be signed. Use a single fresh
drawer of a specified role to
* correct its width, in the second face,
* get a fresh positive step, in the first face,
* place an early joint marker.

The first-face half of that marker, the step and the correction
will be used together; provide the resulting prefix, its usage
and its width.

Also verify finality at an actual final stamp for purposes of a
call on the visibility supply: even though the stamp is only
assumed final against challenges *allowed* (in the stock **and**
fitting the joint face), we can interpolate an allowed marker if
the joint face is nonempty.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Filter

set_option autoImplicit false

variable {I : Type} {s : Station I} {M : Machine I}

/-- Final against all sparse challengers. -/
theorem final_mark {z : Stamp M} (stock : WellStocked s.U s.K s.F) (ne : s.F.Nonempty)
    (hz : z.Final s) : Iris.Final s z.mark := by
  refine ⟨⟨?_,hz.1.spare, ?_⟩, hz.1.mark.mono fun _ h => h.2⟩
  · filter_upwards [hz.1.mark,hz.1.allowed.valid] with _ a b using ⟨a.1, b⟩
  intro A sp val
  obtain ⟨l,hl⟩ := stock.has_heading
  obtain ⟨b,j,d,bef⟩ := hl.leading.fresh ManyRoles.univ.has sp.batchSpare val
  obtain ⟨use,m⟩ := d.marker hl.1
  have e := hz.2 _ use.toAllowed use.spare
  unfold Station.Before at e
  filter_upwards [m,bef,e] with _ m b e
  exact (b.mono (by rfl) m).trans e ((Lane.marker_for ..).nonempty ne)

theorem apart {A B : Tokens} {F G : Face}
    (dj : Disjoint F.slots G.slots) (a : A.Fits F) (b : B.Fits G) :
    Disjoint A B :=
  Finset.disjoint_left.mpr fun _ i j =>
    Finset.disjoint_left.mp dj (a.1 _ i) (b.1 _ j)

theorem blur {U : UFrame I} {K : I → Supply.Kit} {F : Face}
    {A : I → Tokens} {r : Roles I} (a : Usage U K F r A) :
    Usage U K F (fun _ => Set.univ) A :=
  { a with roles := Eventually.of_forall (by intros; trivial) }

private theorem widen {U : UFrame I} {K : I → Supply.Kit} {F G : Face}
    {A : I → Tokens} {r : Roles I} (a : Usage U K F r A)
    (h : F ⊆ G) : Usage U K G r A :=
  a.enlarge (Eventually.of_forall fun _ => le_rfl) h (Eventually.of_forall fun _ => Set.Subset.rfl)

private theorem thin {U : UFrame I} {K : I → Supply.Kit} {F G : Face}
    {l : I → Lane} {r : Roles I} {b j}
    (d : Drawer U K F l r b j) (h : G ⊆ F) : Drawer U K G l r b j :=
  { d with lane := d.lane.mono fun _ a => ⟨a.1,h.trans a.2⟩ }

/-- Reel the satellite. Widths supplied in ambient coordinates;
positivity only on-slot. -/
theorem reel
    {S T : Finset ℕ} {r : Roles I} {x y a : Qty} {A : I → Tokens} {m : I → Marker}
    (stock : WellStocked s.U s.K s.F)
    (dj : Disjoint (s.F.onSlots S).slots (s.F.onSlots T).slots)
    (px : (s.F.onSlots S).White x) (py : (s.F.onSlots T).White y)
    (use : Usage s.U s.K (s.F.onSlots T) (fun _ => Set.univ) A)
    (wid : HasWidth s.U (s.F.onSlots T) A a)
    (fin : Iris.Final s m) (role : HasRole s.U r) :
    ∃ q : Iris.Call I, ∃ P : I → Tokens,
      q.Valid s S T x y ∧ q.m = m ∧
      Usage s.U s.K s.F r P ∧
      HasWidth s.U s.F P (x + (y-a)) ∧
      q.extra S T = fun i => (Slots.markers m T i).word ∪ A i ∪ P i := by
  obtain ⟨l,hl⟩ := stock.has_heading
  obtain ⟨j,p,v⟩ := role.supply hl.1
  let b i := (A i).nextBatch + s.batch
  have bn := (hl.leading.nextBatch use.spare.batchSpare use.valid).add_const hl.1 s.batch
  have d : Drawer s.U s.K s.F l r b j := hl.leading.drawer bn p v
  have bef := hl.leading.later use.valid
    (d.batch.le.mono fun _ h => ⟨Nat.le_add_right ..,h⟩) p.le
  let e i := (l i).marker s.F (b i) (j i)
  let D i := (Slots.markers e S i).word
  let B i := (l i).bar (b i) (j i) 0 x
  let C i := (l i).ammo (b i) (j i) (s.F.onSlots T) (y-a)
  have iS := s.F.onSlots_subset S
  have iT := s.F.onSlots_subset T
  obtain ⟨mu,mm⟩ := d.marker hl.1
  change Usage _ _ _ _ (fun i => (e i).word) at mu
  have da (i) : D i ⊆ (e i).word := by
    change Marker.word (Marker.onSlots _ _) ⊆ _
    rw [Marker.word_onSlots]
    exact Slots.subset ..
  have early : Iris.Early s e :=
    ⟨mu.valid.mono (fun _ h => ⟨Lane.marker_for .., h⟩),
      Eventually.of_forall (fun _ _ => Nat.le_add_left ..), mu.spare⟩
  have du := mu.mono (Eventually.of_forall da)
  obtain ⟨bu,bm⟩ := (thin d iS).bar (Wallet.const hl.1 (Face.supports_zero _))
    (Wallet.const hl.1 px.supports) (Eventually.of_forall fun _ => le_rfl)
      (Eventually.of_forall fun _ => px.nonneg)
  obtain ⟨cu,cm⟩ := (thin d iT).ammo
    (Wallet.const hl.1 (py.supports.sub wid.supports))
  change Usage _ _ _ _ B at bu
  change Usage _ _ _ _ C at cu
  have bw : HasWidth s.U (s.F.onSlots S) B x :=
    (Approaches.const px.supports).congr (bm.mono fun _ h =>
      (sub_zero x).symm.trans h.2.symm)
  have cw : HasWidth s.U (s.F.onSlots T) C (y-a) :=
    (Approaches.const (py.supports.sub wid.supports)).congr
      (cm.mono fun _ h => h.2.2.symm)
  have dw : HasWidth s.U s.F D 0 :=
    (Approaches.const (Face.supports_zero _)).congr
      (Eventually.of_forall fun _ => (Marker.width _).symm)
  have bs (i) : (B i).Steps := Lane.bar_steps
  have jb : ∀ᶠ i in s.U.f, (s.K i).Before (B i) (e i).word :=
    bm.mono fun i h => Lane.unmarked_before h.1 (bs i).unmarked _ _ 0
  have jc : ∀ᶠ i in s.U.f, (s.K i).Before (C i) (e i).word :=
    cm.mono fun _ h => Lane.unmarked_before h.1 h.2.1 _ _ 0
  refine ⟨⟨m,e,B,fun i => A i ∪ C i⟩, fun i => B i ∪ C i ∪ D i,
    ⟨fin,early,⟨px,blur bu,bw⟩,?_,⟨py,use.union (blur cu),?_⟩, jb,?_⟩,
    rfl, ((widen bu iS).union (widen cu iT)).union du, ?_, ?_⟩
  · apply Eventually.of_forall
    intro i t h F he
    obtain ⟨_,es⟩ := bs i t h
    cases es.symm.trans he
  · have dis : ∀ᶠ i in s.U.f, Disjoint (A i) (C i) := by
      filter_upwards [bef, cm] with _ h g using h.disjoint.mono_right g.1
    have w := wid.union cw dis
    rw [add_sub_cancel] at w
    exact w
  · filter_upwards [bef, mm, jc] with _ a b c using
      (a.mono (by rfl) b).union_left c
  · have dis : ∀ᶠ i in s.U.f, Disjoint (B i) (C i) := by
      filter_upwards [bu.fits,cu.fits] with _ a b using apart dj a b
    refine ((bw.enlarge iS).union (cw.enlarge iT) dis).union_zero dw ?_
    filter_upwards [jb,jc] with i h g using
      (h.union_left g).disjoint.mono_right (da i)
  · funext i
    change D i ∪ B i ∪ ((Slots.markers m T i).word ∪ (A i ∪ C i)) = _
    dsimp only
    ac_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
