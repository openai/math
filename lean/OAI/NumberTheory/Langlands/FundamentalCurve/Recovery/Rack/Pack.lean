module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Jib
public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Tracks
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.FoldBasic

/-!
# Frame packing

First show that any finite frame atlas (rack) has a countable support.
Indeed pass to a tiling pair of columns: we can read the frame changes
on a short set. Consequently frame pullbacks themselves are supported too
(a property called Silent): compare them against a fresh column.
Then merge one such rack to one row via packing fixing another column.
This immediately controls mixed new↔old ratios against old anchors in
that column. This suffices:
* comparing against each such anchor shows the new rack silent on its
  row plus anchor rows, thus in fact silent on its row alone by using a
  second anchor (Silent.cut);
* so mixed ratios are controlled on any disjoint placement of new, old;
* folding again (now fixing a *new* rack at a row in the fixed column)
  gives control of new↔new ratios too.
-/

/-!
## Reading ratios on a small stage footprint
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack
open Sites CategoryTheory Shadow Ajar
open PrimeSpectrum TopologicalSpace Set
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W} {N : Type} {m : N → Model k P}
variable {D : Stage m} {E : Display k} {b : Bridge D E}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {Q : Torsor E G} {I : Type} [Fintype I]
variable {R S T : Rack Q b.X I}

abbrev Sub (D : Stage m) := Subalgebra k D.Chart
variable {A B : Sub D}

abbrev proj (A : Sub D) := comap A.val.toRingHom
theorem dense (A : Sub D) : DenseRange (proj A) := denseRange_spec _ Subtype.val_injective

abbrev gl (f : b.X ⟶ b.X) : D.Chart →+* D.Chart := germ f
abbrev pin (R : Rack Q b.X I) (i : I) : D.Chart := (R i).key

def Pins (R : Rack Q b.X I) (A : Sub D) : Prop := ∀ i, R.pin i ∈ A
abbrev Pins.nib (h : R.Pins A) (i : I) : A := ⟨_,h i⟩

theorem pin_pull (R : Rack Q b.X I) (f) (i) :
    (R.pull (f : b.X ⟶ b.X)).pin i = gl f (R.pin i) := rfl

namespace Pins

variable (h : R.Pins A)

theorem mono (h : R.Pins A) (le : A ≤ B) : R.Pins B := fun i => le (h i)

theorem pull (h : R.Pins A) {f : b.X ⟶ b.X} (le : MapsTo (gl f) A B) :
    (R.pull f).Pins B := fun i => le (h i)

theorem sum : ∑ i, h.nib i = 1 := Subtype.ext ((map_sum A.val _ _).trans R.total)

theorem cover (x) : ∃ i, x ∈ door (h.nib i) := door_cover h.sum x

theorem pre (i) (x) : proj A x ∈ door (h.nib i) ↔ x ∈ (R i).dom := Iff.rfl

end Pins

variable [IsSite E]

/-- All transition coordinates carried by one subalgebra. -/
structure Tie (R S : Rack Q b.X I) (A : Sub D) : Prop where
  lhs : R.Pins A
  rhs : S.Pins A
  has (i j) : ∃ r : PrimeSpectrum A → G,
    ContinuousOn r (door (lhs.nib i) ∩ door (rhs.nib j)) ∧
    ∀ x, x ∈ (R i).dom → x ∈ (S j).dom → r (proj A x) = (R i).ratio (S j) x

namespace Tie

variable (h : R.Tie S A)

def run (i j : I) : PrimeSpectrum A → G := (h.has i j).choose

theorem cont (i j) : ContinuousOn (h.run i j)
    (door (h.lhs.nib i) ∩ door (h.rhs.nib j)) := (h.has i j).choose_spec.1

theorem reads (i j) {x} (m : x ∈ (R i).dom) (n : x ∈ (S j).dom) :
    h.run i j (proj A x) = (R i).ratio (S j) x := (h.has i j).choose_spec.2 _ m n

include h
theorem symm : S.Tie R A := by
  refine ⟨h.rhs,h.lhs,fun j i => ⟨(h.run i j)⁻¹, ?_,fun x s r => ?_⟩⟩
  · rw [inter_comm]; exact (h.cont i j).inv
  · rw [Pi.inv_apply,h.reads i j r s,inv_eq_of_mul_eq_one_right
      (((R i).triangle _ _ r s r).trans ((R i).self r))]

theorem compare_pull {f g : b.X ⟶ b.X} (e : EqOn (gl f) (gl g) A)
    (agree : S.pull f = S.pull g) : R.pull f = R.pull g := by
  apply ext; intro i
  refine (S.pull f).compare _ _ (e (h.lhs i)) (fun j x m n q => ?_)
  have w : proj A (locMap f x) = proj A (locMap g x) := by
    ext u
    change gl f u.val ∈ x.asIdeal ↔ gl g u.val ∈ x.asIdeal
    rw [e u.property]
  have q' := agree ▸ q
  calc
    _ = (R i).ratio (S j) (locMap f x) := (R i).shift _ f m q
    _ = (R i).ratio (S j) (locMap g x) := by rw [← h.reads i j m q,← h.reads i j n q',w]
    _ = _ := by rw [agree]; exact ((R i).shift _ g n q').symm

theorem pull {f : b.X ⟶ b.X} (le : MapsTo (gl f) A B) :
    (R.pull f).Tie (S.pull f) B := by
  let k := ((gl f).comp A.val.toRingHom).codRestrict B (fun x => le x.property)
  refine ⟨h.lhs.pull le,h.rhs.pull le,
    fun i j => ⟨_, (h.cont i j).comp (continuous_comap k).continuousOn (fun _ x => x),
      fun x m n => (h.reads i j m n).trans ((R i).shift _ f m n).symm⟩⟩

theorem mono (le : A ≤ B) : R.Tie S B := by
  have g := h.pull (f := 𝟙 b.X) (B := B) (fun x hx => by rw [gl,germ_id]; exact le hx)
  rwa [pull_id,pull_id] at g

variable [T2Space G]

theorem run_mono (le : A ≤ B) (i j) {x : PrimeSpectrum B}
    (m : x ∈ door ((h.mono le).lhs.nib i)) (n : x ∈ door ((h.mono le).rhs.nib j)) :
    (h.mono le).run i j x = h.run i j (comap (Subalgebra.inclusion le).toRingHom x) :=
  dense_eq (dense B) ((openDoor _).inter (openDoor _)) ((h.mono le).cont i j)
    ((h.cont i j).comp (continuous_comap (Subalgebra.inclusion le).toRingHom).continuousOn
      (fun _ a => a))
    (fun _ a => ((h.mono le).reads _ _ a.1 a.2).trans (h.reads _ _ a.1 a.2).symm)
    (x := x) ⟨m,n⟩

theorem chain (g : S.Tie T A) (e : R.Tie T A) (i j t) {x}
    (m : x ∈ door (h.lhs.nib i)) (n : x ∈ door (h.rhs.nib j)) (k : x ∈ door (g.rhs.nib t)) :
    h.run i j x * g.run j t x = e.run i t x :=
  dense_eq (dense A)
    (((openDoor _).inter (openDoor _)).inter (openDoor (g.rhs.nib t)))
    (((h.cont i j).mono inter_subset_left).mul
      ((g.cont j t).mono (fun _ a => ⟨a.1.2,a.2⟩)))
    ((e.cont i t).mono (fun _ a => ⟨a.1.1,a.2⟩)) (by
      rintro y ⟨⟨a,b⟩,c⟩
      rw [Pi.mul_apply,h.reads i j a b, g.reads j t b c,e.reads i t a c]; exact Jib.triangle _ _ _ a b c)
    ⟨⟨m,n⟩,k⟩

end Tie

variable {x y z : Set P.I}

def book (D : Stage m) (x : Set P.I) : Sub D where
  carrier := {a | ∃ s : Finset P.I, ↑s ⊆ x ∧ a ∈ D.word s}
  add_mem' := by
    rintro _ _ ⟨s,l,h⟩ ⟨t,r,g⟩
    exact ⟨s ∪ t,by rw [Finset.coe_union]; exact union_subset l r,
      add_mem (D.word_mono Finset.subset_union_left h) (D.word_mono Finset.subset_union_right g)⟩
  mul_mem' := by
    rintro _ _ ⟨s,l,h⟩ ⟨t,r,g⟩
    exact ⟨s ∪ t,by rw [Finset.coe_union]; exact union_subset l r,
      mul_mem (D.word_mono Finset.subset_union_left h) (D.word_mono Finset.subset_union_right g)⟩
  algebraMap_mem' _ := ⟨∅,by simp,Subalgebra.algebraMap_mem _ _⟩

theorem book_fin (D : Stage m) (s : Finset P.I) : book D s = D.word s :=
  le_antisymm (by rintro _ ⟨_,l,h⟩; exact D.word_mono l h) (fun _ h => ⟨s,subset_rfl,h⟩)

theorem book_mono (l : x ⊆ y) : book D x ≤ book D y := by
  rintro _ ⟨_,r,h⟩; exact ⟨_,r.trans l,h⟩

theorem book_fold (f : D.Fold) (h : MapsTo f.row x y) :
    MapsTo f.map (book D x) (book D y) := by
  rintro _ ⟨_,l,t⟩
  exact ⟨_,by rw [Finset.coe_image]; exact image_subset_iff.mpr (l.trans h), f.map_mem t⟩

theorem book_short {U : Set D.Chart} (h : U.Countable) :
    ∃ x, x.Countable ∧ U ⊆ book D x := by
  choose s hs using fun a : U => a.val.cover
  have : Countable U := h
  exact ⟨_,countable_iUnion (fun a => (s a).countable_toSet),
    fun a ha => ⟨_,fun _ m => mem_iUnion.mpr ⟨⟨a,ha⟩,m⟩,hs ⟨a,ha⟩⟩⟩

theorem short [MetrizableSpace G] (R S : Rack Q b.X I) :
    ∃ x, x.Countable ∧ R.Tie S (book D x) := by
  have c i j : ContinuousOn ((R i).ratio (S j)) (door (R.pin i * S.pin j)) := by
    rw [door_mul]; exact (R i).cont _
  choose U ct g using fun i j => Ajar.countable (c i j)
  obtain ⟨x,t,h⟩ := book_short (((countable_range R.pin).union (countable_range S.pin)).union
    (countable_iUnion fun i => countable_iUnion (ct i)))
  have a : R.Pins (book D x) := fun i => h (.inl (.inl (mem_range_self _)))
  have o : S.Pins (book D x) := fun i => h (.inl (.inr (mem_range_self _)))
  refine ⟨_,t,a,o,fun i j => ?_⟩
  obtain ⟨r,l,e⟩ := g i j (book D x).val.toRingHom (a := a.nib i * o.nib j) rfl
    Subtype.val_injective (fun v m =>
      ⟨⟨v,h (.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,m⟩⟩))⟩,rfl⟩)
  rw [door_mul] at l e
  exact ⟨_,l,fun _ m n => e ⟨m,n⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack

end
end

/-!
## Packing an atlas on one row
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack
open Sites CategoryTheory Shadow Ajar
open PrimeSpectrum TopologicalSpace Set
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W} {N : Type} {m : N → Model k P}
variable {D : Stage m} {E : Display k} {b : Bridge D E}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {Q : Torsor E G} {I : Type} [Fintype I]
variable {R S T : Rack Q b.X I}

abbrev move (R : Rack Q b.X I) (p) := R.pull (b.row p)

theorem gl_row (b : Bridge D E) (p) : gl (b.row p) = (D.rowMap p).toRingHom := by
  unfold gl germ; rw [b.map]

theorem move_mul (R : Rack Q b.X I) (p q) : R.move (p*q) = (R.move q).move p := by
  rw [move,b.mul,pull_comp]

theorem move_one (R : Rack Q b.X I) : R.move 1 = R := by rw [move,b.one,pull_id]

theorem pin_move (R : Rack Q b.X I) (p i) :
    (R.move p).pin i = D.rowMap p (R.pin i) := by rw [move,pin_pull,gl_row]; rfl

/-- The actual atlas movement is supported on a track. -/
def Silent (R : Rack Q b.X I) (x : Set P.I) : Prop :=
  ∀ ⦃p q : D.Rows⦄, EqOn p q x → R.move p = R.move q

variable {x y z : Set P.I}

theorem Silent.move (h : R.Silent x) (p) : (R.move p).Silent (p '' x) := by
  intro u v e
  rw [← move_mul,← move_mul]
  exact h (fun _ m => e (mem_image_of_mem _ m))

private theorem one_img (D : Stage m) (x) : (1 : D.Rows) '' x = x := image_id x

private theorem joint {p q : D.Rows} (hx : x.Countable) (hy : y.Countable)
    (d : Disjoint x y) (g : Disjoint (p '' x) (q '' y)) : ∃ u : D.Rows, EqOn u p x ∧ EqOn u q y := by
  obtain ⟨u,e,w⟩ := zip (p := 1) (q := 1) hx hy (by rw [one_img,one_img]; exact d) g
  exact ⟨_,fun i => e i,fun i => w i⟩

theorem Silent.cut (s : R.Silent (x ∪ y)) (t : R.Silent (x ∪ z))
    (hx : x.Countable) (hy : y.Countable) (hz : z.Countable) (d : Disjoint (x ∪ y) z) :
    R.Silent x := by
  intro p q e
  obtain ⟨w,h⟩ := D.row_avoiding _ (ct_lt (((hx.union hy).image p).union ((hx.union hy).image q)))
  obtain ⟨u,a,g⟩ := joint (p := p) (q := w) (hx.union hy) hz d
    (disjoint_right.mpr (by rintro _ ⟨i,_,rfl⟩ h'; exact h i (.inl h')))
  obtain ⟨v,j,f⟩ := joint (p := q) (q := w) (hx.union hy) hz d
    (disjoint_right.mpr (by rintro _ ⟨i,_,rfl⟩ h'; exact h i (.inr h')))
  rw [← s a,← s j]
  apply t
  rintro i (ix|iz)
  · rw [a (.inl ix),e ix,j (.inl ix)]
  · rw [g iz,f iz]

variable [IsSite E]

theorem move_inj [T2Space G] {p} (e : R.move p = S.move p) : R = S := by
  have inj : Function.Injective (gl (b.row p)) := by rw [gl_row]; exact D.rowMap_injective p
  exact ext fun i => Jib.pull_inj (b.row p) inj (congrArg (fun r => r.atIdx i) e)

theorem Tie.compare_move (h : R.Tie S (book D x)) {p q : D.Rows} (e : EqOn p q x)
    (agree : S.move p = S.move q) : R.move p = R.move q :=
  h.compare_pull (by
    rw [gl_row,gl_row]
    rintro _ ⟨_,l,m⟩; exact D.rowMap_congr m (fun _ a => e (l a))) agree

theorem Tie.silent (h : R.Tie S (book D (x ∪ y))) (g : S.Silent y) :
    R.Silent (x ∪ y) :=
  fun _ _ e => h.compare_move e (g (e.mono subset_union_right))

theorem Tie.fold (h : R.Tie S (book D x)) (f : D.Fold) (a) (e : gl a = f.map.toRingHom)
    (l : MapsTo f.row x y) : (R.pull a).Tie (S.pull a) (book D y) :=
  h.pull (by rw [e]; exact book_fold f l)

theorem Tie.move (h : R.Tie S (book D x)) (p : D.Rows) (l : MapsTo p x y) :
    (R.move p).Tie (S.move p) (book D y) :=
  h.fold (D.rowFold p) (b.row p) (gl_row ..) l

/-- The mixed ratios between disjoint placements are readable on the union. -/
def Stays (R S : Rack Q b.X I) (x y : Set P.I) : Prop :=
  ∀ ⦃p q : D.Rows⦄, Disjoint (p '' x) (q '' y) →
    (R.move p).Tie (S.move q) (book D (p '' x ∪ q '' y))

theorem stays_of (hx : x.Countable) (hy : y.Countable) (a : R.Silent x) (g : S.Silent y)
    {p q : D.Rows} (d : Disjoint (p '' x) (q '' y))
    (h : (R.move p).Tie (S.move q) (book D (p '' x ∪ q '' y))) :
    R.Stays S x y := by
  intro r s w
  obtain ⟨u,e,t⟩ := zip hx hy d w
  rw [← a (fun i => e i),← g (fun i => t i),move_mul,move_mul]
  apply h.move u
  rintro _ (⟨i,m,rfl⟩|⟨i,m,rfl⟩)
  · exact .inl ⟨i,m,(e i m).symm⟩
  · exact .inr ⟨i,m,(t i m).symm⟩

theorem stays_of_one (hx : x.Countable) (hy : y.Countable) (a : R.Silent x) (g : S.Silent y)
    {p : D.Rows} (d : Disjoint x (p '' y))
    (h : R.Tie (S.move p) (book D (x ∪ p '' y))) :
    R.Stays S x y := by
  apply stays_of (p := 1) (q := p) hx hy a g (by rw [one_img]; exact d)
  rw [move_one,one_img]; exact h

theorem Stays.one (h : R.Stays S x y) {p : D.Rows} (d : Disjoint x (p '' y)) :
    R.Tie (S.move p) (book D (x ∪ p '' y)) := by
  have g := h (p := 1) (q := p) (by rw [one_img]; exact d)
  rwa [move_one,one_img] at g

theorem Stays.symm (h : R.Stays S x y) : S.Stays R y x := by
  intro _ _ d; rw [union_comm]; exact (h d.symm).symm

/-- Rack ready for placements on a short track. -/
structure Taut (R : Rack Q b.X I) (x : Set P.I) : Prop where
  short : x.Countable
  silent : R.Silent x
  tie : R.Tie R (book D x)
  stays : R.Stays R x x

private theorem silent_of_tiles [T2Space G] {p q : D.Rows} (t : Tiles p q)
    (h : (R.move p).Tie (R.move q) (book D (p '' x ∪ q '' x))) : R.Silent x := by
  intro u v e
  obtain ⟨l,m,d⟩ := D.disjoint_columns
  obtain ⟨r,i,j⟩ := t.zip (r := l*u) (s := m) (fun _ => d _)
  obtain ⟨s,k,a⟩ := t.zip (r := l*v) (s := m) (fun _ => d _)
  apply move_inj (p := l)
  rw [← move_mul,← move_mul,← i,← k,move_mul,move_mul]
  apply h.compare_move _ (by rw [← move_mul,← move_mul,j,a])
  rintro _ (⟨w,b,rfl⟩ | ⟨w,b,rfl⟩)
  · change (r*p) w = (s*p) w
    rw [i,k]; exact congrArg _ (e b)
  · change (r*q) w = (s*q) w; rw [j,a]

theorem taut [MetrizableSpace G] (R : Rack Q b.X I) : ∃ x, R.Taut x := by
  obtain ⟨p,q,t⟩ := tiles D
  obtain ⟨y,hy,h⟩ := R.short R
  obtain ⟨z,hz,g⟩ := (R.move p).short (R.move q)
  let x := y ∪ (p ⁻¹' z ∪ q ⁻¹' z)
  have ct : x.Countable := hy.union
    ((hz.preimage p.injective).union (hz.preimage q.injective))
  have w : z ⊆ p '' x ∪ q '' x := by
    intro i m
    rcases t.fill i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact .inl ⟨_,.inr (.inl m),rfl⟩
    · exact .inr ⟨_,.inr (.inr m),rfl⟩
  have e := g.mono (book_mono w)
  have s := silent_of_tiles t e
  exact ⟨_,ct,s,h.mono (book_mono subset_union_left),
    stays_of ct ct s s (t.apart.disj ..) e⟩

private theorem subap (p : D.Rows) (hx : x.Countable) :
    ∃ r s, Apart (p*r) (p*s) ∧ (∀ i, (p*r) i ∉ x) ∧ ∀ i, (p*s) i ∉ x := by
  obtain ⟨v,h⟩ := D.row_avoiding _ (ct_lt (hx.preimage p.injective))
  obtain ⟨r,s,t⟩ := tiles D
  exact ⟨_,_,(t.apart.move v).move p,fun i => h (r i),fun i => h (s i)⟩

theorem Taut.fold (h : R.Taut x) (hy : y.Countable) (f : D.Fold) (l : MapsTo f.row x y)
    (p : D.Rows) (fix : f.Fixes (Set.range p)) : ∃ S : Rack Q b.X I, S.Taut y := by
  obtain ⟨a,e,g⟩ := b.lift (fix.map_rowMap p subset_rfl)
  have e' : gl a = f.map.toRingHom := congrArg _ e
  let S := R.pull a
  have step (T : Rack Q b.X I) (z) (j : R.Stays T x z)
      (u) (w : ∀ i, (p*u) i ∉ x ∪ y) :
      S.Tie (T.move (p*u)) (book D (y ∪ (p*u) '' z)) := by
    have d : Disjoint x ((p*u) '' z) :=
      disjoint_right.mpr (by rintro _ ⟨i,_,rfl⟩ m; exact w i (.inl m))
    have t : (T.move (p*u)).pull a = T.move (p*u) := by
      rw [move,b.mul,← pull_comp,← Category.assoc,g]
    rw [← t]
    refine (j.one d).fold f a e' ?_
    rintro i (m|⟨i,m,rfl⟩)
    · exact .inl (l m)
    · exact .inr ⟨_,m,(fix.row _ ⟨u i,rfl⟩).symm⟩
  obtain ⟨r,s,d,v,w⟩ := subap p (h.short.union hy)
  have dr (z) : Disjoint y ((p*r) '' z) :=
    disjoint_right.mpr (by rintro _ ⟨i,_,rfl⟩ m; exact v i (.inr m))
  have ds : Disjoint y ((p*s) '' x) :=
    disjoint_right.mpr (by rintro _ ⟨i,_,rfl⟩ m; exact w i (.inr m))
  have m := step _ _ h.stays r v
  have sil := (m.silent (h.silent.move _)).cut
    ((step _ _ h.stays s w).silent (h.silent.move _)) hy
    (h.short.image _) (h.short.image _) (disjoint_union_left.mpr ⟨ds,d.disj ..⟩)
  have cross := stays_of_one hy h.short sil h.silent (dr x) m
  exact ⟨_,hy,sil,h.tie.fold f a e' l,
    stays_of_one hy hy sil sil (dr y) (step _ _ cross.symm r v)⟩

theorem pack [MetrizableSpace G] (R : Rack Q b.X I) {ok} (merges : D.Merges ok) :
    ∃ (y : Finset P.I) (S : Rack Q b.X I), S.Taut y := by
  obtain ⟨x,h⟩ := R.taut
  obtain ⟨f,i,_,m,_⟩ := merges.pack _ _ (ct_le h.short) (ct_lt countable_empty) (disjoint_empty _)
  obtain ⟨p,_,fix⟩ := m.column
  refine ⟨{i},h.fold (Finset.countable_toSet _) f (fun j h => ?_) p fix⟩
  exact Finset.mem_singleton.mpr (m.row _ h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack

end
end
