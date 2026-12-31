module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Ribbon.Pattern
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Stock.FullTestCubes
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Arc
import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook

/-!
# Cuboids of consecutive segments
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Ribbon

open _root_.CategoryTheory DG Cube PIT Supply Stock Filter

variable {I : Type} {M : Machine I} {S : Stock M} {n : ℕ}

open scoped Ac

abbrev Spot (n : ℕ) := Fin n → ℚ

/-- Keys consumed, from the indicated start tick on each string, by the
coordinate durations in x. -/
def keys (k : ℕ) (b : Fin n → ℕ) (x : Spot n) : Finset (Keys n k) :=
  Finset.univ.filter fun j => b j.1 ≤ j.2.val ∧ j.2.val < b j.1 + count k (x j.1)

/-- The raw matrix prescription: rail and fee, base sheet and
start ticks. All parameters including the ticks may vary by year
and row to the extent indicated by the types. -/
structure Thread (M : Machine I) (n : ℕ) where
  rail : Rail M n
  fee : ℚ →+ Entry I Idle
  base : Sheet M.N Idle
  start (i : I) : (base.box i).idx → Fin n → ℕ

namespace Thread

variable (r : Thread M n)

abbrev rack := r.rail.rack
abbrev k := r.rail.k
abbrev Row (i : I) := (r.base.box i).idx
abbrev atom (i : I) := (r.base.box i).term

abbrev strokes (x) (i) (l : r.Row i) := keys (r.k i) (r.start i l) x
abbrev payload (x) (i) (l : r.Row i) := (r.rack i).bag (r.strokes x i l)
abbrev gain (x) (i) (l : r.Row i) := deg (r.payload x i l)
abbrev tag (x : Spot n) := r.base.tag + r.fee (∑ j, x j)

/-! Single year operation. -/
section row

variable {i : I} {J : Type} (a : Rack M i J) (p : Pkt (M.N i) Grade)

@[implicit_reducible]
def rowPoint (x : p.idx → Finset J) : Pkt (M.N i) Grade :=
  ⟨_,fun l => (p.term l).mul (a.pos (x l))⟩

variable [DecidableEq J]

def rowArrow (j : M.Mask i) (x y) :
    Mat (M.R i) (M.bench i).A (rowPoint a p x) (rowPoint a p y) :=
  Mat.rows id fun l => (a.walk j (x l) (y l)).wl (p.term l)

variable {a}

private lemma row_id (s : a.Sound) (j x) : rowArrow a p j x x = Mat.id _ _ _ := by
  unfold rowArrow Mat.id
  congr 1
  funext l
  rw [s.id,Ent.wl_id]
  rfl

private lemma row_seq (s : a.Sound) (j) {x y z} (d : ∀ l, x l ⊆ y l) (e : ∀ l, y l ⊆ z l) :
    (rowArrow a p j x y).seq (rowArrow a p j y z) = rowArrow a p j x z := by
  unfold rowArrow
  rw [Mat.rows_seq_rows]
  congr 1
  funext l
  rw [← s.seq j (d l) (e l),Ent.wl_seq]
  rfl

private lemma row_guard {G : Guard M} (u : G.Coherent i)
    (g : ∀ j w, G.accepts i (a.grab j w)) (j x y k l) :
    G.accepts i ((rowArrow a p j x y).at k l) := by
  rcases eq_or_ne (id k) l with rfl|z
  · rw [rowArrow,Mat.rows_same]
    refine Guard.accepts_regrade (u.whisk ?_ _) _
    unfold Rack.walk Rack.take
    split
    · exact Guard.accepts_regrade (G := G) (g _ _) _
    · exact u.zero ..
  · rw [show (rowArrow a p j x y).at k l = 0 from Mat.rows_ne _ _ z]
    exact u.zero ..

end row

@[implicit_reducible]
def point (x : Spot n) : Sheet M.N Idle where
  box i := rowPoint (r.rack i) (r.base.box i) (r.strokes x i)
  tag := r.tag x

/-- Move forward (formula totalized even on non-ordered pairs). -/
def arrow (x y : Spot n) : MX M (r.point x).box (r.point y).box :=
  fun i j => rowArrow (r.rack i) _ j _ _

@[implicit_reducible]
def cube (p : Vtx n → Spot n) : Board M Idle n where
  obj s := r.point (p s)
  map _ := r.arrow _ _

/-- Cuboid with individual durations. -/
@[implicit_reducible]
def board (t : Spot n) := r.cube (corner 0 t)

@[implicit_reducible]
def plan (t : Spot n) : Pattern M (Box t) where
  obj x := r.point x.val
  map _ := r.arrow _ _

/-- The lengths in ticks fit from the indicated offsets. -/
def Fits (U : UFrame I) (t : Spot n) : Prop :=
  ∀ᶠ i in U.f, ∀ l j, r.start i l j + count (r.k i) (t j) ≤ span (r.k i)

structure Approved (S : Stock M) (t : Spot n) : Prop where
  license : r.rail.Licit S.E.loom r.fee ⊥
  fee : S.E.GridFee r.fee
  dir : 0 ≤ S.E.head.lab (r.fee 1)
  pos (j) : 0 < t j
  fits : r.Fits S.U t

/-! Any cube with tag behavior like a Convoy is literally a
Convoy board, via rebasing grade. Even off-filter. -/

def keyHop {i : I} (a : Rack M i (Keys n (r.k i)))
    (g : Vtx n → Grade) (w : Vtx n → Vtx n → Finset (Keys n (r.k i))) :
    Hop M i n where
  ped := a.ped
  gain := g
  act j {s t} _ := a.take j (w s t) _

@[implicit_reducible]
def cell (p : Vtx n → Spot n) (d : ℚ) : Convoy M Idle n where
  base := { box := fun i => ⟨_,fun l : r.Row i =>
              ⟨(r.atom i l).g + r.gain (p ⊥) i l,(r.atom i l).aux⟩⟩
            tag := r.tag (p ⊥) }
  fee := r.fee d
  hop i l := r.keyHop (r.rack i)
    (fun s => r.gain (p s) i l - r.gain (p ⊥) i l)
    (fun s t => r.strokes (p t) i l \ r.strokes (p s) i l)

-- For identifying keyHop on good years: Hops have only ≤ arrows,
-- so key equality also need only be on these.
lemma keyHop_eq {i : I} (a : Rack M i (Keys n (r.k i)))
    (g : Vtx n → Grade) (w : Vtx n → Vtx n → Finset (Keys n (r.k i)))
    (z : Vtx n → Finset (Keys n (r.k i))) (h : g = fun s => deg (a.bag (z s)))
    (k : ∀ s t, s ≤ t → w s t = z t \ z s) :
    r.keyHop a g w = a.hop z := by
  rw [h]
  refine congrArg (Hop.mk a.ped (fun s => deg (a.bag (z s)))) ?_
  funext j s t l
  exact congrArg (fun q => a.take j q _) (k s t l)

@[implicit_reducible]
private def shape (p : Vtx n → Spot n)
    (g : Vtx n → (i : I) → r.Row i → Grade) (t : Vtx n → Entry I Idle)
    (gap : Vtx n → Vtx n → (i : I) → r.Row i → Grade)
    (e : ∀ s v i l, gap s v i l = g v i l - g s i l) :
    Board M Idle n where
  obj s := { box := fun i => ⟨_,fun l => ⟨g s i l,(r.atom i l).aux ⊗ₒ (r.rack i).ped⟩⟩
             tag := t s }
  map {s v} _ := fun i j => Mat.rows id
    (fun l => (((r.rack i).take j (r.strokes (p v) i l \ r.strokes (p s) i l)
      (gap s v i l)).whiskL _).regrade (e s v i l))

private lemma shape_eq {p g g' t t'} (u : g = g') (v : t = t')
    (gap e gap' e') :
    r.shape p g t gap e = r.shape p g' t' gap' e' := by
  subst g' t'
  have : gap = gap' := by funext s v i l; rw [e,e']
  subst gap'
  rfl

lemma cube_eq_cell (p : Vtx n → Spot n) (d)
    (h : ∀ s, r.tag (p s) = r.tag (p ⊥) + level s • r.fee d) :
    r.cube p = (r.cell p d).board := by
  have g : (fun s i l => (r.atom i l).g + r.gain (p s) i l) =
      (fun s i l => (r.atom i l).g + r.gain (p ⊥) i l +
        (r.gain (p s) i l - r.gain (p ⊥) i l)) := by
    funext s i l
    rw [add_assoc,add_sub_cancel]
  exact r.shape_eq (p := p) g (funext h)
    (fun s v i l => r.gain (p v) i l - r.gain (p s) i l)
    (fun _ _ _ _ => (add_sub_add_left_eq_sub ..).symm)
    (fun s v i l => (r.gain (p v) i l - r.gain (p ⊥) i l) -
      (r.gain (p s) i l - r.gain (p ⊥) i l))
    (fun _ _ _ _ => (add_sub_add_left_eq_sub ..).symm)

lemma cube_corner_eq {x y : Spot n} {d} (h : ∀ j, y j - x j = d) :
    r.cube (corner x y) = (r.cell (corner x y) d).board := by
  refine r.cube_eq_cell _ _ fun s => ?_
  rw [tag,tag,add_assoc,← map_nsmul,← map_add,corner_bot]
  refine congrArg (fun t => r.base.tag + r.fee t) ?_
  rw [level,Finset.sum_smul,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold corner
  split
  · rw [one_smul,← h j,add_sub_cancel]
  · rw [zero_smul,add_zero]

end Thread

lemma mem_keys {k} {b} {x : Spot n} {j} :
    j ∈ keys k b x ↔
      b j.1 ≤ j.2.val ∧ j.2.val < b j.1 + count k (x j.1) := by simp [keys]

lemma count_mono (k) : Monotone (count k) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

lemma keys_mono (k b) {x y : Spot n} (h : x ≤ y) :
    keys k b x ⊆ keys k b y :=
  fun j u => mem_keys.mpr
    ⟨(mem_keys.mp u).1,(mem_keys.mp u).2.trans_le
      (Nat.add_le_add_left (count_mono k (h j.1)) _)⟩

namespace Thread

variable {r : Thread M n} {t : Spot n} (a : r.Approved S t)
include a

lemma Approved.comm : (r.plan t).Comm S.U where
  id x := by
    filter_upwards [a.license.sound] with i s j
    exact row_id (r.base.box i) s j (r.strokes _ i)
  seq d e := by
    filter_upwards [a.license.sound] with i s j
    exact row_seq (r.base.box i) s j
      (fun l => keys_mono _ (r.start i l) d) (fun _ => keys_mono _ _ e)

omit a in
private lemma linear (f : ℚ → Qty) (z : f 0 = 0) (w : ∀ x y, f (x+y) = f x + f y) (x) :
    f x = x • f 1 := by
  let g : ℚ →+ Qty := ⟨⟨f,z⟩,w⟩
  change g _ = x • g _
  simpa using map_rat_smul g x 1

omit a in
lemma year_linear (r : Thread M n) (x i) :
    (r.fee x).year i = x • (r.fee 1).year i :=
  linear (fun y => (r.fee y).year i) (by rw [map_zero];rfl)
    (by intros; rw [map_add];rfl) _

lemma Approved.mono : Monotone (fun y => (r.fee y).width) := by
  have line := linear (fun y => (r.fee y).width) (by rw [map_zero];rfl)
    (by intros; rw [map_add];rfl)
  intro x y h
  dsimp only
  rw [line x,line y]
  intro i
  refine mul_le_mul_of_nonneg_right h ?_
  by_cases e : i ∈ S.F
  · exact a.dir ⟨_,e⟩
  · exact ((a.fee 1).supports i e).ge

lemma Approved.support (x y : Spot n) : (r.arrow x y).Uses S.U ⊥ := by
  let G : Guard M := .ofRegion ⊥
  have v : G.Good S.U := Guard.good_ofRegion _
  change G.OK _ _
  filter_upwards [a.license.support,v] with i g u j k l
  exact row_guard (a := r.rack i) (r.base.box i) u g j _ _ k l

lemma Approved.go {x y : Spot n} (h : x ≤ y) :
    S.book.Go false (r.point x) (r.point y) (r.arrow x y) := by
  refine Stock.go (add_le_add le_rfl (a.mono (Finset.sum_le_sum fun j _ => h j))) ?_
  exact (a.support _ _).mono (.of_forall fun _ => bot_le)

theorem Approved.runsL (ok : ∀ s, S.OKL ((r.board t).obj s)) :
    S.bookL.Runs (r.board t) where
  ok := ok
  go l := goL.mp (a.go (corner_mono (fun j => (a.pos j).le) l))
  comm := a.comm.board (ends (fun j => (a.pos j).le))

theorem Approved.runs (ok : ∀ s, S.OK ((r.board t).obj s)) :
    S.book.Runs (r.board t) :=
  { ok := ok
    go := fun l => a.go (corner_mono (fun j => (a.pos j).le) l)
    comm := a.comm.board (ends (fun j => (a.pos j).le)) }

end Thread

end Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest

/-!
# Cell shapes after slicing
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Ribbon

open _root_.CategoryTheory DG Cube PIT Supply Stock Filter

variable {I : Type} {M : Machine I} {S : Stock M} {n : ℕ}

variable {k : ℕ} {b : Fin n → ℕ} {x y : Spot n} {d : ℚ}

def shift (k) (b : Fin n → ℕ) (x : Spot n) :=
  fun j => b j + count k (x j)

lemma segment
    (h : ∀ j, count k (y j) = count k (x j) + count k d) (s : Vtx n) :
    keys k b (corner x y s) \ keys k b x = sectionAt k d (shift k b x) s := by
  ext p
  rw [Finset.mem_sdiff,mem_keys,mem_keys,sectionAt,
    Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
  unfold shift corner
  split
  · rename_i e
    rw [and_iff_right e,h]
    omega
  · rename_i e
    simp [e]

lemma nested_diff {α : Type} [DecidableEq α] {A B C : Finset α} (h : A ⊆ B) :
    (C \ A) \ (B \ A) = C \ B := by
  ext z
  simp only [Finset.mem_sdiff]
  exact ⟨fun ⟨⟨c,n⟩,k⟩ => ⟨c,fun b => k ⟨b,n⟩⟩,
    fun ⟨c,k⟩ => ⟨⟨c,fun a => k (h a)⟩,fun p => k p.1⟩⟩

lemma deg_diff {α : Type} [DecidableEq α] {A B : Finset α} {Y : α → Tokens}
    (pw : Pairwise fun i j => Disjoint (Y i) (Y j)) (h : A ⊆ B) :
    deg (B.biUnion Y) - deg (A.biUnion Y) = deg ((B \ A).biUnion Y) := by
  have d : Disjoint ((B \ A).biUnion Y) (A.biUnion Y) :=
    Finset.disjoint_left.mpr fun z l r => by
      obtain ⟨i,s,t⟩ := Finset.mem_biUnion.mp l
      obtain ⟨j,p,q⟩ := Finset.mem_biUnion.mp r
      have n : i ≠ j := by rintro rfl; exact (Finset.mem_sdiff.mp s).2 p
      exact Finset.disjoint_left.mp (pw n) t q
  rw [sub_eq_iff_eq_add,← deg_union d,← Finset.union_biUnion,Finset.sdiff_union_of_subset h]

lemma sync {x y : ℚ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) :
    ∀ᶠ k in atTop, count k (x+y) = count k x + count k y := by
  filter_upwards [Aligned.eventually_aligned x,Aligned.eventually_aligned y] with k a b
  have h : (count k (x+y) : ℚ) * mesh k = ↑(count k x + count k y : ℕ) * mesh k := by
    rw [Nat.cast_add,add_mul]
    unfold count
    rw [(a.add b).floor (add_nonneg x0 y0),a.floor x0,b.floor y0]
  exact_mod_cast mul_right_cancel₀ (mesh_pos k).ne' h

namespace Thread

variable {r : Thread M n} {t : Spot n} (a : r.Approved S t)
include a

theorem Approved.slice (l : x ≤ y) (x0 : 0 ≤ x) (yt : y ≤ t)
    (pd : 0 < d) (h : ∀ j, y j - x j = d) :
    S.Slices r.rail d (r.cell (corner x y) d) := by
  have k : ∀ᶠ i in S.U.f,
      ∀ j, count (r.k i) (y j) = count (r.k i) (x j) + count (r.k i) d :=
    eventually_all.mpr fun j =>
      (show y j = x j + d by rw [← h,add_sub_cancel]).symm ▸
      a.license.grows.eventually (sync (x0 j) pd.le)
  filter_upwards [k,a.fits,a.license.sound] with i e f u p
  refine ⟨shift (r.k i) (r.start i p) x,r.keyHop_eq _ _ _ _ ?_ ?_,fun j => ?_⟩
  · funext s
    rw [corner_bot,← segment e]
    exact deg_diff u.disj (keys_mono _ _ (corner_mono l bot_le))
  · intro s v _
    rw [← segment e,← segment e]
    exact (nested_diff (keys_mono _ _ (corner_mono l bot_le))).symm
  · unfold shift
    rw [Nat.add_assoc,← e]
    exact le_trans (Nat.add_le_add_left (count_mono _ (yt j)) _) (f _ _)

theorem Approved.cast (l : x ≤ y) (x0 : 0 ≤ x) (yt : y ≤ t)
    (pd : 0 < d) (h : ∀ j, y j - x j = d) :
    S.Cast (r.cell (corner x y) d) :=
  (a.slice l x0 yt pd h).cast a.license pd rfl

end Thread

lemma keys_zero (k) (b : Fin n → ℕ) : keys k b 0 = ∅ := by
  ext p
  simp [mem_keys,count]

open Finset

lemma keys_card (h : ∀ j, b j + count k (x j) ≤ span k) :
    (keys k b x).card = ∑ j, count k (x j) := by
  calc
    _ = ∑ j, ((keys k b x).filter (fun p => p.1 = j)).card :=
      (card_eq_sum_card_fiberwise (fun _ _ => mem_univ _))
    _ = _ := sum_congr rfl fun j _ => by
      refine Eq.trans ?_ (card_range _)
      refine card_bij (fun p _ => p.2.val - b p.1) ?_ ?_ ?_
      · intro p e
        obtain ⟨u,rfl⟩ := mem_filter.mp e
        rw [mem_keys] at u; rw [mem_range]; omega
      · intro p e q f g
        rw [mem_filter,mem_keys] at e f
        rw [e.2,f.2] at g
        exact Prod.ext (e.2.trans f.2.symm) (Fin.ext (by rw [e.2] at e; rw [f.2] at f; omega))
      · intro l u
        rw [mem_range] at u
        have w := Nat.add_lt_add_left u (b j)
        exact ⟨(j,⟨b j + l,w.trans_le (h j)⟩),
          mem_filter.mpr ⟨mem_keys.mpr ⟨Nat.le_add_right ..,w⟩,rfl⟩,by simp⟩

namespace Thread

lemma payload_mono (r : Thread M n) (i l) (h : x ≤ y) :
    r.payload x i l ⊆ r.payload y i l :=
  biUnion_subset_biUnion_of_subset_left _ (keys_mono _ _ h)

lemma payload_zero (r : Thread M n) (i l) : r.payload 0 i l = ∅ := by
  rw [payload,strokes,keys_zero,Rack.bag,biUnion_empty]

lemma payload_all (r : Thread M n) (x i l) : r.payload x i l ⊆ r.rail.all i :=
  biUnion_subset_biUnion_of_subset_left _ (subset_univ _)

variable {r : Thread M n} {t : Spot n} (a : r.Approved S t)
include a

theorem Approved.width (x0 : 0 ≤ x) (xt : x ≤ t) :
    ∀ᶠ i in S.U.f, ∀ l,
      (r.payload x i l).width = (r.fee (∑ j, x j)).year i := by
  have k := a.license.grows.eventually
    (eventually_all.mpr fun j => Aligned.eventually_aligned (x j))
  filter_upwards [k,a.fits,a.license.width,a.license.sound] with i g f w u l
  have c := keys_card (b := r.start i l) fun j =>
    le_trans (Nat.add_le_add_left (count_mono _ (xt j)) _) (f l j)
  unfold payload strokes Rack.bag
  rw [Arc.uniform_width u.disj w,c,year_linear r (∑ j, x j),sum_smul,sum_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℚ,smul_smul]
  unfold count
  rw [(g j).floor (x0 j)]

end Thread

end Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
