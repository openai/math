module

public import OAI.NumberTheory.Langlands.Search.Voice
public import OAI.NumberTheory.Langlands.Search.Tile.Kits.OK.Causal
public import OAI.NumberTheory.Langlands.Search.Packing.Core

/-!
# Query board

A query consists of a tuple factor and a first-lattice cut. Its value will be
a scaled lift of a binary indicator placed at that tuple location. On a leaf
we only query a chain in each factor; thus differences read rank cells. We
show the induced reading events meet the separation criterion for packing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open Packing Wald

abbrev Query (g n : ℕ) (L : Type) := Factor g n × L
abbrev Sample (g n : ℕ) := Pixel g n × Labels g n

variable {g n k : ℕ} {r : Run g n k} {L : Type}

namespace Book
variable (B : Book r) (l : r.Leaf)

def targetCell (e : Pixel g n) : Sample g n := (e, (B.rigs l e.1).win)

def probeCell (j : Test g n k) (e : Pixel g n) : Sample g n :=
  (e, (B.rigs l e.1).test j.1.1 (dock j.1.2 e.1.2) j.1.2.2.1)

def sample (e : Pixel g n) : Read g n k → Sample g n
  | .test a i t => B.probeCell l ((a,i),t) e
  | _ => B.targetCell l e

end Book

namespace Kits
variable (K : Kits g n k)

def coeff (b : Bin n) : Read g n k → Pixel g n → ℝ
  | .test a i t => K.marker b ((a,i),t)
  | .pilot s => pilot s
  | .scan s => spike s

variable [CompleteLattice L] (w : World g n L) (B : Book r) (l : r.Leaf)

def On (u : Sample g n) : Prop := K.Has (B.rigs l u.1.1) l.bin u.1.2 u.2

def tube (u : Sample g n) := K.cell w (B.rigs l u.1.1) l.bin u.1.2 u.2

def head (u : Sample g n) : Query g n L := (u.1.1, (K.tube w B l u).top)
def foot (u : Sample g n) : Query g n L := (u.1.1, (K.tube w B l u).bot)

def diff {M : Type} [Sub M] (x : Query g n L → M) (u : Sample g n) :=
  x (K.head w B l u) - x (K.foot w B l u)

open Classical in
/-- Queries available on this leaf. -/
def board : Finset (Query g n L) :=
  (Finset.univ.filter (K.On B l)).biUnion (fun u => {K.head w B l u, K.foot w B l u})

lemma board_mem {q} :
    q ∈ K.board w B l ↔
    ∃ u, K.On B l u ∧ (q = K.head w B l u ∨ q = K.foot w B l u) := by
  classical
  simp [board]

def readings (x : Query g n L → ℝ) (d : Read g n k) : ℝ :=
  play (fun e => K.diff w B l x (B.sample l e d)) (K.coeff l.bin d)

/-- Search leaf events in query space. -/
def leaves : Leaves r.Leaf (Query g n L) where
  path := K.board w B
  event l := (fun y => K.readings w B l (get y)) ⁻¹' r.event l
  meas l := by
    refine (r.measurable_event _).preimage (measurable_pi_iff.mpr fun d => ?_)
    unfold readings play diff
    exact Finset.measurable_fun_sum _ fun _ _ => measurable_const.mul
      ((continuous_get _).sub (continuous_get _)).measurable

lemma on_target (e) : K.On B l (B.targetCell l e) :=
  K.has_win _ _ _

lemma on_probe {j e} (he : K.Active l.bin j e) :
    K.On B l (B.probeCell l j e) :=
  has_test (B.valid l e.1) _ he.2

lemma on_sample {d e} (hc : K.coeff l.bin d e ≠ 0) :
    K.On B l (B.sample l e d) := by
  cases d with
  | test => exact K.on_probe _ _ (by_contra fun he => hc (K.marker_zero _ he))
  | pilot => exact K.on_target B l e
  | scan => exact K.on_target B l e

variable {K B l} {u u' : Sample g n}

lemma On.head (hu : K.On B l u) : K.head w B l u ∈ K.board w B l :=
  (K.board_mem ..).mpr ⟨_,hu,.inl rfl⟩

lemma On.foot (hu : K.On B l u) : K.foot w B l u ∈ K.board w B l :=
  (K.board_mem ..).mpr ⟨_,hu,.inr rfl⟩

lemma coeff_congr {m : r.Leaf} {d} (h : r.known l m d) :
    K.coeff l.bin d = K.coeff m.bin d := by
  cases d with
  | test a i t =>
    have hb : a ≠ 0 → l.bin = m.bin := (show r.Ready l m a i.1 t from h).bin
    funext e
    rw [coeff, coeff, marker, marker, Active, Active, (K a).mark_congr _ hb]
  | pilot => rfl
  | scan => rfl

namespace OK
variable [Ranked L] [CutOK L] {w} (h : K.OK w)
include h

lemma tube_apart (hu : K.On B l u) (hu' : K.On B l u')
    (hs : u.1.1 = u'.1.1) (hne : u ≠ u') :
    (K.tube w B l u).Apart (K.tube w B l u') := by
  rcases u with ⟨⟨f,x⟩,ls⟩
  rcases u' with ⟨⟨f',x'⟩,ls'⟩
  change f = f' at hs
  subst f'
  refine h.apart (B.valid l f) hu hu' ?_
  rintro e
  obtain ⟨e,e'⟩ := Prod.mk.inj e
  exact hne (Prod.ext (Prod.ext rfl e) e')

lemma tube_width (hu : K.On B l u) :
    (K.tube w B l u).width = den L * K.unit :=
  h.cell_width (B.valid l u.1.1) hu

lemma chain {q q'} (hq : q ∈ K.board w B l) (hq' : q' ∈ K.board w B l)
    (hf : q.1 = q'.1) : q.2 ≤ q'.2 ∨ q'.2 ≤ q.2 := by
  obtain ⟨u,hu,he⟩ := (K.board_mem ..).mp hq
  obtain ⟨u',hu',he'⟩ := (K.board_mem ..).mp hq'
  let p := K.tube w B l
  have aux (v : Sample g n) (a) (ha : a = K.head w B l v ∨ a = K.foot w B l v) :
      v.1.1 = a.1 ∧ (p v).bot ≤ a.2 ∧ a.2 ≤ (p v).top := by
    rcases ha with rfl|rfl
    · exact ⟨rfl, (p v).le, le_rfl⟩
    · exact ⟨rfl, le_rfl, (p v).le⟩

  obtain ⟨ef,hb,ht⟩ := aux u q he
  obtain ⟨ef',hb',ht'⟩ := aux u' q' he'
  by_cases eu : u = u'
  · subst u'
    rcases he with rfl|rfl
    · exact .inr ht'
    · exact .inl hb'
  exact (h.tube_apart hu hu' (ef.trans (hf.trans ef'.symm)) eu).imp
    (fun e => ht.trans (e.trans hb')) (fun e => ht'.trans (e.trans hb))

lemma tube_known (B : Book r) {m : r.Leaf} {d} (hk : r.known l m d)
    {e} (hc : K.coeff l.bin d e ≠ 0) :
    (K.tube w B l (B.sample l e d)).Same (K.tube w B m (B.sample m e d)) w (g+1) := by
  cases d with
  | scan s =>
    obtain ⟨hw,ht⟩ := hk
    have hb : l.bin = m.bin := congrArg Prod.fst hw
    have hr := B.rigs_eq e.1 (show l.win = m.win from congrArg Prod.snd hw) ht
    simp only [Book.sample, Book.targetCell, tube, hb, hr]
    apply Tube.Same.refl
  | pilot s =>
    refine h.pilot_same (B.valid l e.1) (B.valid m e.1) (B.same e.1 hk) ?_
    change Initial (e.2 0).2
    by_contra hn
    exact hc (by rw [coeff, pilot, mask_neg hn, zero_mul])
  | test a i t =>
    have he : K.Active l.bin ((a,i),t) e := by_contra fun hn => hc (K.marker_zero _ hn)
    obtain ⟨et,hm⟩ := he
    change e.1.1 = t at et
    subst t
    change r.Ready l m a i.1 _ at hk
    exact h.test_same (B.valid l _) (B.valid m _) _ hm hk.bin
      (B.entry _ hk.toEntry) (B.matches_at _ hk)

lemma left_known (B : Book r) {m : r.Leaf} {d} (hk : r.known l m d)
    {e} (hc : K.coeff l.bin d e ≠ 0) :
    K.head w B l (B.sample l e d) = K.head w B m (B.sample m e d) ∧
      K.foot w B l (B.sample l e d) = K.foot w B m (B.sample m e d) ∧
      K.head w B l (B.sample l e d) ∈ K.board w B m ∧
      K.foot w B l (B.sample l e d) ∈ K.board w B m := by
  have hh := h.tube_known B hk hc
  have ef : (B.sample l e d).1.1 = (B.sample m e d).1.1 := by cases d <;> rfl
  have eh : K.head w B l (B.sample l e d) = K.head w B m (B.sample m e d) :=
    Prod.ext ef hh.top
  have eb : K.foot w B l (B.sample l e d) = K.foot w B m (B.sample m e d) :=
    Prod.ext ef hh.bot
  rw [coeff_congr hk] at hc
  have hm := K.on_sample B m hc
  refine ⟨eh,eb,?_⟩
  rw [eh,eb]
  exact ⟨hm.head w, hm.foot w⟩

lemma separated (B : Book r) (hr : r.Separated) :
    (K.leaves w B).Separated := by
  intro S hs
  refine hr S ?_
  intro i hi j hj
  obtain ⟨x, hx, y, hy, e⟩ := hs i hi j hj
  refine ⟨K.readings w B i (get x), hx, K.readings w B j (get y), hy, ?_⟩
  intro d hk
  unfold readings play

  rw [← coeff_congr (hk j hj)]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hc : K.coeff i.bin d a = 0
  · rw [hc, zero_mul, zero_mul]
  unfold diff
  obtain ⟨eh,eb,-⟩ := h.left_known B (hk j hj) hc
  dsimp only
  rw [← eh, ← eb,
    e _ (fun m hm => (h.left_known B (hk m hm) hc).2.2.1),
    e _ (fun m hm => (h.left_known B (hk m hm) hc).2.2.2)]

end OK
end Kits
end OAI.NumberTheory.Langlands.Search.Tile
