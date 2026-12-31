module

public import OAI.NumberTheory.Langlands.AbelSb
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar.Slices
public import OAI.NumberTheory.Langlands.Recording.Layers.Valid.LayersRows
public import OAI.NumberTheory.Langlands.Recording.Tests
public import OAI.NumberTheory.Langlands.Recording.RoomParity
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.Recording.Layers.LayersBasic
import Mathlib.Tactic.Linarith

/-! # Flags, pure slices and projections -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
open scoped Ac

variable {E : Ac.{0}} [Abel E] {T : E} {L B : Type} [LinearOrder B]
  (p : L → B) (f : Set L → Sb T)

/-- Local flag law. Within a bucket preserve intersections. -/
structure Window : Prop where
  lo : f ∅ = ⊥
  hi : f Set.univ = ⊤
  mono : Monotone f
  inter (b : B) {s t} : pre p b ⊆ s → s ⊆ upto p b → pre p b ⊆ t → t ⊆ upto p b →
    f (s ∩ t) = f s ⊓ f t

/-- Putative sign operator on a single bucket. Only required to work on its
pure slices (elements supported, modulo preceding buckets, on labels of
constant sign). -/
def Acts (b : B) (d : L → Bool) (g : Mor T T) : Prop :=
  ∀ (c : Bool) {x}, x ∈ f (slice p b d c) → g x - (if c then -x else x) ∈ f (pre p b)

/-- Projection extracting a representative mod preceding bucket. -/
structure Piece (b : B) (q : Mor T T) : Prop where
  error {x} : x ∈ f (upto p b) → x - q x ∈ f (pre p b)
  kill {x} : x ∈ f (pre p b) → q x = 0

structure Splits (q : B → Mor T T) : Prop where
  piece (b) : Piece p f b (q b)
  orth {a b} : a ≠ b → ∀ x, q a (q b x) = 0

variable {p f} {b : B} {q : Mor T T}

lemma Piece.mem_iff (h : Piece p f b q) (w : Window p f) {x} (hx : x ∈ f (upto p b))
    {s} (hs : pre p b ⊆ s) :
    q x ∈ f s ↔ x ∈ f s := by
  have he := w.mono hs (h.error hx)
  exact ⟨fun h => by simpa using (f s).add_mem he h,
    fun h => by simpa using (f s).sub_mem h he⟩

lemma Piece.idem (h : Piece p f b q) {x} (hx : x ∈ f (upto p b)) : q (q x) = q x := by
  have := h.kill (h.error hx)
  rwa [Mor.map_sub, sub_eq_zero, eq_comm] at this

lemma Piece.slice (h : Piece p f b q) (w : Window p f) {d c x}
    (hx : x ∈ f (slice p b d c)) : q x ∈ f (slice p b d c) :=
  (h.mem_iff w (w.mono (slice_hi ..) hx) (slice_lo ..)).mpr hx

/-- Avoid this set when reading label `l`. -/
def blind (p : L → B) (f : Set L → Sb T) (q : B → Mor T T) (l : L) : Sb T :=
  (q (p l)).pull (f (upto p (p l) \ {l}))

lemma Splits.blind_of_ne {Q : B → Mor T T} (h : Splits p f Q) (w : Window p f)
    {d c x} (hx : x ∈ f (slice p b d c)) {l : L} (hne : d l ≠ c) : Q b x ∈ blind p f Q l := by
  rw [blind, Mor.mem_pull]
  by_cases hb : p l = b
  · subst b
    rw [(h.piece _).idem (w.mono (slice_hi ..) hx)]
    have sub : slice p (p l) d c ⊆ upto p (p l) \ {l} := by
      refine fun j hj => ⟨slice_hi _ _ _ _ hj, ?_⟩
      rintro rfl
      exact hj.elim (lt_irrefl _) (fun h => hne h.2)
    exact w.mono sub ((h.piece _).slice w hx)
  · rw [h.orth hb]; exact Sb.zero_mem _

lemma Splits.blind_inter {Q : B → Mor T T} (h : Splits p f Q) (w : Window p f)
    [LinearOrder L] (hp : Monotone p) (l : L) :
    f (Set.Iic l) ⊓ blind p f Q l = f (Set.Iio l) := by
  let s := upto p (p l) \ {l}
  have hs : pre p (p l) ⊆ s :=
    fun _ hj => ⟨pre_sub _ _ hj, by rintro rfl; exact (lt_irrefl _ hj)⟩
  have hi : Set.Iic l ⊆ upto p (p l) := fun _ h => hp h
  have he : Set.Iio l = Set.Iic l ∩ s := by
    ext; exact ⟨fun h => ⟨h.le,hp h.le,h.ne⟩,fun h => lt_of_le_of_ne h.1 h.2.2⟩
  rw [he, w.inter (p l) (s := Set.Iic l) (fun _ hj => (hp.reflect_lt hj).le) hi hs Set.sdiff_subset]
  ext x; rw [Sb.mem_inf, Sb.mem_inf]
  exact and_congr_right (fun hx => (h.piece _).mem_iff w (w.mono hi hx) hs)

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar

end

/-! # Choosing basis rows that vanish approximately -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
open scoped Ac
open Recording

variable {E : Ac.{0}} [Abel E] [Measured E] [Tensor E] [Flex E]

private lemma extend {X Y Z : E} (f : Mor X Y) (g : Mor X Z) (h : f.ker ≤ g.ker) :
    ∃ q, f ≫ₐ q = g := by
  obtain ⟨p,hp⟩ := f.factor_epic.exists_desc g (by simpa)
  obtain ⟨r,hr⟩ := Flex.retract _ f.range.incl_monic
  have hf : f ≫ₐ r = f.factor :=
    calc
      _ = (f.factor ≫ₐ f.range.incl) ≫ₐ r := by rw [Mor.factor_incl]
      _ = _ := by rw [Mor.seq_assoc, hr, Mor.seq_aid]
  exact ⟨r ≫ₐ p, by rw [← Mor.seq_assoc, hf, hp]⟩

private lemma project {X : E} (S : Sb X) :
    ∃ p : Mor X X, p.range ≤ S ∧ S ≤ (aid X - p).ker := by
  obtain ⟨r,hr⟩ := Flex.retract _ S.incl_monic
  refine ⟨r ≫ₐ S.incl, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    rw [Mor.seq_apply]; exact S.incl_mem _
  · rw [Mor.le_ker_iff, Mor.seq_sub, Mor.seq_aid, ← Mor.seq_assoc, hr, Mor.aid_seq, sub_self]

variable {T : E} {L : Type} [Finite L] [LinearOrder L] {P : Layers T L}

/-- Basis with row small on each prescribed avoid cut. -/
lemma avoid_basis (v : P.Valid) (K : L → Sb T) (cost : ∀ l, Sb (P.obj l))
    (lo : ∀ {k l}, k < l → (P.inc k).range ≤ K l)
    (fee : ∀ l, (P.inc l).pull (K l) ≤ (P.read l).pull (cost l)) :
    ∃ e : P.Basis, ∀ l, K l ≤ (e.row l).pull (cost l) := by
  obtain ⟨g⟩ := v.nonempty_basis_of_split Flex.retract
  choose p hr hp using fun l => project (cost l)
  choose q hq using fun l => extend (P.inc l ≫ₐ (K l).proj)
    (P.read l ≫ₐ (aid _ - p l)) (by
      rw [Mor.ker_seq, Sb.ker_proj, Mor.ker_seq]
      exact (fee l).trans ((P.read l).pull_mono (hp l)))
  have hk {k l} (h : k < l) : P.inc k ≫ₐ (K l).proj = 0 := by
    rw [← Mor.range_le_ker_iff, Sb.ker_proj]
    exact lo h
  obtain ⟨e,he⟩ := v.basis_of_rows (fun l => (K l).proj ≫ₐ q l + g.row l ≫ₐ p l)
    (fun l => by rw [Mor.seq_add, ← Mor.seq_assoc, hq, Mor.seq_sub,
      Mor.seq_aid, ← Mor.seq_assoc, Layers.Basis.row, g.diag, sub_add_cancel])
    (fun k l h => by rw [Mor.seq_add, ← Mor.seq_assoc, hk h, Mor.zero_seq,
      ← Mor.seq_assoc, Layers.Basis.row, g.tri h, Mor.zero_seq, zero_add])
  refine ⟨e, fun l x hx => ?_⟩
  simp [he, Sb.proj_eq_zero.mpr hx]
  exact hr l ⟨_,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar

end

/-! # Assembling signs up to small rank -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
open Recording
open scoped Ac

variable {E : Ac.{0}} [Abel E] {T : E} {L B : Type} [LinearOrder B]
  {p : L → B} {f : Set L → Sb T} {q : B → Mor T T}

private lemma local_error (r : Length E ℝ) (U V X Y W : Sb T)
    (h : U ≤ V) (hi : U = X ⊓ Y)
    (hx : X ≤ V ⊓ (U ⊔ W)) (hy : Y ≤ V ⊓ (U ⊔ W)) :
    r.sb (V ⊔ W) - r.sb (U ⊔ W) ≤ r.sb V + r.sb U - r.sb X - r.sb Y := by
  have e := r.modular X Y
  rw [← hi] at e
  have i := r.modular V (U ⊔ W)
  rw [← sup_assoc, sup_eq_left.mpr h] at i
  linarith [r.sb_mono (sup_le hx hy)]

variable [Fintype B]

/-- Projected pure slices span almost everything. -/
lemma Splits.codim (h : Splits p f q) (w : Window p f)
    (r : Length E ℝ) (W : Sb T) (d : L → Bool)
    (hw : ∀ b c, f (slice p b d c) ≤ (q b).pull W) :
    r T - r.sb W ≤ ∑ b, gap p (fun s => r.sb (f s)) d b := by
  have e := telescopes p (fun s => r.sb (f s ⊔ W))
  rw [w.hi, top_sup_eq, r.sb_top, w.lo, bot_sup_eq] at e
  rw [← e]
  refine Finset.sum_le_sum fun b _ => ?_
  have sub (c) : f (slice p b d c) ≤ f (upto p b) ⊓ (f (pre p b) ⊔ W) := by
    intro x hx
    have hu := w.mono (slice_hi ..) hx
    exact ⟨hu, _, (h.piece b).error hu, q b x, hw b c hx, sub_add_cancel ..⟩
  refine local_error r _ _ _ _ _ (w.mono (pre_sub ..)) ?_ (sub false) (sub true)
  rw [← w.inter b (slice_lo ..) (slice_hi ..) (slice_lo ..) (slice_hi ..), slice_inter]

def rotate (q g : B → Mor T T) : Mor T T :=
  ∑ b, q b ≫ₐ g b ≫ₐ q b

lemma Splits.rotate_slice (h : Splits p f q) (w : Window p f)
    {d : L → Bool} {g} (hg : ∀ b, Acts p f b d (g b))
    {b c x} (hx : x ∈ f (slice p b d c)) :
    rotate q g (q b x) = if c then -q b x else q b x := by
  rw [rotate, Mor.sum_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
  · have hi := (h.piece b).idem (w.mono (slice_hi ..) hx)
    rw [Mor.seq_apply, hi, Mor.seq_apply]
    have hs := (h.piece b).kill (hg b c ((h.piece b).slice w hx))
    rw [Mor.map_sub, sub_eq_zero] at hs
    rw [hs]
    cases c <;> simp [hi]
  · intro b' _ hb
    rw [Mor.seq_apply, h.orth hb, Mor.map_zero]

variable [LinearOrder L] [Fintype L] {P : Layers T L}

lemma Splits.error (h : Splits p f q) (w : Window p f)
    (r : Length E ℝ) (cost : ∀ l, Sb (P.obj l))
    (e : P.Basis) (he : ∀ l, blind p f q l ≤ (e.row l).pull (cost l))
    {d : L → Bool} {g} (hg : ∀ b, Acts p f b d (g b)) :
    r.rk (e.sign d - rotate q g) ≤
      (∑ b, gap p (fun s => r.sb (f s)) d b) + ∑ l, r.sb (cost l) := by
  let diff := (e.sign d - rotate q g) ≫ₐ e.iso.hom
  have hw (b c) : f (slice p b d c) ≤ (q b).pull (diff.pull (Sb.prodPi cost)) := by
    intro x hx
    rw [Mor.mem_pull, Mor.mem_pull]
    intro l
    rw [← Mor.seq_apply]
    unfold diff
    rw [Mor.seq_assoc, ← Layers.Basis.row, Mor.seq_apply, Mor.sub_apply,
      h.rotate_slice w hg hx, Mor.map_sub, Layers.Basis.row_sign]
    by_cases hs : d l = c
    · rw [hs]
      cases c <;> simp
    · have hx' : e.row l (q b x) ∈ cost l := he l (h.blind_of_ne w hx hs)
      refine Sb.sub_mem _ ?_ ?_
      · split
        · exact Sb.neg_mem _ hx'
        · exact hx'
      · split
        · rw [Mor.map_neg]; exact Sb.neg_mem _ hx'
        · exact hx'
  have hc := h.codim w r _ d hw
  rw [r.sb_pull] at hc
  have hm : r.sb (Sb.prodPi cost ⊓ diff.range) ≤ ∑ l, r.sb (cost l) := by
    rw [← r.sb_prodPi]; exact r.sb_mono inf_le_left
  rw [← r.rk_seq_monic _ e.iso.hom_isIso.monic]
  change r.rk diff ≤ _
  linarith only [hc, hm, r.ker_add_rk diff]

/-- A good flag for reading the Layers. -/
structure Settled (p : L → B) (f : Set L → Sb T) (P : Layers T L)
    (r : Length E ℝ) (H : Set (L → Bool)) (ρ cost : ℝ) : Prop where
  window : Window p f
  valid : P.Valid
  within (l) : P.span (Set.Iic l) ≤ f (Set.Iic l)
  strip : ∑ l, r.sb (P.cut l (f (Set.Iio l))) ≤ cost * r T
  thin : ∀ d ∈ H, ∑ b, gap p (fun s => r.sb (f s)) d b ≤ ρ * r T

lemma Settled.furnish [Tensor E] [Measured E] [Flex E]
    {r : Length E ℝ} {H} {ρ cost} (h : Settled p f P r H ρ cost) (hp : Monotone p)
    (hq : Splits p f q) :
    ∃ e : P.Basis, ∀ d ∈ H, ∀ g, (∀ b, Acts p f b d (g b)) →
      r.rk (e.sign d - rotate q g) ≤ (ρ + cost) * r T := by
  have lo (l) : (P.inc l).range ≤ f (Set.Iic l) :=
    (P.span_le ..).mp (h.within l) l le_rfl
  have hk {k l} (hlt : k < l) : (P.inc k).range ≤ blind p f q l := by
    refine (lo k).trans ((h.window.mono (Set.Iic_subset_Iio.mpr hlt)).trans ?_)
    rw [← hq.blind_inter h.window hp]
    exact inf_le_right
  have fee (l) :
      (P.inc l).pull (blind p f q l) ≤ (P.read l).pull (P.cut l (f (Set.Iio l))) := by
    intro x hx
    rw [Mor.mem_pull, Layers.cut]
    refine ⟨x, ?_, rfl⟩
    have ha : P.inc l x ∈ f (Set.Iio l) := by
      rw [← hq.blind_inter h.window hp]
      exact ⟨lo l ⟨_,rfl⟩, hx⟩
    exact ⟨_,ha,0,Sb.zero_mem _,add_zero _⟩
  obtain ⟨e,he⟩ := avoid_basis h.valid _ _ hk fee
  refine ⟨e,fun d hd g hg => ?_⟩
  rw [add_mul]
  exact (hq.error h.window r _ e he hg).trans (add_le_add (h.thin d hd) h.strip)

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Polar
