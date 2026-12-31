module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Price

import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Pad
import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Many
import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Compare
import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Hahn
import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Unique

/-!
# Price extension

We impose bounds at once with Hahn on the top tile (terms from smaller tiles
can be padded with zero). Admissible upper bounds locally come from a tropical
comparison up to a principal with the difference of two images of bundles, thus
diffuse thanks to absolute continuity of sampling. Local price comparison shows
consistency.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open Trop

variable {k : Type} [Field k] {R : CommAlgCat.{0} k} {G : Type}

structure Charge (P : Patch R) where
  val : P.Tile → ℝ
  split {s l r} : Split s l r → val s = val l + val r
  ac (ε : ℝ) : 0 < ε → ∃ δ, 0 < δ ∧ ∀ s, P.mass s ≤ δ → val s ≤ ε

namespace Charge

variable {P : Patch R} (f g : Charge P)

lemma bot : f.val ⊥ = 0 := by
  simpa using f.split ⟨disjoint_bot_left,sup_idem _⟩

def add : Charge P where
  val t := f.val t + g.val t
  split d := by rw [f.split d,g.split d,add_add_add_comm]
  ac ε he := by
    obtain ⟨a,ha,h⟩ := f.ac _ (half_pos he)
    obtain ⟨b,hb,i⟩ := g.ac _ (half_pos he)
    exact ⟨a ⊓ b,lt_min ha hb, fun s hs =>
      (add_le_add (h s (hs.trans inf_le_left)) (i s (hs.trans inf_le_right))).trans
        (add_halves ε).le⟩

def cut (s : P.Tile) : Charge P where
  val t := f.val (t ⊓ s)
  split d := f.split (d.inter s)
  ac ε he := by
    obtain ⟨_,ha,h⟩ := f.ac ε he
    exact ⟨_,ha,fun _ hs => h _ ((P.mono inf_le_left).trans hs)⟩

end Charge

namespace Lab

variable (L : Lab R G) (m : L.Sample) (A : Atlas R m.P) {s : m.P.Tile}

def charge (D : Trop k R) : Charge m.P where
  val s := L.price m s D
  split d := L.price_split m d D
  ac ε he := by
    obtain ⟨_,ha,h⟩ := m.ac (L.valid D) ε he
    exact ⟨_,ha, fun s hs => (le_abs_self _).trans (h s hs)⟩

def Base (D : Trop k (A.F s)) (b : ℝ) : Prop :=
  ∃ (X Y : System k R) (_ : X.Bundle) (_ : Y.Bundle) (v : (↑(A.F s))ˣ),
    prin k v + D ≤ A.sendT s (Y.term - X.term) ∧ L.price m s (Y.term - X.term) = b

def Local (D : Trop k (A.F s)) (f : Charge m.P) : Prop :=
  ∀ x ∈ s, ∃ u : m.P.Tile, x ∈ u ∧ ∀ t (h : t ≤ s), t ≤ u →
    L.Base m A (A.resT h D) (f.val t)

def Quote (D : Trop k (A.F s)) (b : ℝ) : Prop :=
  ∃ f, L.Local m A D f ∧ f.val s = b

variable {L m A} {D E : Trop k (A.F s)} {b c : ℝ}

lemma Base.add (h : L.Base m A D b) (i : L.Base m A E c) :
    L.Base m A (D+E) (b+c) := by
  obtain ⟨_,_,hx,hy,v,h,rfl⟩ := h
  obtain ⟨_,_,hx',hy',w,i,rfl⟩ := i
  refine ⟨_,_,hx.mul hx',hy.mul hy',v*w,?_⟩
  rw [System.term_mul,System.term_mul,add_sub_add_comm,map_add,map_add,
    prin_mul,add_add_add_comm]
  exact ⟨add_le_add h i,rfl⟩

lemma Quote.add (h : L.Quote m A D b) (i : L.Quote m A E c) :
    L.Quote m A (D+E) (b+c) := by
  obtain ⟨f,h,rfl⟩ := h
  obtain ⟨g,i,rfl⟩ := i
  refine ⟨f.add g,fun x hx => ?_,rfl⟩
  obtain ⟨u,xu,hu⟩ := h x hx
  obtain ⟨v,xv,hv⟩ := i x hx
  refine ⟨u ⊓ v,⟨xu,xv⟩,fun t h p => ?_⟩
  rw [map_add]
  exact (hu t h (p.trans inf_le_left)).add (hv t h (p.trans inf_le_right))

lemma Quote.pos (h : L.Quote m A (0 : Trop k (A.F s)) b) : 0 ≤ b := by
  obtain ⟨f,h,rfl⟩ := h
  apply tile_induction (s := s) (fun t _ => 0 ≤ f.val t)
  · exact f.bot.ge
  · intro _ _ _ _ d hl hr
    rw [f.split d]; exact add_nonneg hl hr
  · intro x hx
    obtain ⟨u,xu,hu⟩ := h x hx
    refine ⟨u,xu,fun t h p => ?_⟩
    obtain ⟨_,_,hx,hy,_,hle,e⟩ := hu t h p
    rw [map_zero,add_zero,map_sub,le_sub_iff_add_le] at hle
    rw [← e,map_sub]
    exact sub_nonneg.mpr (L.price_compare m A hx hy hle)

lemma Base.quote (h : L.Base m A D b) : L.Quote m A D b := by
  obtain ⟨X,Y,hx,hy,v,h,rfl⟩ := h
  refine ⟨L.charge m (Y.term-X.term),fun _ p =>
    ⟨s,p,fun t g _ => ?_⟩,rfl⟩
  have hm := Trop.map_mono (A.res g).hom h
  change _ ≤ A.resT g _ at hm
  rw [A.resT_send,map_add,Trop.map_prin] at hm
  exact ⟨X,Y,hx,hy,_,hm,rfl⟩

lemma quote_free {v : (↑(A.F s))ˣ} (h : prin k v + D ≤ 0) :
    L.Quote m A D 0 :=
  Base.quote ⟨1,1,.one,.one,v,by simpa,by simp⟩

lemma Quote.zero : L.Quote m A (0 : Trop k (A.F s)) 0 :=
  quote_free (v := 1) (by simp)

lemma Quote.glue {l r} (d : Split s l r)
    (hl : L.Quote m A (A.resT d.left D) b)
    (hr : L.Quote m A (A.resT d.right D) c) : L.Quote m A D (b+c) := by
  obtain ⟨f,hl,rfl⟩ := hl
  obtain ⟨g,hr,rfl⟩ := hr
  refine ⟨(f.cut l).add (g.cut r),?_,?_⟩
  · intro x hx
    rw [← d.sup] at hx
    rcases hx with hx|hx
    · obtain ⟨u,xu,hu⟩ := hl x hx
      refine ⟨l ⊓ u,⟨hx,xu⟩, fun t h p => ?_⟩
      have tl := p.trans inf_le_left
      change L.Base _ _ _ (f.val (t ⊓ l) + g.val (t ⊓ r))
      rw [inf_of_le_left tl, (d.disjoint.mono_left tl).eq_bot, g.bot, add_zero,
        ← A.resT_resT d.left tl]
      exact hu _ _ (p.trans inf_le_right)
    · obtain ⟨u,xu,hu⟩ := hr x hx
      refine ⟨r ⊓ u,⟨hx,xu⟩, fun t h p => ?_⟩
      have tr := p.trans inf_le_left
      change L.Base _ _ _ (f.val (t ⊓ l) + g.val (t ⊓ r))
      rw [inf_of_le_left tr, (d.disjoint.symm.mono_left tr).eq_bot, f.bot, zero_add,
        ← A.resT_resT d.right tr]
      exact hu _ _ (p.trans inf_le_right)
  · change f.val (s ⊓ l) + g.val (s ⊓ r) = _
    rw [inf_of_le_right d.left,inf_of_le_right d.right]

lemma Quote.pad (h : L.Quote m A D b) : L.Quote m A (A.padT s D) b := by
  rw [← add_zero b]
  apply Quote.glue (split_pair s)
  · rw [A.pad_here]; exact h
  · rw [A.pad_compl]; exact .zero

lemma Local.quote_res {f} (h : L.Local m A D f) {t} (g : t ≤ s) :
    L.Quote m A (A.resT g D) (f.val t) := by
  refine ⟨f,fun x hx => ?_,rfl⟩
  obtain ⟨u,xu,hu⟩ := h x (g hx)
  refine ⟨u,xu,fun _ _ p => ?_⟩
  rw [A.resT_resT]; exact hu _ _ p

lemma total [Uncountable k] (D : Trop k (A.F s)) : ∃ b, L.Quote m A D b := by
  rw [← A.resT_id D]
  apply tile_induction (s := s) (fun t h => ∃ b, L.Quote m A (A.resT h D) b)
  · exact ⟨_,L.charge m 0,fun _ hx => hx.elim,rfl⟩
  · rintro _ _ _ h d ⟨b,hl⟩ ⟨c,hr⟩
    refine ⟨b+c,Quote.glue d ?_ ?_⟩ <;> rwa [A.resT_resT]
  · intro x hx
    obtain ⟨C,_,hc⟩ := cover_sys (A.many s) D
    obtain ⟨u,xu,hu⟩ := A.buffer L.many C x hx
    refine ⟨u,xu,fun t g p => ?_⟩
    obtain ⟨v,Z,hz,h⟩ := hu t g p
    have ht := System.term_mono h
    rw [System.term_mul,System.term_single,System.term_map,System.term_map] at ht
    refine ⟨_, Base.quote ⟨1,Z,.one,hz,v,?_,rfl⟩⟩
    rw [System.term_one,sub_zero]
    exact (add_le_add le_rfl (Trop.map_mono _ hc)).trans ht

variable (L m A)

public lemma extend [Uncountable k] :
    ∃ T : TilePrices A, ∀ s D, T.val s (A.sendT s D) = L.price m s D := by
  obtain ⟨f,hf⟩ := hahn (L.Quote m A (s := ⊤)) Quote.zero
    (fun h => Quote.add h) (fun h => h.pos) total
  let g s := f.comp (A.padT s)
  have hg {s D b} (h : L.Quote m A D b) : g s D ≤ b := hf _ _ h.pad
  have hg' {s D b} (h : L.Quote m A D b) (h' : L.Quote m A (-D) (-b)) :
      g s D = b := (hg h).antisymm (by simpa using hg h')
  let p (s) : Price k (A.F s) := {
    toLinearMap := (g s).toRatLinearMap
    nonneg' := by
      intro D h
      change 0 ≤ g s D
      rw [← neg_nonpos,← map_neg]
      exact hg (quote_free (v := 1) (by simpa))
    prin_eq' u := hg' (quote_free (v := u⁻¹) (by rw [prin_inv,neg_add_cancel]))
      (by rw [neg_zero]; exact quote_free (v := u) (by simp)) }
  have hp (s) (D) : p s (A.sendT s D) = L.price m s D := by
    apply L.many.unique ((p s).comap (A.inc s).hom) (L.price m s) _ D
    intro u
    rw [← System.term_pencil]
    apply hg'
    · exact Base.quote ⟨_,_,.one,.unit u,1,by simp,by simp⟩
    · exact Base.quote ⟨_,_,.unit u,.one,1,by simp,by simp⟩
  refine ⟨⟨p,?_,?_⟩,hp⟩
  · intro s l r d D
    change f (A.padT s D) = _
    rw [A.pad_split d,map_add]
    rfl
  · intro s D ε he
    obtain ⟨_,q,hq,-⟩ := total (L := L) D
    obtain ⟨_,hd,h⟩ := q.ac ε he
    exact ⟨_,hd,fun t g ht => (hg (hq.quote_res g)).trans (h _ ht)⟩

end Lab

variable (k) in
/-- Availability of coherent tile prices extending sampled measurements. -/
public theorem havePrices [Uncountable k] : HavePrices k where
  exists_measurement L := by
    obtain ⟨m⟩ := L.S.exists_sample L.rt
    obtain ⟨A⟩ := exists_atlas _ m.P
    obtain ⟨T,h⟩ := L.extend m A
    exact ⟨⟨m,A,T,h⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
