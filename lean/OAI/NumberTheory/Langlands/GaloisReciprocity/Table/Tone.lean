module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.InTune
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Draft

/-!
# Uniformity by extremal atom mass
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open _root_.Topology
open Filter hiding map_top map_bot map_inf map_sup

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R} {W : Campus t}

namespace Song

def values (s : Song Q) (W : Campus t) (d : s.A) : Set ℝ :=
  {p | ∃ (a : Tour W) (x : Label a.S s.A), a.Track s x ∧ rk (x.atom d) = p}

lemma compact_values (s : Song Q) (W : Campus t) (d : s.A) :
    IsCompact (s.values W d) := by
  have b : s.values W d ⊆ Set.Icc 0 1 := by
    rintro _ ⟨a,x,_,rfl⟩
    exact ⟨rk_nonneg _,(rk_mono le_top).trans_eq Shard.rk_top⟩
  refine isCompact_Icc.of_isClosed_subset ?_ b
  refine isClosed_of_closure_subset fun p h => ?_
  have pick (n) : ∃ D : W.Kiosk, ∃ z : Draft s D,
      z.Fits n ∧ rk (z.cut {d}) ∈ Metric.ball p (tol n) := by
    obtain ⟨q,hq,a,x,t,rfl⟩ := mem_closure_iff.mp h
      (Metric.ball p (tol n)) Metric.isOpen_ball (Metric.mem_ball_self (tol_pos n))
    obtain ⟨z,e⟩ := Tour.reps s x
    have f := (e.atom d).eventually (Metric.isOpen_ball.mem_nhds hq)
    obtain ⟨i,l,g⟩ := ((t.fits e n).and f).exists
    exact ⟨_,z i,l,g⟩

  choose D z f g using pick
  let a : Tour W := ⟨D⟩
  obtain ⟨x,t,e⟩ := a.decode z f
  refine ⟨a,x,t,tendsto_nhds_unique (e.atom d) ?_⟩
  rw [Metric.tendsto_nhds]
  exact fun ε h => (tol_tendsto.eventually (gt_mem_nhds h)).mono
    fun i k => lt_trans (Metric.mem_ball.mp (g i)) k

/-- Mass spectrum. -/
def tones (s : Song Q) (W : Campus t) : Set ℝ := ⋃ d, s.values W d

lemma compact_tones (s : Song Q) (W : Campus t) : IsCompact (s.tones W) :=
  isCompact_iUnion (s.compact_values W)

end Song

namespace Tour

variable {s : Song Q} {a : Tour W} {x y : Label a.S s.A}

lemma Track.tone (h : a.Track s x) (d) : rk (x.atom d) ∈ s.tones W :=
  Set.mem_iUnion.mpr ⟨d,a,x,h,rfl⟩

lemma Track.adjust (h : a.Track s x) (w : W.World) {v}
    (f : a.Flat v) (sp : x.Splits v) (d) :
    ∃ p ∈ s.tones W, rk (v ⊓ x.atom d) = rk v * p := by
  by_cases z : v = ⊥
  · refine ⟨_,h.tone d,?_⟩
    rw [z,bot_inf_eq,rk_bot,zero_mul]
  obtain ⟨b,y,t,e⟩ := h.restrict w z f sp
  exact ⟨_,t.tone d,e d⟩

lemma cut_sum {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
    {v w : L} (c : IsCompl v w) {e : Event L} (hv : e.Splits v) (hw : e.Splits w) :
    rk e.yes = rk (v ⊓ e.yes) + rk (w ⊓ e.yes) := by
  have u := rk_sup_add_rk_inf (v ⊓ e.yes) (w ⊓ e.yes)
  rwa [← hv.distrib hw,c.sup_eq_top,top_inf_eq,inf_inf_inf_comm,c.inf_eq_bot,bot_inf_eq,
    rk_bot,add_zero] at u

lemma cut_atom {v w} (c : IsCompl v w) (hv : x.Splits v) (hw : x.Splits w) (d) :
    rk (x.atom d) = rk (v ⊓ x.atom d) + rk (w ⊓ x.atom d) :=
  cut_sum c (hv {d}) (hw {d})

lemma Best.extrema [Finite R] {m : a.Session} (h : a.Best m)
    (g : s.Sharp W) (hx : a.Track s x) (hy : a.Track s y) (k : a.Mixed x y)
    (d e) (n : 0 < rk (x.atom d ⊓ y.atom e))
    (lo : IsLeast (s.tones W) (rk (x.atom d))) (hi : IsGreatest (s.tones W) (rk (y.atom e))) :
    rk (y.atom e) ≤ rk (x.atom d) := by
  obtain ⟨v,w,c,_,f,u,z,p,q,k,l⟩ := h.sync g hx hy k d e
  obtain ⟨U,aU,r⟩ := hx.adjust g.world f z d
  obtain ⟨V,aV,t⟩ := hy.adjust g.world f q e
  have small : rk w < 1 := by
    have u := rk_sup_add_rk_inf v w
    rw [c.sup_eq_top,c.inf_eq_bot,Shard.rk_top,rk_bot,add_zero] at u
    have vn : 0 < rk v := n.trans_le (by rw [← k]; exact rk_mono inf_le_left)
    linarith only [u,vn]
  by_contra! ne
  have b := mul_lt_mul_of_pos_right small (sub_pos.mpr ne)
  rw [one_mul] at b
  have bad := (mul_le_mul_of_nonneg_left (sub_le_sub (hi.2 aV) (lo.2 aU)) (rk_nonneg w)).trans_lt b
  rw [cut_atom c p q,cut_atom c u z,l,k,t,r,add_sub_add_left_eq_sub,mul_sub] at bad
  exact lt_irrefl _ bad

end Tour

namespace Song.Sharp

variable {s : Song Q} (g : s.Sharp W)

include g

lemma tones : (s.tones W).Nonempty := by
  obtain ⟨a,x,h⟩ := g.plays
  obtain ⟨d⟩ := g.nonempty
  exact ⟨_,h.tone d⟩

lemma mono [Finite R] {p q} (lo : IsLeast (s.tones W) p)
    (hi : IsGreatest (s.tones W) q) : q ≤ p := by
  obtain ⟨d,a,x,hx,rfl⟩ := Set.mem_iUnion.mp lo.1
  obtain ⟨e,b,y,hy,rfl⟩ := Set.mem_iUnion.mp hi.1
  obtain ⟨c,⟨j⟩⟩ := Tour.jam g.world a b
  rw [← j.r.rank_atom y, ← j.l.rank_atom x]
  refine j.best.extrema g (j.l.receive hx) (j.r.receive hy) (j.mixed x y) d e ?_ ?_ ?_

  · rw [Label.push_atom,Label.push_atom,j.prod]
    exact mul_pos (Tour.rank_pos (g.atom hx d)) (Tour.rank_pos (g.atom hy e))
  · rwa [j.l.rank_atom]
  · rwa [j.r.rank_atom]

lemma uniform [Finite R] : (s.tones W).Subsingleton := by
  have c := s.compact_tones W
  have lo := c.isLeast_sInf g.tones
  have hi := c.isGreatest_sSup g.tones
  have b := g.mono lo hi
  exact fun _ p _ q => le_antisymm ((hi.2 p).trans (b.trans (lo.2 q)))
    ((hi.2 q).trans (b.trans (lo.2 p)))

end Song.Sharp

namespace Pair

variable {L M A : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M] {p : Pair L M} {x : Label L A}

/-- The two atom readings are independent if they commute and conditional
letter masses on every compatible horizontal event agree with nominal masses. -/
lemma Optimal.iid (k : p.Optimal) (top : rk (⊤ : L) = 1)
    (d : p.Diagonal x)
    (uniform : ∀ v, p.Flat v → x.Splits v → ∀ b, rk (v ⊓ x.atom b) = rk v * rk (x.atom b))
    (b c) :
    rk (p.lo (x.atom b) ⊓ p.hi (x.atom c)) = rk (x.atom b) * rk (x.atom c) := by
  let s := rk (x.atom b)
  have g (y) : rk (p.lo (x.atom b) ⊓ p.hi y) ≤ s * rk y := by
    obtain ⟨f,w⟩ := k.big (x.atom b) s
    refine sub_nonpos.mp ((w y).trans ?_)
    rw [gain,f.inter,inf_comm,uniform _ f (k.big_splits (d.atom b) s)]
    exact sub_nonpos.mpr (mul_comm ..).le
  refine le_antisymm (g _) ?_
  let z := x.cell {c}ᶜ
  have cm : IsCompl (x.atom c) z := (x.ev {c}).both
  have u := rk_sup_add_rk_inf (x.atom c) z
  rw [cm.sup_eq_top,cm.inf_eq_bot,top,rk_bot,add_zero] at u
  have sp : p.lo (x.atom b) ⊓ p.hi (x.atom c) ⊔ p.lo (x.atom b) ⊓ p.hi z = p.lo (x.atom b) :=
    d.atom b {c}
  have e := rk_sup_add_rk_inf (p.lo (x.atom b) ⊓ p.hi (x.atom c)) (p.lo (x.atom b) ⊓ p.hi z)
  rw [sp,inf_inf_inf_comm,← map_inf p.hi,cm.inf_eq_bot,map_bot,
    inf_bot_eq,rk_bot,add_zero,rank_lo] at e
  have t := congrArg (s * ·) u

  rw [mul_add,mul_one] at t
  unfold s at *
  linarith only [g z,e,t]

end Pair

lemma Tour.Best.iid [Finite R] {a : Tour W} {m : a.Session} (h : a.Best m)
    {s : Song Q} (g : s.Sharp W) {x : Label a.S s.A} (hx : a.Track s x)
    (d e) :
    rk ((a.pair m).lo (x.atom d) ⊓ (a.pair m).hi (x.atom e)) =
      rk (x.atom d) * rk (x.atom e) := by
  refine h.optimal.iid Shard.rk_top (hx.diagonal m) (fun v f z b => ?_) d e
  obtain ⟨p,t,l⟩ := hx.adjust g.world (h.flat f) z b
  rwa [g.uniform t (hx.tone b)] at l

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
