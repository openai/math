module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Squeeze
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact
import OAI.NumberTheory.Langlands.GaloisReciprocity.BoxScaling.Packing

/-!
# Specialization bites; the generic squeeze
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R}

namespace Excess

open Arith

private lemma zero_limit {α : Type} (f : α → ℝ) (hf : ∀ i, 0 ≤ f i)
    (h : ∀ ε > 0, ∃ C, ∀ t : Finset α, ∑ i ∈ t, (f i - ε) ≤ C) :
    Tendsto f cofinite (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr (fun ε pos => ?_)
  obtain ⟨C,hC⟩ := h (ε/2) (by positivity)
  change {i | dist (f i) 0 < ε}ᶜ.Finite
  by_contra hi
  obtain ⟨n,hn⟩ := exists_nat_gt (C / (ε/2))
  obtain ⟨t,st,card⟩ := Set.Infinite.exists_subset_card_eq hi n
  refine (div_lt_iff₀ (show 0 < ε/2 by positivity) |>.mp hn).not_ge ?_
  calc
    _ = ∑ _ ∈ t, ε/2 := by simp [card]
    _ ≤ ∑ i ∈ t, (f i - ε/2) := by
      refine Finset.sum_le_sum fun i mem => ?_
      have hh : ¬ dist (f i) 0 < ε := st mem
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hf i)] at hh
      linarith
    _ ≤ C := hC t

variable (h : P.Valid)
include h

lemma cofinite_one [IsDense R] [Arith.Excess R] (A B : R.Bundle) (f : Mor A.obj B.obj)
    (x : A.Cut) (y : B.Cut) :
    Tendsto (fun p => (P.spec p).excessMap 0 1 A B f x y) cofinite (𝓝 0) := by
  let : ∀ p, (P.spec p).Good := fun _ => h.spec trivial
  apply zero_limit _ (fun _ => Specialization.excessMap_nonneg ..)
  intro ε pos
  obtain ⟨C,hC⟩ := sum_excessMap_compact (K := {(x,y)}) f isCompact_singleton pos
  refine ⟨C, fun t => ?_⟩
  specialize hC (v := P.place) (fun _ _ ne => h.coprime trivial trivial ne) P.spec t
    (fun _ => 0) (fun _ => 1) (fun _ => x) (fun _ => y) (fun _ _ => rfl)
  have w (p) : (P.place p).weight = 1 := h.weight trivial
  simpa [w,width] using hC

lemma wt_sp (A : R.Bundle) (p a b) (x : A.Cut) :
    wt (P.sp p a b A x) = width a b * wt x := by
  let : (P.spec p).Good := h.spec trivial
  change R.deg ((P.spec p).sp a b A x).obj = _
  rw [(P.spec p).deg_sp, h.weight trivial, one_mul]
  rfl

lemma bite_sp (A B : R.Bundle) (f : Mor A.obj B.obj) (p a b) (x : A.Cut) (y : B.Cut) :
    bite (((P.reduce p a b).map f).push (P.sp p a b A x)) (P.sp p a b B y) =
      width a b * bite ((A.map B f).push x) y - (P.spec p).excessMap a b A B f x y := by
  let : (P.spec p).Good := h.spec trivial
  have e : (P.spec p).excessMap a b A B f x y =
      width a b * wt ((A.map B f).push x ⊔ y) -
      wt (((P.reduce p a b).map f).push (P.sp p a b A x) ⊔ P.sp p a b B y) := by
    rw [(P.spec p).excessMap_eq, Place.len, h.weight trivial, div_one]
    rfl
  rw [e, bite_eq, bite_eq, wt_sp h]
  ring

lemma bite_one (A B : R.Bundle) (f : Mor A.obj B.obj) (p) (y : B.Cut) :
    bite ((P.reduce p 0 1).map f).range (P.sp p 0 1 B y) =
      bite (A.map B f).range y - (P.spec p).excessMap 0 1 A B f ⊤ y := by
  let : (P.spec p).Good := h.spec trivial
  have e : P.sp p 0 1 A ⊤ = ⊤ := (P.spec p).sp_top ..
  simpa [width,e] using bite_sp h A B f p 0 1 ⊤ y

lemma bite_relative (A B U : R.Bundle) (m : Mor A.obj B.obj) (i : Mor U.obj B.obj)
    (p) (y : B.Cut) :
    bite ((P.reduce p 0 1).map m).range (P.sp p 0 1 B y ⊔ ((P.reduce p 0 1).map i).range) ≤
      bite (A.map B m).range (y ⊔ (U.map B i).range) +
        (P.spec p).excessMap 0 1 U B i ⊤ y := by
  let : (P.spec p).Good := h.spec trivial
  apply le_trans ((tidy_deg _).bite_triangle _ (P.sp p 0 1 B (y ⊔ (U.map B i).range)) _)
  apply add_le_add
  · rw [bite_one h]
    exact sub_le_self _ ((P.spec p).excessMap_nonneg ..)
  · have le : P.sp p 0 1 B y ⊔ ((P.reduce p 0 1).map i).range ≤
        P.sp p 0 1 B (y ⊔ (U.map B i).range) := by
      refine sup_le ((P.spec p).sp_mono _ _ _ le_sup_left) ?_
      have top : P.sp p 0 1 U ⊤ = ⊤ := (P.spec p).sp_top ..
      rw [← Mor.push_top, ← top]
      exact (P.spec p).push_sp_le _ _ _ _ _ (by rw [Mor.push_top]; exact le_sup_right)
    rw [bite_eq,sup_eq_left.mpr le,wt_sp h]
    have e := bite_one h U B i p y
    rw [bite_eq, bite_eq, wt_sp h, sup_comm, sup_comm (U.map B i).range] at e
    rw [show width 0 1 = 1 by simp [width]] at e ⊢
    linarith

lemma lift [IsDense R] [Arith.Excess R] (A B U C D : R.Bundle)
    (m : Mor A.obj B.obj) (i : Mor U.obj B.obj)
    (j : Mor C.obj D.obj) (k : Mor D.obj B.obj) (y : B.Cut)
    (r : Nat.Primes → ℝ) (lim : Tendsto r cofinite (𝓝 0))
    (cmp : ∀ p, bite (((P.reduce p 0 1).map k).push ((P.reduce p 0 1).map j).range)
        (P.sp p 0 1 B y) ≤
      r p + bite ((P.reduce p 0 1).map m).range
        (P.sp p 0 1 B y ⊔ ((P.reduce p 0 1).map i).range)) :
    bite ((D.map B k).push (C.map D j).range) y ≤
      bite (A.map B m).range (y ⊔ (U.map B i).range) := by
  rw [←Mor.range_seq, ← Bundle.map_seq]
  conv_lhs => rw [← sub_zero (bite _ _)]
  conv_rhs => rw [← add_zero (bite _ _), ← zero_add (_ + _)]
  refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.sub
    (cofinite_one h C B (j ≫ₐ k) ⊤ y)) (lim.add
    (tendsto_const_nhds.add (cofinite_one h U B i ⊤ y))) ?_
  intro p
  rw [←bite_one h, AF.map_seq, Mor.range_seq]
  exact (cmp p).trans (add_le_add le_rfl (bite_relative h A B U m i p y))

end Excess

lemma AgeCanvas.toll_limit {t : Terrain} {L} (I J : AgeCanvas t L) :
    Tendsto (fun p => I.toll J p) cofinite (𝓝 0) := by
  have h := ((I.tendsto_margin_prime.const_mul (2:ℝ)).add J.tendsto_margin_prime).mul_const I.band.len
  rw [mul_zero, add_zero, zero_mul] at h
  exact h

namespace Paint.Active

variable {t : Terrain} {σ : Roster} {L : ℝ} {T : ETape P L} {g : Paint σ t T}
variable (h : g.Active) [AgeReach P] [Arith.Excess R] (I : AgeCanvas t L)
variable {x y z : ℝ}

include h

lemma face_lower (q : Chime σ.V) (hx : 0 < x) (hy : 0 < y) (sum : x+y = z) (w) :
    q.delta (g.face (I.frame x) w) ≤
      q.rel (g.face (I.frame z) w) ((g.faceRes (I.frame z) (I.frame y) w).app _).range := by
  let := h.dense
  let X := I.frame x
  let Y := I.frame y
  let Z := I.frame z
  have xz : X ≤ Z := I.mono hx (by linarith)
  have yz : Y ≤ Z := I.mono hy (by linarith)
  let M := T.array q.src
  let N := T.array q.dst
  have H : Fit N := h.fit q.dst
  let m (A : t.Frame L) := (T.S A w).objArrayMat q.mat
  let r p := M.mult * I.toll I p * (1:ℝ)^2
  have lim : Tendsto r cofinite (𝓝 0) := by
    simpa [r] using (I.toll_limit I).const_mul M.mult
  let u v : (N.S Z v).Cut := g.gen Z v q.y
  rw [Chime.delta, ←(h.face_enters xz w).chord q.chord,
    ←bite_gc, q.range, Chime.rel, q.range]
  refine Excess.lift H.places (M.S Z w) (N.S Z w) (N.S Y w) (M.S X w) (N.S X w)
    (m Z) (N.res Z Y w) (m X) (N.res Z X w) (u w) r lim ?_
  intro p
  have flow (j) : (H.flow j Z).Carries u := h.toWarm.term_flow h.fit Z q.y j
  refine Squeeze.squeeze T h.fit I I hx hy sum zero_le_one p q.mat
    (fun v => P.sp p 0 1 _ (u v)) (fun v => N.resR p Z Y v 0 1)
    (fun le => H.sp_le (flow p) p 0 1 le)
    ?_ ?_ w
  · intro j ne _ _ le
    exact H.away_sp ne (flow j) 0 1 le
  · intro j v v' le
    rcases H.cases with k|k
    · exact k.res_radSR p j yz le 0 1
    · exact (k.slotR p 0 1 Y v').onlyFrom

end Paint.Active

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
# Age-duration densities
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Paint
open ArithmeticIntersections Filter Topology BoxScaling

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {T : ETape P L}
variable {t : Terrain} {σ : Roster} {A B : t.Frame L}
variable {p : t.good} {a b c d w : ℝ} {i j : ℤ}

variable [AgeReach P]
variable {g : Paint σ t T} {h : g.Active} {I J : AgeCanvas t L}

namespace Stair.Through

/-- Superadditivity removes the quadratic error for a linear lower bound. -/
lemma lower {x y z r : ℝ}
    {s : g.Stair p i j (I.frame z) (J.frame y)} (hs : s.Through h d)
    (hx : 0 < x) (hy : 0 < y) (sum : x+y = z) (hd : 0 < d) {q : Chime σ.Local}
    (lo : ∀ d', 0 < d' → r*d' ≤ g.beat q p i (I.frame x) w d') :
    r*d ≤ s.rise q w d := by
  apply lower_of_quad hd ((T.array q.src).mult * I.toll J p) r
  · exact fun _ _ h₁ h₂ le => hs.rise_add q w h₁.le h₂.le le
  · intro b hb le
    rw [add_comm]
    exact (lo b hb).trans (((hs.mono le).origin hb.le).lower hx hy sum hb.le q w)

end Stair.Through

namespace Active

private def freq (g : Paint σ t T) (I : AgeCanvas t L) (p : t.good)
    (w : ℝ) (q : Chime σ.Local) (i : ℤ) (x d : ℝ) :=
  g.beat q p i ((I.pitch p i).frame x) w d

variable (h)
include h

private lemma excess_cross {q : Chime σ.Local} {r x z C : ℝ}
    (hr : Lower (freq g I p w q) r)
    (h₁ : (I.pitch p i).margin p ≤ C) (h₂ : (I.pitch p j).margin p ≤ C)
    (hx : 0 < x) (hd : 0 < d) (le : x+C*d ≤ z) :
    excess (freq g I p w q) r i x d ≤ excess (freq g I p w q) r j z d := by
  have xz : x < z := (lt_add_of_pos_right x
    (mul_pos (((I.pitch p i).margin_pos p).trans_le h₁) hd)).trans_le le
  have co := I.crossing p j i hx xz hd.le
    (by rw [sub_zero]; nlinarith) (by rw [sub_zero]; nlinarith)
  have hs := h.cross co
  rw [sub_zero] at hs
  have b := hs.beat_le q w hd.le
  have c := hs.lower (sub_pos.mpr xz) hx (sub_add_cancel ..) hd (q := q) (w := w)
    (r := r * (z-x)) (fun D pos => hr j _ D (sub_pos.mpr xz) pos)
  unfold excess freq
  linarith only [b,c]

private lemma packs (q : Chime σ.Local) : Packs (freq g I p w q) where
  nonneg _ _ _ _ _ := g.beat_nonneg ..
  duration _ _ _ _ _ hx hy := h.beat_add _ _ _ _ _ hx.le hy.le
  high d ε hd pos := by
    have tend : Tendsto
        (fun i => (T.array q.src).mult * (I.pitch p i).toll (I.pitch p i) p * d^2)
        atTop (𝓝 0) := by
      have m := I.tendsto_margin p
      have h₁ := ((m.const_mul (2:ℝ)).add m).mul_const I.band.len
      simpa [AgeCanvas.toll,AgeCanvas.pitch_len] using
        (h₁.const_mul (T.array q.src).mult).mul_const (d^2)
    filter_upwards [tend.eventually (gt_mem_nhds pos)] with i hi
    intro a b ha hb
    have hs := h.stairs p i ((I.pitch p i).mono ha (le_add_of_nonneg_right hb.le)) d
    have b₁ := hs.beat_le q w hd.le
    have b₂ := (hs.origin hd.le).lower hb ha (add_comm ..) hd.le q w
    unfold freq
    linarith only [hi,b₁,b₂]
  cross _ hr i := by
    have hi := (I.pitch p i).margin_pos p
    refine ⟨_,hi,?_⟩
    filter_upwards [(I.tendsto_margin p).eventually (gt_mem_nhds hi)] with j hj
    exact fun _ _ _ ha hd le => ⟨h.excess_cross hr le_rfl hj.le ha hd le,
      h.excess_cross hr hj.le le_rfl ha hd le⟩

end Active

/-- If delta has density independent of a parameter, so does every term. -/
private lemma rate_aux {D C : Ac.{0}} [Abel C] [Calibrate C] {V : D → Type}
    {I : Type} (F : I → ℝ → Page V C) (den : I → ℝ → ℝ) (P : I → Prop)
    (h : ∀ q : Chime V, ∃ r, ∀ i, P i →
      Tendsto (fun x => q.delta (F i x) / den i x) (𝓝[>] 0) (𝓝 r))
    {a} (e : PPTerm V a) :
    ∃ r, ∀ i, P i →
      Tendsto (fun x => wt ((F i x).term e) / den i x) (𝓝[>] 0) (𝓝 r) := by
  let q₀ : Chime V := ⟨a,a,aid a,.bot⟩
  have t₀ (A : Page V C) : q₀.delta A = wt (A.term .top : Sb (A.base a)) := by
    change bite ((A.base.map (aid a)).push ⊤) ⊥ = _
    rw [A.base.map_aid, Mor.aid_push, bite, top_inf_eq, Calibrate.bot, sub_zero]
    rfl
  obtain ⟨q,r,k⟩ := chime_rank e
  obtain ⟨_,h₀⟩ := h q₀
  obtain ⟨_,hq⟩ := h q
  obtain ⟨_,hr⟩ := h r
  refine ⟨_,fun i hi => ((h₀ i hi).add ((hq i hi).sub (hr i hi))).congr' ?_⟩
  exact .of_forall fun x => by beta_reduce; rw [k, t₀, add_div, sub_div]

namespace Active

variable (h) (I) (p) (w)
include h

lemma sheet_rate {k} (e : PPTerm σ.Local k) :
    ∃ r : ℝ, ∀ (i : ℤ) (x d : ℝ), 0 < x → 0 < d →
      Tendsto (fun z => wt ((g.sheet p i ((I.pitch p i).frame (z*x)) w 0 (z*d)).term e) /
        (z*x * (z*d))) (𝓝[>] 0) (𝓝 r) := by
  have aux := rate_aux (I := ℤ × ℝ × ℝ)
    (fun t z => g.sheet p t.1 ((I.pitch p t.1).frame (z*t.2.1)) w 0 (z*t.2.2))
    (fun t z => z*t.2.1 * (z*t.2.2))
    (fun t => 0 < t.2.1 ∧ 0 < t.2.2)
    (fun q => by
      obtain ⟨r,_,_,lim⟩ := (h.packs (I := I) (p := p) (w := w) q).rate
      exact ⟨r,fun t ht => lim t.1 t.2.1 t.2.2 ht.1 ht.2⟩) e
  obtain ⟨r,hr⟩ := aux
  exact ⟨r,fun i x d hx hd => hr (i,x,d) ⟨hx,hd⟩⟩

variable [Arith.Excess R]

lemma face_rate {k} (e : PPTerm σ.V k) :
    ∃ r : ℝ, ∀ (x : ℝ), 0 < x →
      Tendsto (fun z => wt ((g.face (I.frame (z*x)) w).term e) / (z*x))
        (𝓝[>] 0) (𝓝 r) := by
  refine rate_aux (fun x z => g.face (I.frame (z*x)) w) (fun x z => z*x) (0 < ·) ?_ e
  intro q
  have plus : Plus (fun x => q.delta (g.face (I.frame x) w)) := by
    intro x y hx hy
    have m := h.face_enters (I.mono hx (le_add_of_nonneg_right hy.le)) w
    apply le_trans _ (m.delta_le (g.face_clean _ _) q)
    exact add_le_add le_rfl (h.face_lower I q hy hx (add_comm ..) w)
  obtain ⟨r,_,_,lim⟩ := plus.rate fun x _ => (g.face_clean (I.frame x) w _).bite_nonneg _ _
  exact ⟨r,fun x hx => lim.comp (tendsto_scale x hx)⟩

end Active

end OAI.NumberTheory.Langlands.GaloisReciprocity.Paint
