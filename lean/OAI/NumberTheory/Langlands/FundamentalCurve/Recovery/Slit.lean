module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Bank
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Rect
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.FrameBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Rank

/-!
# Joint kernels of pooled operators; algebraic selection for the knife
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
open Shadow
open scoped Classical Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {P : Pool W.Live}

section slit
variable {d : Model k P} {s : Scores A d.R} {F : W.Frame d}

structure Slit (F : W.Frame d) (g : d.R) where
  u : P.Word
  Z : W.C
  c : Corner u.obj Z
  valid : c.Valid (fun _ _ => W.score.Strict)
  zero : g * F.put u c.e = 0
  complement : ∃ h, 1 - F.put u c.e = h*g

namespace Slit


variable {g : d.R}

abbrev e (l : Slit F g) := F.put l.u l.c.e

theorem emul (l : Slit F g) {z} (h : g*z = 0) : l.e*z = z := by
  obtain ⟨a, ha⟩ := l.complement
  exact (sub_eq_zero.mp (show z - l.e*z = 0 by
    simpa [sub_mul, mul_assoc, h] using congrArg (· * z) ha)).symm

theorem exists_slit (hF : F.Good s) (split : W.KerSplit) (hr : s.rat g)
    {v w} (hd : Disjoint v w) (hv : g ∈ d.onWord v) :
    ∃ l : Slit F g, v ⊆ l.u.rows ∧ Disjoint l.u.rows w := by
  obtain ⟨u,rfl⟩ := P.exists_word v
  obtain ⟨h,rfl⟩ := hF.exists_put u hv
  obtain ⟨Z,b,hZ,hk,hb⟩ := split _ ((hF.pres u).rat_iff.mp hr)
  obtain ⟨i,hi,fr⟩ := P.fresh_finset (u.rows ∪ w) ⟨Z,hZ⟩
  let t := P.single _ i hi
  simp only [Finset.mem_union,not_or] at fr
  have dis : Disjoint u.rows t.rows := by simpa [t] using fr.1
  let r := u.pair t dis
  have eq : F.put r (h ▷ₐ Z) = F.put u h := hF.toSound.put_pad ..
  refine ⟨⟨r,_,b.ker,hb.ker,?_,?_⟩, ?_, ?_⟩
  · rw [← eq, ← hF.seq, hk.zero, hF.zero]
  · obtain ⟨a,ha⟩ := hk.split

    exact ⟨F.put r a, by
      rw [← eq, ← hF.seq, ha, sub_eq_iff_eq_add', ← hF.add, b.total, hF.aid]⟩
  · change u.rows ⊆ r.rows
    simp [r]
  · change Disjoint r.rows w
    simpa [r,t,hd] using fr.2

variable [W.Laws]

theorem strict (l : Slit F g) (hF : F.Good s) : s.Strict l.e :=
  (hF.pres _).strict (l.valid.p.seq l.valid.i)

variable [Scores.Play d s]

theorem live (l : Slit F g) (hF : F.Good s) (small : s.rank g < 1) :
    0 < W.size l.Z := by
  have : l.e ≠ 0 := by
    intro h
    obtain ⟨a,ha⟩ := l.complement
    rw [show F.put _ _ = _ from h, sub_zero] at ha
    exact lt_irrefl (1:ℝ) (calc
      _ = s.rank 1 := s.rank_one.symm
      _ ≤ s.rank g := ha ▸ s.mul.rank_right a g
      _ < _ := small)
  have := s.rank_pos.mpr this
  rw [e, (hF.pres _).rank, l.c.rank_e] at this
  exact pos_of_mul_pos_left this (hF.pres _).pos.le


/-- Combine two kernel conditions into one. -/
theorem combine (hF : F.Good s) (split : W.KerSplit)
    {v w} (hd : Disjoint v w)
    {r t} (hr : s.rat r) (ht : s.rat t) (mr : r ∈ d.onWord v) (mt : t ∈ d.onWord v) :
    ∃ x j, v ⊆ x ∧ Disjoint x w ∧ s.Strict j ∧ j ∈ d.onWord x ∧
      (∀ z, j*z = 0 ↔ r*z = 0 ∧ t*z = 0) ∧
      (∀ z, s.rank (j*z) ≤ s.rank (r*z) + s.rank (t*z)) := by
  obtain ⟨a,ua,da⟩ := exists_slit hF split hr hd mr
  obtain ⟨b,ub,db⟩ := exists_slit hF split (s.mul.rat ht (a.strict hF).rat) da
    ((d.onWord _).mul_mem (d.mono ua mt) (hF.mem ..))
  obtain ⟨p, hp : 1 - a.e = _⟩ := a.complement
  obtain ⟨q, hq : 1 - b.e = _⟩ := b.complement
  let j := 1 - a.e*b.e
  let P := p - a.e*q*t*p
  let Q := a.e*q
  have eq : j = P*r + Q*t := by
    calc
      _ = (1-a.e) + a.e*(1-b.e) := by rw [mul_sub,mul_one,← add_sub_assoc,sub_add_cancel]
      _ = p*r + ((Q*t) - (Q*t)*(1-a.e)) := by

        rw [mul_sub (Q*t),mul_one,sub_sub_cancel, hp,hq]
        simp only [Q,mul_assoc]
      _ = _ := by rw [hp,← mul_assoc,← add_sub_assoc,add_sub_right_comm,← sub_mul]
  refine ⟨_,j,ua.trans ub,db,s.strict_one.sub ((a.strict hF).mul (b.strict hF)),
    (d.onWord _).sub_mem (d.onWord _).one_mem
      ((d.onWord _).mul_mem (d.mono ub (hF.mem ..)) (hF.mem ..)),
    fun z => ⟨fun h => ?_,?_⟩, fun z => ?_⟩
  · rw [show j = 1 - _ from rfl,sub_mul,one_mul,sub_eq_zero] at h
    rw [h]
    constructor
    · rw [← mul_assoc, ← mul_assoc, show r * a.e = _ from a.zero, zero_mul,zero_mul]
    · rw [← mul_assoc, ← mul_assoc, show t * a.e * b.e = _ from b.zero, zero_mul]
  · rintro ⟨h,k⟩
    simp [eq, add_mul, mul_assoc,h,k]
  · rw [eq,add_mul,mul_assoc,mul_assoc Q]
    exact (s.rank_add _ _).trans (add_le_add (s.mul.rank_right ..) (s.mul.rank_right ..))

end Slit
end slit


variable {N : Type} {m : N → Model k P} {a : N} {D : Stage m}
variable {s : Scores A (m a).R} {F : W.Frame (m a)}
variable {K : Type} [Group K] [TopologicalSpace K] [MetricSpace (m a).R]

/-- Criterion allowing the replay to pass through the kernel. -/
def Climate.Scrim (c : Climate D a K) (s : Scores A (m a).R)
    (y w : Finset P.I) (z : c.vault) : Prop :=
  z ∈ c.pal y ∧
  ∃ U h, y ⊆ U ∧ Disjoint U w ∧ s.rat h ∧ h ∈ (m a).onWord U ∧ s.rank h < 1 ∧
    (∀ p : D.Rows, (∀ i, p i ∈ U → p i ∈ y) → ∀ x : c.vault, ∀ r,
      h*r = 0 → h*((c.push p x).val * r) = 0) ∧
    (∀ r, h*r = 0 → z.val*r = 0)

namespace Bank
variable [Scores.Play (m a) s]
variable (ω : Bank (m a) F s K) (f : Frost D a F s)

theorem scrim_key {y w} (d : D.word y)
    (hd : Disjoint y w) (nu : ¬ IsUnit ((ω.climate f).preview y d)) :
    (ω.climate f).Scrim s y w ((ω.climate f).view d.val) := by
  let c := ω.climate f
  have hr := f.rat d.val
  have hm := c.view_pal d.property
  have hs := c.pal_supp hm
  refine ⟨hm,y,D.read a d.val,le_rfl,hd,hr,hs,

    (s.rank_le_one _).lt_of_ne (fun h => nu ?_), ?_, fun _ g => g⟩
  · obtain ⟨z,hz,e,e'⟩ := s.inv_word hs h
    have i := ω.rat ((s.inverse e e').rat hr) hz
    have v := c.inv_mem (c.read_mem _) i e e'
    exact ⟨⟨_,⟨⟨z,v⟩,i⟩,Subtype.ext (Subtype.ext e),Subtype.ext (Subtype.ext e')⟩,rfl⟩
  · intro p _ x r e
    change _ * ((c.push p x).val * _) = _
    rw [← mul_assoc, c.read_comm (c.push p x).property, mul_assoc, e, mul_zero]


variable [W.Laws]

theorem trim_joint (hF : F.Good s) (split : W.KerSplit) (ht : ω.Trim)
    {x e} (he : e ∈ ω.ice x) (idem : IsIdempotentElem e) (fixed : ∀ g, ω.tr g e = e)
    (ε) (hp : 0 < ε) (w) (hd : Disjoint x w) :
    ∃ u j, Disjoint u w ∧ j ∈ (m a).onWord u ∧ s.Strict j ∧ s.rank (j*e) < ε ∧
      ∀ z, j*z = 0 → e*z = 0 → z = 0 := by
  obtain ⟨u,r,t,du,mr,mt,hr,ht,k,h⟩ := ht he idem fixed ε hp w hd
  obtain ⟨_,_,_,d,hs,m,e,l⟩ := Slit.combine hF split du hr ht mr mt
  exact ⟨_,_,d,m,hs,(l _).trans_lt k,fun z p => h z ((e z).mp p).1 ((e z).mp p).2⟩

theorem scrim_trap (hF : F.Good s) (split : W.KerSplit) (ht : ω.Trim)
    {x y w} (dxy : Disjoint x y) (dw : Disjoint (x ∪ y) w)
    (t : (ω.climate f).Trap x y) :
    (ω.climate f).Scrim s y w (1 - t.E) := by
  let c := ω.climate f
  let z := 1 - t.E
  have mz : z ∈ c.pal y := (c.pal y).sub_mem (c.pal y).one_mem t.palE
  let H := t.H.val
  have pH : 0 < s.rank H := s.rank_pos.mpr fun e => t.pos (Subtype.ext e)
  have dxw := dw.mono_left Finset.subset_union_left

  obtain ⟨u,j,du,mj,hj,small,joint⟩ := ω.trim_joint hF split ht (e := t.A.val)
    t.palA (congrArg Subtype.val t.idemA) (fun g => congrArg Subtype.val (t.fixedA g))
    _ pH (y ∪ w) (Finset.disjoint_union_right.mpr ⟨dxy,dxw⟩)
  obtain ⟨dy,du⟩ := Finset.disjoint_union_right.mp du
  let g := D.read a t.gate
  have hg : s.rat g := f.rat _
  have mg : g ∈ (m a).onWord (x ∪ y) := c.pal_supp (c.view_pal t.onWord)
  obtain ⟨U,h,vu,dU,hh,mh,ker,rk⟩ := Slit.combine hF split (Finset.disjoint_union_left.mpr ⟨dw,du⟩)
    hg hj.rat ((m a).mono Finset.subset_union_left mg) ((m a).mono Finset.subset_union_right mj)
  refine ⟨mz,U,h,Finset.subset_union_right.trans (Finset.subset_union_left.trans vu),
    dU,hh.rat,mh,?_,?_,?_⟩
  · have loss : s.rank (h*H) < s.rank H := calc
      _ ≤ _ := rk H
      _ = s.rank (j*t.A.val*H) := by
        rw [show g*H = 0 from congrArg Subtype.val t.killed, s.rank_zero,zero_add,
          mul_assoc,show t.A.val*H = H from congrArg Subtype.val t.inside]
      _ ≤ s.rank (j*t.A.val) := s.mul.rank_left ..
      _ < _ := small
    refine (s.rank_le_one _).lt_of_ne (fun e => loss.not_ge ?_)
    obtain ⟨i,_,_,hi⟩ := s.inv_word mh e
    simpa only [← mul_assoc,hi,one_mul] using s.mul.rank_right i (h*H)

  · intro p hp b r e
    obtain ⟨eg,ej⟩ := (ker r).mp e
    have cg : Commute g (c.push p b).val := c.read_comm (c.push p b).property _
    obtain ⟨_,mb⟩ := c.pal_cover b
    have cj : Commute j (c.push p b).val := by
      apply (m a).commute mj (c.pal_supp (c.push_pal p mb))
      refine Finset.disjoint_left.mpr fun i iu hi => ?_
      obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.disjoint_left.mp dy iu (hp k (vu (Finset.subset_union_right iu)))
    change h*((c.push p b).val*r) = _
    rw [ker]
    exact ⟨by rw [← mul_assoc,cg,mul_assoc,eg,mul_zero],
      by rw [← mul_assoc,cj,mul_assoc,ej,mul_zero]⟩
  · intro r e
    obtain ⟨eg,ej⟩ := (ker r).mp e
    refine joint (z.val*r) ?_ ?_
    · rw [← mul_assoc,(m a).commute mj (c.pal_supp mz) dy, mul_assoc, ej,mul_zero]
    · obtain ⟨b,hb⟩ := t.factor
      rw [← mul_assoc, show t.A.val * z.val = b.val * g from
        congrArg Subtype.val (hb.trans (mul_comm _ _)), mul_assoc, eg,mul_zero]

end Bank
end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
