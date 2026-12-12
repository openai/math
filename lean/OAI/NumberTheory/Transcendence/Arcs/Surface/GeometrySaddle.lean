module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.GeometryLength

/-!
# Saddle systole

Length induction for marked paths; existence of a saddle connection; identification
of flat systole in the sensed marked-chord convention (distance cost in nonconstant
marked path classes). In particular, even for unmarked basepoints, there is no
non-contractible very short loop — use parallel transport locally with length unchanged.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.Surface
namespace GeometryProof

open Topology Set
open Filter hiding mk
open Curves (πpath)
open Path.Homotopic.Quotient
open scoped unitInterval


attribute [local instance] lengthGeometry

variable {B : Profile} (α : Raw B) {x y : B.X}

lemma finite_marked_lengths (a : ℝ) :
    {r | r ≤ a ∧ ∃ x ∈ B.marks, ∃ y ∈ B.marks, ∃ p : πpath x y, α.length p = r}.Finite := by
  have h : (⋃ x ∈ B.marks, ⋃ y ∈ B.marks, α.length '' {p : πpath x y | α.length p ≤ a}).Finite :=
    B.finite.biUnion fun x _ => B.finite.biUnion fun y _ =>
      (finite_length_le α x y a).image _
  apply h.subset
  rintro _ ⟨hr, x, hx, y, hy, p, rfl⟩
  exact mem_iUnion₂.mpr ⟨x,hx, mem_iUnion₂.mpr ⟨y,hy,p,hr,rfl⟩⟩

private lemma least_marked (S : Set ℝ) (ne : S.Nonempty)
    (m : ∀ r ∈ S, ∃ x ∈ B.marks, ∃ y ∈ B.marks, ∃ p : πpath x y, α.length p = r) :
    ∃ r, IsLeast S r := by
  obtain ⟨a,ha⟩ := ne
  have f : (S ∩ Iic a).Finite :=
    (finite_marked_lengths α a).subset fun r h => ⟨h.2, m _ h.1⟩
  obtain ⟨r,⟨hr,ra⟩,l⟩ := f.exists_minimal ⟨a,ha,mem_Iic.mpr le_rfl⟩
  exact ⟨r,hr,fun t ht => le_of_not_gt (fun lt =>
    lt.not_ge (l ⟨ht,lt.le.trans ra⟩ lt.le))⟩

lemma saddle_positive
    (P : ∀ {x y : B.X}, x ∈ B.marks → y ∈ B.marks → πpath x y → Prop)
    (saddle : ∀ ⦃x y⦄ (p : Path x y) (hp : α.Saddle p), P hp.source hp.target (mk p))
    (trans : ∀ ⦃x y z⦄ hx hy hz (p : πpath x y) (q : πpath y z),
      α.length (p.trans q) = α.length p + α.length q →
      P hx hy p → P hy hz q → P hx hz (p.trans q)) :
    ∀ ⦃x y⦄ hx hy (p : πpath x y), 0 < α.length p → P hx hy p := by
  by_contra! bad
  let S := {r | 0 < r ∧ ∃ x y hx hy, ∃ p : πpath x y, α.length p = r ∧ ¬ P hx hy p}
  obtain ⟨r,h,least⟩ := least_marked α S (by
    obtain ⟨x,y,hx,hy,p,pos,n⟩ := bad
    exact ⟨_,pos,x,y,hx,hy,p,rfl,n⟩) (by
      rintro _ ⟨-, x,y,hx,hy,p,e,-⟩; exact ⟨_,hx,_,hy,p,e⟩)
  have ih : ∀ ⦃x y⦄ hx hy (p : πpath x y), 0 < α.length p → α.length p < r → P hx hy p :=
    fun x y hx hy p pos lt => by_contra fun n =>
      lt.not_ge (least ⟨pos,x,y,hx,hy,p,rfl,n⟩)
  obtain ⟨pos,x,y,hx,hy,p,len,n⟩ := h
  obtain ⟨p,rfl,g⟩ := exists_geodesic α p
  rw [len] at g
  apply n
  by_cases hi : ∀ t : I, 0 < t → t < 1 → p t ∉ B.marks
  · have st := g.straight hi
    apply saddle p ⟨hx,hy,hi,st,?_⟩
    rwa [← norm_pos_iff, ← length_straight' α st, len]
  push Not at hi
  obtain ⟨t,tn,to1,m⟩ := hi
  have sum : α.length (mk (front p t)) + α.length (mk (back p t)) = r := by
    rw [(g.front_geo t).length, (g.back_geo t).length, ← mul_add, dist_add tn.le to1.le]
    simp [Subtype.dist_eq]
  have fp : 0 < α.length (mk (front p t)) := by
    rw [(g.front_geo t).length]; exact mul_pos pos (dist_pos.mpr tn.ne)
  have bp : 0 < α.length (mk (back p t)) := by
    rw [(g.back_geo t).length]; exact mul_pos pos (dist_pos.mpr to1.ne)
  rw [← front_back p t]
  exact trans hx m hy _ _ (by rw [front_back, len, sum])
    (ih _ _ _ fp (by linarith)) (ih _ _ _ bp (by linarith))

lemma exists_saddle_le (hx : x ∈ B.marks) (hy : y ∈ B.marks)
    {p : πpath x y} (hp : 0 < α.length p) :
    ∃ (z : B.X) (q : Path x z), α.Saddle q ∧ ‖α.c.ev (mk q)‖ ≤ α.length p := by
  refine saddle_positive α
    (fun {x _} _ _ p => ∃ (z : B.X) (q : Path x z), α.Saddle q ∧ ‖α.c.ev (mk q)‖ ≤ α.length p)
    ?_ ?_ hx hy p hp
  · exact fun _ _ p h => ⟨_,p,h,norm_ev_le_length ..⟩
  · rintro _ _ _ _ _ _ _ _ e ⟨_,q,h,m⟩ -
    exact ⟨_,q,h,m.trans (by rw [e]; exact le_add_of_nonneg_right (length_nonneg ..))⟩

lemma exists_sys :
    ∃ (x y : B.X) (p : Path x y), α.Saddle p ∧ ‖α.c.ev (mk p)‖ = α.sys := by
  let S := {r | ∃ (x y : B.X) (p : Path x y), α.Saddle p ∧ ‖α.c.ev (mk p)‖ = r}
  suffices h : ∃ r, IsLeast S r by
    obtain ⟨r, l⟩ := h
    have e : α.sys = r := l.csInf_eq
    rw [e]; exact l.1
  apply least_marked α
  · obtain ⟨x,m⟩ := B.nonempty
    obtain ⟨p,k⟩ := α.nonzero_loop x
    obtain ⟨_,q,s,-⟩ := exists_saddle_le α m m ((norm_pos_iff.mpr k).trans_le (norm_ev_le_length ..))
    exact ⟨_,_,_,q,s,rfl⟩
  · rintro _ ⟨x,y,p,h,rfl⟩
    exact ⟨_,h.source,_,h.target,mk p,length_straight' α h.straight⟩

lemma sys_pos : 0 < α.sys := by
  obtain ⟨_,_,_,h,e⟩ := exists_sys α
  rw [← e]; exact norm_pos_iff.mpr h.ne

lemma sys_le {p : Path x y} (h : α.Saddle p) : α.sys ≤ ‖α.c.ev (mk p)‖ := by
  unfold Raw.sys
  refine csInf_le ⟨0, ?_⟩ ⟨_,_,p,h,rfl⟩
  rintro _ ⟨_,_,_,-,rfl⟩; exact norm_nonneg _

lemma sys_le_length (hx : x ∈ B.marks) (hy : y ∈ B.marks)
    {p : πpath x y} (hp : 0 < α.length p) :
    α.sys ≤ α.length p := by
  obtain ⟨_,_,s,l⟩ := exists_saddle_le α hx hy hp
  exact (sys_le α s).trans l

private lemma short_marked_loop (m : x ∈ B.marks)
    {p : πpath x x} (h : α.length p < α.sys) : p = .refl x := by
  apply (length_eq_zero ..).mp
  exact le_antisymm (le_of_not_gt (fun k => h.not_ge (sys_le_length α m m k)))
    (length_nonneg ..)

/-- A short loop has cost equal to its holonomy's norm
(regular straightness unless it passes through a mark, which reduces to a trivial
marked loop). -/
private lemma short_length {p : πpath x x} (h : α.length p < α.sys) :
    α.length p = ‖α.c.ev p‖ := by
  obtain ⟨p,rfl,g⟩ := exists_geodesic α p
  by_cases hi : ∀ t : I, 0 < t → t < 1 → p t ∉ B.marks
  · exact length_straight' α (g.straight hi)
  push Not at hi
  obtain ⟨t,tn,tu,m⟩ := hi
  have e : (mk (back p t)).trans (mk (front p t)) = .refl _ := by
    apply short_marked_loop α m
    apply lt_of_le_of_lt (length_trans ..)
    rw [add_comm, (g.front_geo t).length, (g.back_geo t).length, ← mul_add, dist_add tn.le tu.le]
    simpa [Subtype.dist_eq]
  have e' : mk p = .refl _ := by
    apply Curves.πpath.trans_left_cancel (mk (back p t))
    rw [← front_back p t, ← trans_assoc, e, refl_trans, trans_refl]
  simp [e', length_refl]

/-- Transfer short lengths to nearby basepoints. -/
private lemma short_transfer (a : ℝ) (ha : a < α.sys) :
    IsLocallyConstant (fun x => ∃ p : πpath x x, α.length p = a) := by
  have go {x y} (h : α.d x y < (α.sys - a) / 2) :
      (∃ p : πpath x x, α.length p = a) → ∃ p : πpath y y, α.length p = a := by
    rintro ⟨p,m⟩
    obtain ⟨q,l⟩ := exists_d α x y
    refine ⟨q.symm.trans (p.trans q), ?_⟩
    have ev : α.c.ev (q.symm.trans (p.trans q)) = α.c.ev p := by simp
    have k : α.length (q.symm.trans (p.trans q)) < α.sys := by
      have b := length_trans α q.symm (p.trans q)
      rw [length_symm] at b
      linarith [length_trans α p q]
    rw [short_length α k, ev, ← short_length α (m.trans_lt ha)]
    exact m
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  filter_upwards [(nhds_d α x).mem_of_mem (half_pos (sub_pos.mpr ha))] with y hy
  exact propext ⟨go (by rw [d_comm]; exact hy), go hy⟩

lemma short_loop {p : πpath x x} (h : α.length p < α.sys) : p = .refl x := by
  obtain ⟨z,m⟩ := B.nonempty
  obtain ⟨q,hq⟩ := ((short_transfer α _ h).apply_eq_of_preconnectedSpace x z).mp ⟨p,rfl⟩
  apply (length_eq_zero ..).mp
  rw [← hq, short_marked_loop α m (hq.trans_lt h), length_refl]

lemma eq_of_length_add_lt {p q : πpath x y} (h : α.length p + α.length q < α.sys) :
    p = q := by
  apply Curves.πpath.trans_right_cancel q.symm
  rw [trans_symm]
  exact short_loop α ((length_trans ..).trans_lt (by rwa [length_symm]))

section clearance

lemma clearance_le (x : B.X) (hy : y ∈ B.marks) :
    α.clearance x ≤ α.d x y :=
  ciInf_le (f := fun z : B.marks => α.d x z) ⟨0, forall_mem_range.mpr (fun _ => d_nonneg ..)⟩
    ⟨y,hy⟩

lemma exists_clearance (x : B.X) : ∃ y ∈ B.marks, α.d x y = α.clearance x := by
  have := B.nonempty.coe_sort
  have := B.finite.to_subtype
  obtain ⟨y,eq⟩ := exists_eq_ciInf_of_finite (f := fun y : B.marks => α.d x y)
  exact ⟨y,y.prop,eq⟩

lemma clearance_nonneg (x : B.X) : 0 ≤ α.clearance x := by
  obtain ⟨y,-,e⟩ := exists_clearance α x
  rw [← e]; exact d_nonneg ..

lemma clearance_eq_zero : α.clearance x = 0 ↔ x ∈ B.marks := by
  constructor
  · intro h
    obtain ⟨y,m,e⟩ := exists_clearance α x
    rwa [(d_eq_zero α).mp (e.trans h)]
  · exact fun m => (clearance_nonneg ..).antisymm'
      ((clearance_le α x m).trans_eq (d_self ..))

lemma clearance_pos (hx : x ∉ B.marks) : 0 < α.clearance x :=
  (clearance_nonneg ..).lt_of_ne (Ne.symm (mt (clearance_eq_zero α).mp hx))

lemma clearance_triangle (x y : B.X) :
    α.clearance x ≤ α.d x y + α.clearance y := by
  obtain ⟨z,m,e⟩ := exists_clearance α y
  rw [← e]; exact (clearance_le α x m).trans (d_triangle ..)

lemma continuous_clearance : Continuous α.clearance := by
  let := α.metricSpace
  have h : LipschitzWith 1 α.clearance := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_le_iff]
    exact ⟨sub_le_iff_le_add.mpr (clearance_triangle α x y), by
      rw [dist_comm]; exact sub_le_iff_le_add.mpr (clearance_triangle α y x)⟩
  exact h.continuous

lemma straight_nearest (hx : x ∉ B.marks)
    (h : α.d x y = α.clearance x) :
    ∃ p : Path x y, α.Straight p ∧ ‖α.c.ev (mk p)‖ = α.d x y ∧
      ∀ t : I, t < 1 → p t ∉ B.marks := by
  obtain ⟨p,g⟩ := exists_geo_d α x y
  have reg (t : I) (ht : t < 1) : p t ∉ B.marks := by
    intro m
    have k := (clearance_le α x m).trans (d_le_length α (mk (front p t)))
    rw [(g.front_geo t).length, h] at k
    exact (mul_lt_of_lt_one_right (clearance_pos α hx)
      (by simpa [dist_eq unitInterval.nonneg'] using ht)).not_ge k
  have st := g.straight (fun _ _ => reg _)
  exact ⟨_,st,(length_straight' α st).symm.trans g.length,reg⟩

end clearance

lemma saddle_symm {p : Path x y} (h : α.Saddle p) : α.Saddle p.symm := by
  refine ⟨h.target,h.source,?_,straight_symm h.straight,?_⟩
  · intro t nt lt
    apply h.internal (σ t)
    · exact sub_pos.mpr (show (t:ℝ) < 1 from lt)
    · exact sub_lt_self 1 (show (0:ℝ) < t from nt)
  · simpa using h.ne

lemma pathGeometry : PathGeometry where
  toLengthGeometry := lengthGeometry
  exists_length := exists_length
  exists_d := exists_d
  length_eq_zero := length_eq_zero
  finite_length_le := finite_length_le
  exists_length_split := exists_length_split
  length_straight h := length_straight' _ h
  straight_symm := straight_symm
  straight_unique := straight_unique
  straight_unique_reg := straight_unique_reg
  straight_of_min h := Geodesic.straight ⟨h,rfl⟩
  sys_pos := sys_pos
  exists_sys := exists_sys
  sys_le h := sys_le _ h
  sys_le_length := sys_le_length
  saddle_induction α P hr hs ht x y hx hy p := by
    rcases (length_nonneg α p).eq_or_lt with e|pos
    · have xy : x = y :=
        (d_eq_zero α).mp (((d_le_length ..).trans_eq e.symm).antisymm (d_nonneg ..))
      subst y
      rw [(length_eq_zero ..).mp e.symm]
      exact hr _ hx
    · exact saddle_positive α P hs ht hx hy p pos
  saddle_symm h := saddle_symm _ h
  exists_saddle_le := exists_saddle_le
  eq_of_length_add_lt := eq_of_length_add_lt
  clearance_le := clearance_le
  exists_clearance := exists_clearance
  clearance_nonneg := clearance_nonneg
  clearance_pos := clearance_pos
  clearance_eq_zero := clearance_eq_zero
  continuous_clearance := continuous_clearance
  clearance_triangle := clearance_triangle
  straight_nearest α _ _ h _ := straight_nearest α h

/-! ### Bounded generation and Lipschitz consequences -/

private def cap : ℝ :=
  letI := α.metricSpace
  Metric.diam (univ : Set B.X)

/-- Shorten a long path class by cutting off an initial loop of bounded length.
Uniformity over all endpoints. -/
private lemma capped_induction (P : πpath x y → Prop)
    (small : ∀ p, α.length p ≤ 2 * cap α + 1 → P p)
    (extend : ∀ (q : πpath x x) (r : πpath x y),
      α.length q ≤ 2 * cap α + 1 →
      1 + α.length r ≤ α.length (q.trans r) → P r → P (q.trans r))
    (p : πpath x y) : P p := by
  let := α.metricSpace
  have d : 0 ≤ cap α := Metric.diam_nonneg
  obtain ⟨n,hn⟩ := exists_nat_gt (α.length p)
  induction n generalizing p with
  | zero => simp at hn; exact ((length_nonneg α p).not_gt hn).elim
  | succ n ih =>
    by_cases s : α.length p ≤ 2 * cap α + 1
    · exact small p s
    obtain ⟨z,q,r,e,l,k⟩ := exists_length_split α p (a := cap α + 1)
      (by linarith) (by linarith)
    obtain ⟨u,h⟩ := exists_d α z x
    have b : α.length u ≤ cap α :=
      h.trans_le (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ z) (mem_univ x))
    have m : (q.trans u).trans (u.symm.trans r) = p := by simp [trans_assoc, e]
    have lt : 1 + α.length (u.symm.trans r) ≤ α.length p := by
      have a := length_trans α u.symm r
      rw [length_symm] at a
      linarith
    rw [← m]
    apply extend
    · linarith [length_trans α q u]
    · rwa [m]
    · apply ih
      push_cast at hn; linarith

include α in
lemma fg_loop (x : B.X) :
    ∃ s : Set (πpath x x), s.Finite ∧ ∀ P : πpath x x → Prop, (∀ p ∈ s, P p) →
      (∀ p q, P p → P q → P (p.trans q)) → ∀ p, P p :=
  ⟨_, finite_length_le α x x _, fun P small trans =>
    capped_induction α P small (fun q r hq _ => trans q r (small q hq))⟩

lemma period_bound_of_saddle {A : Type} [SeminormedAddCommGroup A] {v : Period B A} {a : ℝ}
    (h : ∀ ⦃x y⦄ (p : Path x y) (hp : α.Saddle p),
      ‖v.ev hp.source hp.target (mk p)‖ ≤ a * ‖α.c.ev (mk p)‖) :
    ∀ ⦃x y⦄ (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y),
      ‖v.ev hx hy p‖ ≤ a * α.length p := by
  have := pathGeometry
  apply α.saddle_induction (fun hx hy p => ‖v.ev hx hy p‖ ≤ a * α.length p)
  · simp [length_refl]
  · intro x y p hp
    rw [length_straight' α hp.straight]
    exact h p hp
  · intro x y z hx hy hz p q e hp hq
    rw [v.trans hx hy hz, e, mul_add]
    exact (norm_add_le ..).trans (add_le_add hp hq)

lemma period_bound {A : Type} [SeminormedAddCommGroup A] (v : Period B A) :
    ∃ a : ℝ, 0 ≤ a ∧
      ∀ ⦃x y⦄ (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y),
        ‖v.ev hx hy p‖ ≤ a * α.length p := by
  -- Use the bounded set of evaluations on short classes.
  let s := ⋃ (x) (hx : x ∈ B.marks), ⋃ (y) (hy : y ∈ B.marks),
    (fun p => ‖v.ev hx hy p‖) '' {p | α.length p ≤ 2 * cap α + 1}
  have f : s.Finite :=
    B.finite.biUnion' fun _ _ => B.finite.biUnion' fun _ _ => (finite_length_le ..).image _
  obtain ⟨b,hb⟩ := f.bddAbove
  have small {x y} (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y)
      (hp : α.length p ≤ 2 * cap α + 1) : ‖v.ev hx hy p‖ ≤ b :=
    hb (mem_iUnion₂.mpr ⟨x, hx, mem_iUnion₂.mpr ⟨y, hy, p, hp, rfl⟩⟩)
  let a := max (max 0 b) (b / α.sys)
  have nn : 0 ≤ a := (le_max_left ..).trans (le_max_left ..)
  have ba : b ≤ a := (le_max_right ..).trans (le_max_left ..)
  refine ⟨a,nn,?_⟩
  intro x y hx hy
  apply capped_induction
  · intro p hp
    rcases (length_nonneg ..).eq_or_lt (b := α.length p) with e|pos
    · have xy : x = y :=
        (d_eq_zero α).mp (((d_le_length ..).trans_eq e.symm).antisymm (d_nonneg ..))
      subst y
      rw [(length_eq_zero ..).mp e.symm]
      simp [length_refl]
    · have k : b ≤ a * α.sys := (div_le_iff₀ (sys_pos α)).mp (le_max_right ..)
      exact (small hx hy p hp).trans (k.trans
        (mul_le_mul_of_nonneg_left (sys_le_length α hx hy pos) nn))
  · intro q r hq l ih
    rw [v.trans hx hx hy]
    apply (norm_add_le ..).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left l nn)
    rw [mul_add, mul_one]
    exact add_le_add ((small hx hx q hq).trans ba) ih

lemma lip_of_local {A : Type} [SeminormedAddCommGroup A]
    {f : Cocycle B.X A} {a : ℝ} (_ : 0 ≤ a)
    (h : ∀ x, ∃ U ∈ 𝓝 x, ∀ ⦃y⦄ (p : Path x y), range p ⊆ U →
      ‖f.ev (mk p)‖ ≤ a * α.length (mk p)) : α.Lip f a := by
  intro x y p
  obtain ⟨p,rfl,g⟩ := exists_geodesic α p
  let f' (t : I) := f.ev (mk (p.subpath 0 t))
  have k := patch f' (a * α.length (mk p)) (by
    intro t
    obtain ⟨U,u,m⟩ := h (p t)
    filter_upwards [small_sub' p t u] with t' hp
    unfold f'
    rw [dist_comm, dist_eq_norm, ← f.subpath, mul_assoc, ← (g.subpath t t').length]
    exact m _ hp) 0 1
  simpa [f',Subtype.dist_eq] using k

end GeometryProof
end OAI.NumberTheory.Transcendence.Arcs.Surface
