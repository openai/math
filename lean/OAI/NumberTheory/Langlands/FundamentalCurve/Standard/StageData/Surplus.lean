module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Stage

/-!
# Division with surplus in standard stages

Paper 2, fc:standard:deletion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow TimeGroup Filter

variable {G : Ground} {A : Arena G} {k W : Type} [Field k] {P : Pool W}
  {d : Model k P}
  {E : Nat.Primes → Type}

namespace StageData

variable {D : StageData E A d} {S : Retained}

variable (D) in
def centerTr {p} (t : ℝ) (e : E p) := time G t • D.center e

namespace Good

variable (h : D.Good)
include h

theorem overTr {p} (e : E p) (t) : D.circles.over p (D.centerTr t e) :=
  D.circles.action (h.over e) _

omit h in
theorem strict_profile {x p} (r : D.sc.rat x) (e : E p) (t)
    (g : 0 ≤ D.sc.depth (D.centerTr t e) x) :
    D.sc.StrictAt (D.center e) (D.profile x t) :=
  (show D.sc.StrictAt (D.centerTr t e) x from ⟨r,g⟩).tr

/-- Positive surplus at moving places kills all scaled windows in a
high pose. Includes residue poses (scale always 0). -/
theorem vanish_fast {x} (r : D.sc.rat x) {l : Probe E} {t} (ft : l.Fast t)
    {y} (j : (D.scope.lens l).Reads (D.profile x ∘ t) y)
    {δ : ℝ} (dpos : 0 < δ)
    (e : ∀ᶠ n in l.u, ↑δ ≤ D.sc.depth (D.centerTr (t n) (l.point n)) x) :
    y = 0 := by
  have strict n (g : ↑δ ≤ D.sc.depth (D.centerTr (t n) (l.point n)) x) :=
    strict_profile r _ _ ((by exact_mod_cast dpos.le : (0:EReal) ≤ δ).trans g)
  have b : (D.scope.lens l).Bound 0 (D.profile x ∘ t) := by
    refine ⟨le_rfl,e.mono fun n g => ?_⟩
    rw [zero_mul]
    apply h.pole _ (strict n g).rat le_rfl
    rw [EReal.coe_zero, neg_zero]
    exact (strict n g).ok
  apply j.null
  rw [b.null_iff]
  intro ε hε s hs
  refine (e.and (ft.2 (δ / s) (by positivity))).mono fun n ⟨g,q⟩ => ?_
  rw [zero_mul]
  change (D.scope.window (l.point n)).q 0 (s * l.s n) (D.profile x (t n)) ≤ ε
  rw [h.q _ (strict n g) (mul_nonneg hs.le (l.nonneg n))]
  have size : s * l.s n ≤ Real.exp (t n) * δ :=
    (mul_le_mul_of_nonneg_left q hs.le).trans_eq
      (by rw [← mul_assoc,mul_div_cancel₀ _ hs.ne',mul_comm])
  refine (D.sc.q_mono (strict n g) size).trans ?_
  rw [(D.sc.q_zero_iff (strict n g) (by positivity : 0 < Real.exp (t n) * δ)).mpr]
  · exact hε.le
  unfold profile
  rw [EReal.coe_mul,D.sc.depth_tr _ _ r]
  exact mul_le_mul_of_nonneg_left g (by exact_mod_cast (Real.exp_pos (t n)).le)

omit h in
private theorem lens_unit {x z} (rx : D.sc.rat x) (rz : D.sc.rat z)
    (xz : x*z = 1) (zx : z*x = 1) {l : Probe E} {t : Times} {y}
    (j : (D.scope.lens l).Reads (D.profile x ∘ t) y)
    (s : (D.scope.lens l).Safe (D.profile z ∘ t)) :
    IsUnit y := by
  obtain ⟨w,m⟩ := d.cover z
  have rz' : D.profile z ∘ t ∈ (D.scope.lens l).seq :=
    ⟨s,w,fun _ => D.sc.tr_word _ rz m⟩
  obtain ⟨rx',rfl⟩ := j
  refine IsUnit.map _ ⟨⟨_,⟨_,rz'⟩,?_,?_⟩,rfl⟩
  · refine Subtype.ext (funext fun n => ?_)
    change D.profile x (t n) * D.profile z (t n) = 1
    rw [profile,profile,← D.sc.mul.tr _ rx rz, xz, D.sc.tr_one_apply]
  · refine Subtype.ext (funext fun n => ?_)
    change D.profile z (t n) * D.profile x (t n) = 1
    rw [profile,profile,← D.sc.mul.tr _ rz rx, zx, D.sc.tr_one_apply]

private theorem unit_or_zero (g : d.Rˣ) (r : D.sc.rat ↑g) (i : D.OK ∅ ↑(g⁻¹))
    {z} (rz : D.sc.rat z)
    (gap : ∀ p ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ x, D.circles.over p x →
      0 ≤ D.sc.depth x ↑(g⁻¹) ∨ ↑δ ≤ D.sc.depth x z)
    {a : Kept E S} {u v}
    (ru : ∀ i, D.scope.Reads (D.profile ↑g) a.val i u)
    (rv : ∀ i, D.scope.Reads (D.profile z) a.val i v) :
    IsUnit u ∨ v = 0 := by
  obtain ⟨⟨(_ | l | l),c⟩,k⟩ := a
  · left
    specialize ru ()
    change u = D.profile ↑g c at ru
    subst u
    change IsUnit (D.sc.tr (time G c) ↑g)
    rw [← D.sc.rank_eq_one,D.sc.rank_tr _ r,D.sc.rank_unit]
  · exact .inl (lens_unit r i.rat g.mul_inv g.inv_mul (ru ()) ((h.bounded i _).safe c.2))
  · obtain ⟨t,f,e⟩ := c.rep
    obtain ⟨δ,hδ,b⟩ := gap l.p k
    rcases (Ultrafilter.eventually_or (f := l.u)).mp (.of_forall fun n =>
      b _ (h.overTr (l.point n) (t n))) with sur|sur
    · left
      refine lens_unit r i.rat g.mul_inv g.inv_mul (ru ⟨t,f,e⟩) ⟨0,le_rfl,sur.mono ?_⟩
      intro n j
      have w := strict_profile i.rat _ _ j
      rw [zero_mul]
      apply h.pole _ w.rat le_rfl
      rw [EReal.coe_zero,neg_zero]; exact w.ok
    · exact .inr (h.vanish_fast rz f (rv ⟨t,f,e⟩) hδ sur)

/-- Division by an element with bounded-pole inverse, if quotient is
allowed with a surplus. Equality is tested in the faithful generic read.
-/
theorem factor_word {x y : (D.stage S).Chart} {w}
    (hx : x ∈ (D.stage S).word w) (hy : y ∈ (D.stage S).word w)
    {g : d.Rˣ} (hg : D.read S x = ↑g) (i : D.OK ∅ ↑(g⁻¹))
    {z} (e : ↑g*z = D.read S y) (ok : D.OK S z)
    (gap : ∀ p ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ q, D.circles.over p q →
      0 ≤ D.sc.depth q ↑(g⁻¹) ∨ ↑δ ≤ D.sc.depth q z) :
    ∃ f ∈ (D.stage S).word w, D.read S f = z ∧ x*f = y := by
  have X := hg ▸ D.tracks S hx
  have Y := D.tracks S hy
  have m : z ∈ d.onWord w := by
    rw [← g.inv_mul_cancel_left z,e]
    exact (d.onWord w).mul_mem (D.sc.inv_mem X.mem) Y.mem
  obtain ⟨f,t⟩ := h.tracks ok m
  have eq (a) : (D.stage S).read a x * f a = (D.stage S).read a y := by
    apply ((X.reads a Classical.ofNonempty).mul (t.reads a Classical.ofNonempty)).unique
    have rel : D.profile (D.read S y) =
        (fun u => D.profile ↑g u * D.profile z u) := by
      rw [← e]
      exact funext fun _ => D.sc.mul.tr _ X.ok.rat ok.rat
    rw [← rel]; exact Y.reads a _
  have obs : (D.stage S).Obs w f := by
    refine ⟨t.bg, ?_⟩
    intro a v u hu
    have cx : Commute ((D.stage S).read a x) u := Stage.Obs.accept hx a _ _ hu
    have cy : Commute ((D.stage S).read a y) u := Stage.Obs.accept hy a _ _ hu
    rcases h.unit_or_zero g X.ok.rat i ok.rat gap (a := a)
        (u := (D.stage S).read a x) (X.reads a) (t.reads a) with iso|zero
    · apply iso.mul_left_cancel
      rw [← mul_assoc, eq, cx.left_comm, eq]
      exact cy
    · rw [zero]; exact Commute.zero_left _
  exact ⟨obs.chart,obs.chart_mem,t.origin, Stage.Chart.ext fun a => by
    rw [map_mul,obs.read_chart,eq]⟩

theorem dvd {x y : (D.stage S).Chart}
    {g : d.Rˣ} (hg : D.read S x = ↑g) (i : D.OK ∅ ↑(g⁻¹))
    (gap : ∀ p ∈ S, ∃ δ : ℝ, 0 < δ ∧ ∀ q, D.circles.over p q →
      0 ≤ D.sc.depth q ↑(g⁻¹) ∨ ↑δ ≤ D.sc.depth q (↑(g⁻¹) * D.read S y)) :
    x ∣ y := by
  classical
  have j := D.ok S y
  have z : D.OK S (↑(g⁻¹) * D.read S y) := by
    refine { Allowed.combo D.sc.mul i (j.mono (Set.empty_subset S)) with retained := ?_ }
    intro p q hp hq
    obtain ⟨δ,hδ,b⟩ := gap p hp
    rcases b _ hq with nonneg|pos
    · exact (Scores.StrictAt.mul ⟨i.rat,nonneg⟩ (j.strictAt hp hq)).ok
    · exact (by exact_mod_cast hδ.le : 0 ≤ (δ:EReal)).trans pos
  obtain ⟨v,hv⟩ := x.cover; obtain ⟨w,hw⟩ := y.cover
  obtain ⟨f,_,_,e⟩ := h.factor_word (w := v ∪ w)
    ((D.stage S).word_mono Finset.subset_union_left hv)
    ((D.stage S).word_mono Finset.subset_union_right hw) hg i (g.mul_inv_cancel_left _) z gap
  exact ⟨f,e.symm⟩

theorem isUnit {x : (D.stage S).Chart} {g : d.Rˣ}
    (hg : D.read S x = ↑g) (i : D.OK S ↑(g⁻¹)) : IsUnit x := by
  rw [isUnit_iff_dvd_one]
  exact h.dvd hg (i.mono (Set.empty_subset S))
    (fun _ hp => ⟨1,one_pos,fun _ hx => .inl (i.retained hp hx)⟩)

end Good

variable (D) {T : Retained}

/-- Canonical deletion hom. -/
def del (i : S ⊆ T) := (D.delete i).map (D.canonical i)

theorem del_read (i : S ⊆ T) (x) : D.read S (D.del i x) = D.read T x :=
  D.delete_read i x

theorem del_injective (i : S ⊆ T) : Function.Injective (D.del i) :=
  fun _ _ e => D.injective T (by rw [← D.del_read i, e, D.del_read])

namespace Good
variable {D} (h : D.Good)
include h

/-- Ascend through deletion with a strict depth surplus. -/
theorem ascend (i : S ⊆ T) {x w} (hx : x ∈ (D.stage S).word w)
    (pos : ∀ p ∈ T \ S, ∃ δ : ℝ, 0 < δ ∧ ∀ q, D.circles.over p q →
      ↑δ ≤ D.sc.depth q (D.read S x)) :
    ∃ y ∈ (D.stage T).word w, D.del i y = x := by
  have X := D.tracks S hx
  have ok : D.OK T (D.read S x) := by
    refine { X.ok with retained := ?_ }
    intro p q hp hq
    by_cases g : p ∈ S
    · exact X.ok.retained g hq
    obtain ⟨δ,hδ,b⟩ := pos p ⟨hp,g⟩
    exact (by exact_mod_cast hδ.le : 0 ≤ (δ:EReal)).trans (b q hq)
  obtain ⟨f,F⟩ := h.tracks ok X.mem
  have obs : (D.stage T).Obs w f := by
    refine ⟨F.bg,fun a => ?_⟩
    by_cases ha : a.val.axis.Keeps S
    · let b : Kept E S := ⟨a.val,ha⟩
      have e : f a = (D.stage S).read b x := (F.reads a Classical.ofNonempty).unique (X.reads b _)
      rw [e]
      exact fun v y g => Stage.Obs.accept hx b _ _ ⟨g.sub,g.supp,g.seed⟩
    · obtain ⟨⟨(_|l|l),c⟩,k⟩ := a
      · exact (ha trivial).elim
      · exact (ha trivial).elim
      obtain ⟨δ,hδ,b⟩ := pos l.p ⟨k,ha⟩
      obtain ⟨t,ft,e⟩ := c.rep
      rw [h.vanish_fast ok.rat ft (F.reads ⟨⟨.high l,c⟩,k⟩ ⟨t,ft,e⟩) hδ
        (.of_forall fun _ => b _ (h.overTr _ _))]
      exact fun _ _ _ => Commute.zero_left _
  exact ⟨obs.chart,obs.chart_mem,D.injective S ((D.del_read i _).trans F.origin)⟩
/-- Clear poles at finitely many primes. -/
theorem clear (i : S ⊆ T) (fin : (T \ S).Finite) (g : (D.stage T).Chart)
    (pos : ∀ p ∈ T \ S, ∃ δ : ℝ, 0 < δ ∧ ∀ q, D.circles.over p q →
      ↑δ ≤ D.sc.depth q (D.read T g))
    (x : (D.stage S).Chart) :
    ∃ (n : ℕ), ∃ y, D.del i y = D.del i g ^ n * x := by
  have high : ∀ᶠ n : ℕ in atTop, ∀ p ∈ T \ S, ∀ q, D.circles.over p q →
      ↑(1 : ℝ) ≤ D.sc.depth q (D.read S (D.del i g ^ n * x)) := by
    rw [eventually_all_finite fin]
    intro p hp
    obtain ⟨δ,hδ,b⟩ := pos p hp
    obtain ⟨c,hc⟩ := (D.ok S x).bounded trivial p
    obtain ⟨m,hm⟩ := exists_nat_gt ((1-c)/δ)
    filter_upwards [eventually_ge_atTop m] with n hn q hq
    rw [map_mul,map_pow,D.del_read]
    refine le_trans ?_ (D.sc.mul.depth q (D.sc.rat_pow (D.ok T g).rat n) (D.ok S x).rat)
    apply le_trans _ (add_le_add ((nsmul_le_nsmul_right (b q hq) n).trans
      (D.sc.depth_pow q (D.ok T g).rat n)) (hc q hq))
    rw [← EReal.coe_nsmul,← EReal.coe_add,nsmul_eq_mul]
    exact EReal.coe_le_coe (sub_le_iff_le_add.mp
      ((div_le_iff₀ hδ).mp (hm.le.trans (by exact_mod_cast hn))))
  obtain ⟨n,b⟩ := high.exists
  obtain ⟨_,hw⟩ := (D.del i g ^ n * x).cover
  obtain ⟨y,_,e⟩ := h.ascend i hw (fun p hp => ⟨1,one_pos,b p hp⟩)
  exact ⟨n,y,e⟩

end Good
end StageData
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
