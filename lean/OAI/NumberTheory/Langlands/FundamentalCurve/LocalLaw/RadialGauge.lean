module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.RadialOps
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.RadialCompare
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Ultra

/-!
# Transport between two clusters by a relative gauge

At all prices and readings simultaneously (U9.1). Second cluster changes
by mean-one factors; the first stays fixed. We need not assume the relative
gauge laws central; matrix identities below will use all input states.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

lemma Mean.transfer {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [CompactSpace Y] (m : Mean X) (R : X → Y → Prop)
    (h : ∀ x ∈ m.support, ∃ y, R x y) :
    ∃ n : Mean Y, ∀ (f : X → ℝ) (g : Y → ℝ), Continuous f → Continuous g →
     (∀ x y, R x y → f x = g y) → n.expect g = m.expect f := by
  let s := closure {p : X × Y | R p.1 p.2}
  have : CompactSpace s := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
  obtain ⟨w,hw⟩ := m.lift (fun p : s => p.val.1) continuous_subtype_val.fst (fun _ cf => by
    obtain ⟨x,hx,e⟩ := m.exists_support_ge cf
    obtain ⟨y,r⟩ := h x hx
    exact ⟨⟨(x,y),subset_closure r⟩,e⟩)
  refine ⟨w.map _ continuous_subtype_val.snd, fun f g cf cg e => ?_⟩
  rw [← hw, w.expect_map _ _ cg, w.expect_map _ _ cf]
  exact w.congr (fun p => closure_minimal (fun _ hp => (e _ _ hp).symm)
    (isClosed_eq (cg.comp continuous_snd) (cf.comp continuous_fst)) p.property)

namespace Kernel

open Set Filter Topology _root_.MeasureTheory

attribute [local irreducible] score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {K : Kernel D G} {E : Experiments D}

def TwoChange (K : Kernel D G) (a b t : ℝ) (l r : Mean G) :=
  ∀ (p q : ℝ), 0 < p → 0 < q → ∀ f,
    NTest (allowed p (a*q)) f → NTest (allowed p q) f →
    NTest (allowed p (b*q)) f → ∀ x y,
    (1-t) * l.expect (fun g => K.score p (a*q) f x (g * y)) +
      t * r.expect (fun g => K.score p (b*q) f x (g * y)) ≤
        K.score p q f x y

lemma Good.twoChange [T2Space G] (H : K.Good E) {a b t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : t ∈ Ioo 0 1) (w : (1-t)*a + t*b = 1) :
    ∃ l r, K.TwoChange a b t l r := by
  classical
  let J := (Ioi (0 : ℝ)) × G × ℕ
  let I := Bool × J
  let z (i : I) : ℝ := i.2.1
  have hz i : 0 < z i := i.2.1.2
  let c d (i : I) := if i.1 then d else (1:ℝ)
  let u (i : I) := i.2.2.1
  have pc d (hd : 0 < d) (i : I) : 0 < c d i := by unfold c; split <;> positivity
  obtain ⟨L,R,h,both⟩ := H.move z hz (c a) (c b) (pc a ha) (pc b hb) t ht
    (fun i => by unfold c; split; exact w; ring) u
  have mv v (hv : v ∈ L.support ∪ R.support) (k : Bool) :
      ∃ d, ∀ i, K.Alias (v (k,i)) (d * u (k,i)) := by
    refine H.recovery (fun i => z (k,i)) _ _ (fun i => hz _) ?_
      (fun i j e => both v hv _ _ (fun h => e (Prod.mk.inj h).2) rfl rfl)
    intro p hp g s
    obtain ⟨n,hn⟩ := Infinite.exists_notMem_finset (s.image fun i => i.2.2)
    exact ⟨(⟨p,hp⟩,g,n),fun h => hn (Finset.mem_image_of_mem _ h),rfl,rfl⟩
  let Rel (v : I → G) (g : G) := ∃ d,
    (∀ i, K.Alias (v (false,i)) (d * u (false,i))) ∧
    (∀ j, K.Alias (v (true,j)) (d * (g * u (true,j))))
  have move v (hv : v ∈ L.support ∪ R.support) : ∃ g, Rel v g := by
    obtain ⟨d,hd⟩ := mv v hv false
    obtain ⟨e,he⟩ := mv v hv true
    exact ⟨d⁻¹*e,d,hd,fun j => by rw [mul_assoc,mul_inv_cancel_left]; exact he j⟩
  obtain ⟨l,hl⟩ := L.transfer Rel (fun v hv => move v (.inl hv))
  obtain ⟨r,hr⟩ := R.transfer Rel (fun v hv => move v (.inr hv))
  refine ⟨l,r, fun p q hp hq f ha' hf hb' x y => ?_⟩
  let i : I := (false,⟨p,hp⟩,x,0)
  let j : I := (true,⟨q,hq⟩,y,0)
  have e := h i j (fun h => Bool.false_ne_true (congrArg Prod.fst h)) f
  change NTest (allowed (1*p) (a*q)) f → _ → NTest (allowed (1*p) (b*q)) f →
    (1-t) * L.expect (fun v => K.score (1*p) (a*q) f (v i) (v j)) +
      t * R.expect (fun v => K.score (1*p) (b*q) f (v i) (v j)) ≤ _ at e
  rw [one_mul] at e
  have eq d (hd : 0 < d) (hf' : NTest (allowed p (d*q)) f)
      v g (h : Rel v g) :
      K.score p (d*q) f (v i) (v j) = K.score p (d*q) f x (g*y) :=
    let ⟨a,h₁,h₂⟩ := h
    (H.alias_eq hp (mul_pos hd hq) hf' (h₁ i.2) (h₂ j.2)).trans
      (H.act hp (mul_pos hd hq) f a x (g*y))
  rw [hl _ _ _ _ (eq a ha ha'), hr _ _ _ _ (eq b hb hb')]
  · exact e ha' hf hb'
  · exact H.cont hp (mul_pos hb hq) hb' (continuous_apply i) (continuous_apply j)
  · exact H.cont hp (mul_pos hb hq) hb' continuous_const (by fun_prop)
  · exact H.cont hp (mul_pos ha hq) ha' (continuous_apply i) (continuous_apply j)
  · exact H.cont hp (mul_pos ha hq) ha' continuous_const (by fun_prop)

/-- Rare endpoint comparison, after discarding the rare term. -/
def Rare (K : Kernel D G) (u : ℝ) (m : Mean G) :=
  ∀ (p q : ℝ), 0 < p → 0 < q → ∀ f,
    NTest (allowed p q) f → NTest (allowed p (Real.exp u * q)) f → ∀ x y,
    m.expect (fun g => K.score p q f x (g*y)) ≤ K.score p (Real.exp u * q) f x y

variable [T2Space G]

lemma Good.rare (H : K.Good E) {u : ℝ} (hu : 0 ≤ u) : ∃ m, K.Rare u m := by
  classical
  rcases hu.eq_or_lt with h|hu
  · subst u
    refine ⟨Mean.point 1, fun p q hp hq f hf _ x y => ?_⟩
    rw [Mean.expect_point, one_mul, Real.exp_zero, one_mul]
    exact H.cont hp hq hf continuous_const (by fun_prop)
  let a := (Real.exp u)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.exp_pos _)
  have ha' : a < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr hu)
  let t b := (1-a)/(b-a)
  have pos b (hb : 1 < b) : 0 < t b := div_pos (by linarith) (by linarith)
  have pair b (hb : 1 < b) : ∃ l r, K.TwoChange a b (t b) l r := by
    apply H.twoChange ha (by linarith)
      ⟨pos b hb,(div_lt_one (by linarith)).mpr (by linarith)⟩
    have e := div_mul_cancel₀ (1-a) (sub_ne_zero.mpr (ha'.trans hb).ne')
    unfold t
    linarith only [e]
  have : Nonempty (Mean G) := ⟨Haar G⟩
  choose! l r lr using pair
  let U := Ultrafilter.of (atTop (α := ℝ))
  obtain ⟨m,hm⟩ := ultra_exists U l
  have tt : Tendsto t U (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_atTop_add_const_right _ (-a) tendsto_id).mono_left (Ultrafilter.of_le _))
  refine ⟨m,fun p q hp hq f hf hf' x y => ?_⟩
  let q' := Real.exp u * q
  have hq' : 0 < q' := mul_pos (Real.exp_pos _) hq
  let k g := K.score p q f x (g*y)
  have hlim : Tendsto (fun b => (1 - t b) * (l b).expect k) U (𝓝 (m.expect k)) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub tt).mul
      (((Mean.continuous_expect k).tendsto m).comp hm)
  refine le_of_tendsto hlim (Ultrafilter.of_le _ ?_)
  have c : Continuous (fun z : D => (p / scale z) / q') :=
    (continuous_const.div continuous_scale (fun z => (scale_pos z).ne')).div_const _
  obtain ⟨B,hB⟩ := (hf.compact.image c).bddAbove
  filter_upwards [eventually_gt_atTop 1, eventually_gt_atTop B] with b hb hB'
  have far : NTest (allowed p (b*q')) f := by
    refine ⟨⟨hf.continuous,hf.compact,fun z hz => Or.inr ?_⟩,hf.nonneg⟩
    exact ((div_lt_iff₀' (scale_pos z)).mp ((div_lt_iff₀ hq').mp
      ((hB (mem_image_of_mem _ hz)).trans_lt hB'))).ne
  have qq : a*q' = q := inv_mul_cancel_left₀ (Real.exp_pos _).ne' q
  have e := lr b hb p q' hp hq' f
  rw [qq] at e
  refine le_trans (le_add_of_nonneg_right (mul_nonneg (pos b hb).le ?_))
    (e hf hf' far x y)
  exact (r b).nonneg
    (H.cont hp (mul_pos (by linarith) hq') far continuous_const (by fun_prop))
    (fun _ => score_nonneg far)

namespace Good

variable (H : K.Good E) {p q : ℝ} {f : D → ℝ}
include H

lemma column_avg (hp : 0 < p) (hq : 0 < q) (hf : NTest (allowed p q) f) (y : G) :
    (Haar G).expect (fun x => K.score p q f x y) = avgTest p q f := by
  rw [← haar_left y]
  · rw [← H.avg hp hq hf]
    exact (Haar G).congr (fun x => by simpa using H.act hp hq f y x 1)
  · exact H.cont hp hq hf continuous_id continuous_const

lemma avg_gauge (hp : 0 < p) (hq : 0 < q) (hf : NTest (allowed p q) f)
    (m : Mean G) (y : G) :
    (Haar G).expect (fun x => m.expect fun g => K.score p q f x (g*y)) = avgTest p q f := by
  rw [Mean.swap]
  · simp only [H.column_avg hp hq hf, Mean.expect_const]
  · exact H.cont hp hq hf continuous_fst (continuous_snd.mul continuous_const)

omit [T2Space G] in
private lemma cavg (hp : 0 < p) (hq : 0 < q) (hf : NTest (allowed p q) f)
    (m : Mean G) (y : G) :
    Continuous (fun x => m.expect fun g => K.score p q f x (g*y)) := by
  apply m.continuous_mean
  exact H.cont hp hq hf continuous_fst (continuous_snd.mul continuous_const)

lemma tight (hp : 0 < p) (hq : 0 < q) (hf : NTest (allowed p q) f) {y : G} {k : G → ℝ}
    (ck : Continuous k) (le : ∀ x, k x ≤ K.score p q f x y)
    (avg : (Haar G).expect k = avgTest p q f) (x : G) :
    k x = K.score p q f x y :=
  (le x).eq_or_lt.resolve_right fun h =>
    ((full_haar G).strictMono ck (H.cont hp hq hf continuous_id continuous_const)
      le ⟨x,h⟩).ne (avg.trans (H.column_avg hp hq hf y).symm)

lemma rare_eq {u : ℝ} {m : Mean G} (rare : K.Rare u m)
    (hp : 0 < p) (hq : 0 < q) (hf : NTest (allowed p q) f)
    (hf' : NTest (allowed p (Real.exp u * q)) f)
    (avg : avgTest p q f = avgTest p (Real.exp u * q) f) (x y : G) :
    m.expect (fun g => K.score p q f x (g*y)) = K.score p (Real.exp u * q) f x y :=
  H.tight hp (mul_pos (Real.exp_pos _) hq) hf'
    (H.cavg hp hq hf m y)
    (fun z => rare p q hp hq f hf hf' z y) ((H.avg_gauge hp hq hf m y).trans avg) x

lemma two_eq {a b t : ℝ} {l r : Mean G} (two : K.TwoChange a b t l r)
    (ha : 0 < a) (hb : 0 < b) (hp : 0 < p) (hq : 0 < q)
    (lft : NTest (allowed p (a*q)) f) (mid : NTest (allowed p q) f)
    (rgt : NTest (allowed p (b*q)) f)
    (avg : (1-t)*avgTest p (a*q) f + t*avgTest p (b*q) f = avgTest p q f)
    (x y : G) :
    (1-t) * l.expect (fun g => K.score p (a*q) f x (g*y)) +
      t * r.expect (fun g => K.score p (b*q) f x (g*y)) = K.score p q f x y := by
  refine H.tight hp hq mid ?_ (fun z => two p q hp hq f lft mid rgt z y) ?_ x
  · exact (continuous_const.mul (H.cavg hp (mul_pos ha hq) lft l y)).add
      (continuous_const.mul (H.cavg hp (mul_pos hb hq) rgt r y))
  · rw [Mean.expect_add, Mean.expect_const_mul, Mean.expect_const_mul,
      H.avg_gauge hp (mul_pos ha hq) lft, H.avg_gauge hp (mul_pos hb hq) rgt, avg]

end Good

end Kernel

namespace Kernel

open Set Filter Topology _root_.MeasureTheory

attribute [local irreducible] score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {K : Kernel D G} {E : Experiments D}
open scoped Analysis.Langlands.Frobenius

variable {p q r t : ℝ} {f : D → ℝ}

namespace Good

variable (H : K.Good E) (X : UDual G)

include H

variable [RowPW G]
variable [T2Space G]

lemma extract_rare (h : Right p q f) (M : X.Mat) {m : Mean G}
    (ht : 0 ≤ t) (hr : K.Rare t m) :
    tr X (K.coeff X p q f * M) • matrix X m =
      tr X (K.coeff X p (Real.exp t*q) f * M) • 1 := by
  have e := h.exp ht
  have w := H.rare_eq hr h.fst h.snd h.test e.test (h.avg.trans e.avg.symm)
  have v := H.extract_avg X h.fst h.snd h.test M m
    (continuous_id (X := G))
  simp only [id_eq,w,H.extract_score X e.fst e.snd e.test] at v
  exact v.symm

lemma rare_coeff (h : Right p q f) {m : Mean G}
    (ht : 0 ≤ t) (hr : K.Rare t m) :
    K.coeff X p (Real.exp t*q) f = tr X (matrix X m) • K.coeff X p q f := by
  refine tr_ext X fun M => ?_
  have e := congrArg (tr X) (H.extract_rare X h M ht hr)
  rw [tr_smul_one, map_smul, smul_eq_mul] at e
  rw [smul_mul_assoc,map_smul,smul_eq_mul,← e]; exact mul_comm _ _

end Good
end Kernel

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
