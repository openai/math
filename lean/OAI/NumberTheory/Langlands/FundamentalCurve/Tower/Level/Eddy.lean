module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Office

/-!
# Slot wagers from profile margins
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections ED Filter _root_.Topology TimeGroup
variable {B : Base} {T : Tower B}
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}

variable {a b : Pattern (TimeGroup q.G)} {f : ℕ → Profile q.G}

private lemma tight (h : l.Tip f 1) {P : TimeGroup q.G × ℝ → Prop}
    (k : ∀ᶠ p in 𝓝 (1,0), P p) :
    ∀ᶠ n in atTop, ∀ x, 0 < f n x → P (x,f n x) := by
  rw [nhds_prod_eq] at k
  obtain ⟨s,hs,u,hu,e⟩ := mem_prod_iff.mp k
  obtain ⟨d,p,m⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [h.support s hs,h.thin d p] with n hs hd
  intro x hx
  exact e ⟨hs hx.ne',m (by simpa [Metric.mem_ball,abs_of_pos hx] using hd x)⟩

private lemma erode (h : l.Tip f 1) (ha : a.IsProfile) (hb : b.IsProfile) (m : a.Margin b) :
    ∀ᶠ n in atTop, Contact.Erodes (f n) a.toProfile b.toProfile := by
  let P (p : TimeGroup q.G × ℝ) (y : TimeGroup q.G) :=
    p.2 + a y / p.1.scale < b (p.1*y)
  have e : ∀ᶠ p in 𝓝 (1,0), ∀ y ∈ a.carrier, P p y := by
    refine a.isCompact.eventually_forall_of_forall_eventually fun y hy => ?_
    exact (isOpen_lt (continuous_fst.snd.add
      ((ha.cutoff.continuous.comp continuous_snd).div
        (continuous_scale.comp continuous_fst.fst) (fun _ => scale_pos _ |>.ne')))
      (hb.cutoff.continuous.comp (continuous_fst.fst.mul continuous_snd))).mem_nhds
      (show P (1,0) y by simpa [P] using m y hy)
  exact (tight h e).mono fun n k x y p q =>
    le_of_lt (k x p y (Pattern.mem_carrier q))

private lemma cap (h : l.Tip f 1) (ha : a.IsProfile) (hb : b.IsProfile) (m : a.Margin b) :
    ∀ᶠ n in atTop, Contact.Caps (f n) a.toProfile b.toProfile := by
  let P (p : TimeGroup q.G × ℝ) (y : TimeGroup q.G) :=
    p.1.scale * (p.2 + a y) < b (p.1⁻¹*y)
  have e : ∀ᶠ p in 𝓝 (1,0), ∀ y ∈ a.carrier, P p y := by
    refine a.isCompact.eventually_forall_of_forall_eventually fun y hy => ?_
    exact (isOpen_lt ((continuous_scale.comp continuous_fst.fst).mul
      (continuous_fst.snd.add (ha.cutoff.continuous.comp continuous_snd)))
      (hb.cutoff.continuous.comp (continuous_fst.fst.inv.mul continuous_snd))).mem_nhds
      (show P (1,0) y by simpa [P] using m y hy)
  filter_upwards [tight h e] with n k
  intro x y p q
  have v := k x p (x*y) (Pattern.mem_carrier q)
  exact le_of_lt (by simpa [P] using v)

variable {L : T.Level}

public lemma wager (s : L.Studio l) {c : Pattern (TimeGroup q.G)} {S : Set L.Z}
    (h : l.Tip f 1) (ha : a.IsProfile) (hb : b.IsProfile) (hc : c.IsProfile)
    (ab : a.Margin b) (bc : b.Margin c) (g : l.Badge b.toProfile)
    (m : (c.pull (projOfLE s.le)).carrier ⊆ S) :
    ∀ᶠ n in atTop, s.Wager (f n) b.toProfile S a c := by
  filter_upwards [erode h ha hb ab,cap h hb hc bc] with n e k
  refine ⟨⟨h.ok n,(h.regular n).2⟩,g,h.pos n,e,k,hc,fun z hz => ?_⟩
  let y := TimeGroup.map (projOfLE s.le) z
  ext x
  change min (f n (x*y⁻¹)) (b x) = 0
  refine le_antisymm ?_ (le_min ((f n).nonneg _) (b.nonneg _))
  by_contra! hx
  obtain ⟨p,qx⟩ := lt_min_iff.mp hx
  have r : 0 < b (x*y⁻¹*y) := by rw [inv_mul_cancel_right]; exact qx
  have v : 0 < c y := lt_of_lt_of_le
    (mul_pos (scale_pos _) (add_pos p r)) (k _ _ p r)
  exact hz (m (Pattern.mem_carrier v))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
