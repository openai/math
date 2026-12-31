module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Raw
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Peel
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Window
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Tapering

Cooling a shifted list. To compute exact grades we need strict
intersection with scalar layers. The hard inequality is to bound
the grade of raw ∧ c(t) from below; approximate this using extra rows
with taper (energy affine, temperature asymptotic to t). The extra
rows may require bigger nodes, hence an edge interpolation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter

namespace Hub

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {l : ℕ}
    {A : Node p} {R : ℝ} {H : Hub B p} {s : Sheetlet}

lemma Uses.mono {w : Sheetlet} (u : Uses H A R s) (v : Uses H A R w)
    (sub : s.rows ⊆ w.rows) :
    H.raw A l R w ≤ H.raw A l R s :=
  le_by fun _ _ hx => u.reason hx _ (fun _ k _ h => v.speak (sub k) h)
    (fun _ _ a b => a.add b)

lemma Uses.unshifted {g} {b : Beam g} (u : Uses H A R s) (k : ⟨0,g,b⟩ ∈ s.rows) :
    H.raw A l R s ≤ H.query A l R g := by
  have v : Uses H A R (W.lone b) := ⟨fun _ h => u.valid _ ((Finset.mem_singleton.mp h).symm ▸ k)⟩
  rw [← v.lone]
  exact v.mono u (Finset.singleton_subset_iff.mpr k)

lemma Uses.inject {g t} (u : Uses H A R s) (hr : 0 < R)
    (ht : 0 ≤ t) (b : Beam g)
    (he : ∀ i : Fin l, TopLE (film p R g i) t) (i : Fin l) :
    H.q A (film p R (jaw p s) i ⊓ film p R g i) ≤
      front (H.raw A l R s ⊓ Em.c _ _ t) i := by
  obtain ⟨D,e,v,k⟩ := ((ev_edge A).and ((H.ev_uses hr s).and (H.ev_valid hr b))).exists
  let w := s.add ⟨0,g,b⟩
  open scoped Classical in
    have vw : Uses H D R w := ⟨by
      intro _ h; rcases Finset.mem_insert.mp h with rfl|h
      exact k
      exact v.valid _ h⟩
  open scoped Classical in
    have le : H.raw D l R w ≤ H.raw D l R s ⊓ Em.c _ _ t := by
      refine le_inf (v.mono vw (Finset.subset_insert ..))
        ((vw.unshifted (Finset.mem_insert_self ..)).trans ?_)
      rw [← B.shade_const]
      exact k.shade (.const t) he (.of_forall fun _ => ht)
  refine ((u.rises v e).collar ht).lower
    (le_inf (u.built l).sheet.floor (Em.c_le_c _ _ ht)) i ?_ ?_
  · exact ((u.built l).sheet.fit i).inf (b.frame p hr i)
  · have q := (vw.built l).sheet.grade i
    simp only [w,jaw_add,fee,Nat.cast_zero,zero_mul,rate_zero,add_zero,film,lit_inf,lit_pos] at q
    exact q.ge.trans (front_mono le i)

open MeasureTheory Topology

lemma Uses.loosen (u : Uses H A R s) (hr : 0 < R) {t : ℝ} (ht : 0 ≤ t) (l : ℕ) :
    Sheet H A (fun i => peel t (film p R (jaw p s) i)) (loosen t (H.raw A l R s)) := by
  apply (u.built l).sheet.loosen ht
  intro i
  refine em_eq_of_rk (le_inf (front_mono inf_le_left i)
    ((front_mono inf_le_right i).trans (front_c ..).le)) ?_
  have hn : ∀ᵐ _ ∂ω, 0 ≤ t := .of_forall fun _ => ht
  let f := film p R (jaw p s) i
  have hf := (u.built l).sheet.fit i
  have e : H.q A f ⊓ Em.c B.geo (labOf _) t = H.q A (collar f (fun _ => t)) := by
    rw [(H.glass A).collar_window hf (reg_const _) hn, B.shade_const]
  rw [(u.built l).sheet.grade,e,H.rank (hf.collar (reg_const _) hn)]
  obtain ⟨a,-,ha,al⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let g n := sharp (fun _ => t) (a n)
  have b n : Beam (g n) := .sharp (.const t) (ha n)
  let v n := f ⊓ film p R (g n) i
  have hv n := hf.inf ((b n).frame p hr i)
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence f (F := v)
    (fun n => (hv n).meas.aestronglyMeasurable) hf.integrable ?_ ?_) (.of_forall fun n => ?_)
  · intro n
    filter_upwards [(hv n).nonneg] with _ h
    rw [Real.norm_of_nonneg h]
    exact min_le_left ..
  · refine .of_forall fun x => ?_
    by_cases h : radius x ≤ R
    · apply tendsto_const_nhds.min
      simp only [film,g,lit_sharp,blade_apply _ _ h]
      simpa [ht] using! ((((al.const_mul ((p:ℝ)^i.val)).div_const (radius x)).const_sub t).max
        (tendsto_const_nhds (x := (0:ℝ))))
    · simp [v,f,film,lit_apply,h,collar,ht]
  · rw [← H.rank (hv n)]
    apply rk_strictMono.monotone (u.inject hr ht (b n) _ i)
    intro j
    rw [film,lit_sharp]
    refine .of_forall fun x => ?_
    by_cases h : radius x ≤ R
    · rw [blade_apply _ _ h]
      exact max_le (sub_le_self _ (div_nonneg (mul_nonneg (by positivity) (ha n).le)
        (radius_pos _).le)) ht
    · rw [blade_zero _ _ h]
      exact ht


lemma loosen_signal (H : Hub B p) (l) (hr : 0 < R) (s : Sheetlet) {t : ℝ} (ht : 0 ≤ t) :
    Signal H (fun i => peel t (film p R (jaw p s) i)) (fun A => loosen t (H.raw A l R s)) :=
  ⟨(H.ev_uses hr s).mono fun _ u => u.loosen hr ht l, (H.raw_signal l hr s).rises.mono
    fun _ h => h.mono fun _ k e => (k e).loosen ht⟩

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
