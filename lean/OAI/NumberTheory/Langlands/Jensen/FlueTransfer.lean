module

public import OAI.NumberTheory.Langlands.Jensen.Relay
public import OAI.NumberTheory.Langlands.Jensen.PrimitiveWorks.Primitive
import OAI.NumberTheory.Langlands.BLine.Limits
import OAI.NumberTheory.Langlands.BLine.PSHBasic
import OAI.NumberTheory.Langlands.TestsBasic
import OAI.NumberTheory.Langlands.LMS.Basic

/-!
# Transfer through a flue

The negative orientation of the sample test passes to the limit
when given lifts of target generators and a valid flue. If target
has convolution law, this suffices to recover all Jensen tests
there by the primitive criterion, so even new testers after the
limit are allowed. The source tests need not themselves be for
joint markings (e.g., can be for negative signed families).
-/

public section

namespace OAI.NumberTheory.Langlands.Jensen

open BLine Filter Set Topology Rack

universe u v

variable {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K]
  {U V : Set (BLine K)} {J : Type*} {F : Filter J}

namespace FlueTransfer

variable {C : J → Ac} [∀ j, Tensor (C j)] [∀ j, Rows (C j)]
  {S : ∀ j, LMS (C j)} {A B : ∀ j, Row (C j)}
  {x : ∀ j, K → S j (A j)} {y : ∀ j, K → S j (B j)}

lemma stable_mul (hx : StableAlong F U x) (hy : StableAlong F U y) :
    StableAlong F U (fun j z => (S j).mul (x j z) (y j z)) := by
  have lip (j) (s s' : S j (A j)) (t t' : S j (B j)) :
      rdist ((S j).mul s t) ((S j).mul s' t') ≤ rdist s s' + rdist t t' := by
    simpa [rdist] using rdist_triangle ((S j).mul s t) ((S j).mul s' t) ((S j).mul s' t')
  constructor
  · intro z hz
    apply squeeze_zero (fun _ => rdist_nonneg ..) (fun _ => lip ..)
    simpa only [add_zero] using (hx.equi z hz).add (hy.equi z hz)
  · intro p hp
    obtain ⟨M,hM⟩ := hx.bound p hp
    obtain ⟨N,hN⟩ := hy.bound p hp
    use M+N
    filter_upwards [hM,hN] with a ha hb
    exact le_trans (by simpa using lip _ (x _ _) 0 (y _ _) 0) (add_le_add ha hb)

variable [IsAlgClosed K]

lemma stable_shift (hx : StableAlong F U x) (h : V ⊆ U)
    {f} (hf : HarmOn V f) :
    StableAlong F V (fun j z => shift (x j z) (f z)) := by
  have lip (j) (s t : S j (A j)) (a b : ℝ) :
      rdist (shift s a) (shift t b) ≤ rdist s t + |a - b| := by
    simpa [rdist_shift_shift_self] using rdist_triangle (shift s a) (shift t a) (shift t b)
  constructor
  · intro z hz
    apply squeeze_zero (fun _ => rdist_nonneg ..) (fun _ => lip ..)
    have tf := (hf _ hz).tendsto
    rw [cn_pt, (hf _ hz).extend_pt] at tf
    simpa only [Function.comp_apply, sub_self, abs_zero, add_zero] using
      (hx.equi z (h hz)).add ((tendsto_const_nhds (x := f z)).sub (tf.comp tendsto_snd)).abs
  · intro p hp
    obtain ⟨M,hM⟩ := hx.bound p (h hp)
    obtain ⟨N,hN⟩ := (hf _ hp).boundedAt
    use M+N
    filter_upwards [hM,tendsto_snd.eventually hN] with a ha hb
    simpa using (lip _ _ 0 _ 0).trans (add_le_add ha (by simpa using hb))

lemma gap_wpsh [CompleteSpace K] [F.NeBot] (hx : StableAlong F U x)
    {w : ∀ j, S j (A j)} {c : ℝ} (hc : 0 ≤ c) {f : K → ℝ}
    {p : BLine K} (hU : U ∈ 𝓝 p)
    (h : ∀ᶠ j in F, WPSHOn U (fun z => gap (w j) (x j z)))
    (hb : ∃ N, ∀ᶠ j in F, c * gap (w j) 0 ≤ N)
    (hf : ∀ z, pt z ∈ U → Tendsto (fun j => c * gap (w j) (x j z)) F (𝓝 (f z))) :
    WPSHAt p f := by
  refine wpshAt_of_tendsto hU (h.mono fun _ hj => hj.const_mul hc) ?_ ?_
  · obtain ⟨N,hN⟩ := hb
    obtain ⟨M,hM⟩ := hx.bound p (mem_of_mem_nhds hU)
    use N + c*M
    filter_upwards [hM,tendsto_fst.eventually hN] with a ha hn
    rw [abs_of_nonneg (mul_nonneg hc (gap_nonneg ..))]
    refine (mul_le_mul_of_nonneg_left (gap_triangle _ 0 _) hc).trans ?_
    rw [mul_add]
    exact add_le_add hn (mul_le_mul_of_nonneg_left ((gap_le_rdist ..).trans
      ((rdist_comm ..).trans_le ha)) hc)
  · intro z hz
    rw [tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero (fun _ => dist_nonneg)
      (g := fun a => c * rdist (x a.1 z) (x a.1 a.2) + dist (c * gap (w a.1) (x a.1 z)) (f z))
    · intro a
      refine (dist_triangle ..).trans (add_le_add ?_ le_rfl)
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg hc]
      apply mul_le_mul_of_nonneg_left _ hc
      rw [abs_sub_le_iff]
      constructor
      · exact (sub_le_iff_le_add'.mpr (gap_triangle ..)).trans (gap_le_rdist ..)
      · rw [rdist_comm]
        exact (sub_le_iff_le_add'.mpr (gap_triangle ..)).trans (gap_le_rdist ..)
    · simpa only [Function.comp_apply, mul_zero, add_zero] using
        ((hx.equi z hz).const_mul c).add
          (tendsto_iff_dist_tendsto_zero.mp ((hf z hz).comp tendsto_fst))

end FlueTransfer

variable {I : Type*} {D : I → Ac} [∀ i, Tensor (D i)] [∀ i, Rows (D i)]
  {σ : J → I} {S : ∀ j, LMS (D (σ j))}
  {C : Ac.{u}} [Tensor C] [Rows C] {T : LMS C}
  {r : Flue F σ S T} {g : ∀ j, Gens (S j) K} {h : Gens T K}
  {c : ℝ}

namespace Flue.Valid

private lemma word_lift (vr : r.Valid c) (hl : r.Lifts U g h)
    {A} {u : K → T A} (hu : Jensen.Word T h u) :
    ∃ (B : _) (k : r.Link B A) (x : ∀ j, K → S j (B (σ j))),
      (∀ᶠ j in F, Jensen.Word (S j) (g j) (x j)) ∧
      (∀ z, pt z ∈ U → r.Rel k (fun j => x j z) (u z)) ∧
      StableAlong F U x := by
  induction hu with
  | var hu =>
    obtain ⟨B,k,x,hx,rx,sx⟩ := (hl hu).witness
    exact ⟨B,k,x,hx.mono (fun _ hj => .var hj),rx,sx⟩
  | mul _ _ iu iv =>
    obtain ⟨B,k,x,hx,rx,sx⟩ := iu
    obtain ⟨B',k',y,hy,ry,sy⟩ := iv
    obtain ⟨l,h⟩ := vr.mul k k'
    refine ⟨_,l,_,?_,fun z hz => h (rx z hz) (ry z hz),
      FlueTransfer.stable_mul (S := S) sx sy⟩
    filter_upwards [hx,hy] with j hj hj'
    exact hj.mul hj'


variable [IsAlgClosed K] [CompleteSpace K] [F.NeBot]

lemma sampleTestOn (vr : r.Valid c) (hU : IsOpen U)
    (hg : ∀ᶠ j in F, SampleTestOn (S j) U (g j) .neg)
    (hl : r.Lifts U g h) :
    SampleTestOn T U h .neg := by
  intro A u hu a ha
  obtain ⟨B,k,x,hx,rx,sx⟩ := vr.word_lift hl hu
  obtain ⟨w,hw,rw⟩ : ∃ w, (∀ j, Anchor (pt ⁻¹' U) .neg (x j) (w j)) ∧ r.Rel k w a := by
    induction ha with
    | sample hz t => exact ⟨_,fun _ => .sample hz (t/c),vr.sh (rx _ hz) t⟩
    | bound _ _ ia ib =>
      obtain ⟨_,pa,qa⟩ := ia
      obtain ⟨_,pb,qb⟩ := ib
      exact ⟨_,fun j => .bound (pa j) (pb j),vr.inf qa qb⟩
  intro p hp f hf
  let V := U ∩ {q | HarmAt q f}
  have hV : V ∈ 𝓝 p := inter_mem (hU.mem_nhds hp) hf.eventually
  have hv : V ⊆ U := inter_subset_left
  have hs : HarmOn V (fun z => f z / c) := by
    simpa only [div_eq_inv_mul] using (show HarmOn V f from fun _ h => h.2).const_mul (c⁻¹)
  have sx' := FlueTransfer.stable_shift sx hv hs
  refine FlueTransfer.gap_wpsh sx' (w := w) vr.pos.le hV ?_ ?_
    (fun z hz => vr.tends rw (vr.sh (rx z (hv hz)) _))
  · filter_upwards [hx,hg] with j hj htest
    exact fun _ hq => htest hj (hw j) _ (hv hq) (hs _ hq)
  · obtain ⟨N,hN⟩ := exists_gt (gap a 0)
    exact ⟨N,(vr.tends rw (vr.zero k)).eventually (ge_mem_nhds hN)⟩

variable [PrimitiveWorks.{u,v}]

lemma on_of_test (vr : r.Valid c) (hc : T.Convolution) (hU : IsOpen U)
    (hg : ∀ᶠ j in F, SampleTestOn (S j) U (g j) .neg)
    (hl : r.Lifts U g h) :
    On T U h :=
  PrimitiveWorks.on hc hU (fun hx => (hl hx).tame) (fun hx => (hl hx).rank)
    (vr.sampleTestOn hU hg hl)

lemma on (vr : r.Valid c) (hc : T.Convolution) (hU : IsOpen U)
    (hg : ∀ᶠ j in F, On (S j) U (g j)) (hl : r.Lifts U g h) :
    On T U h :=
  vr.on_of_test hc hU (hg.mono fun _ hj => hj.sampleTestOn .neg) hl

end Flue.Valid
end OAI.NumberTheory.Langlands.Jensen
