module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.DisplacementBench
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.EnvelopeCompare
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain

/-!
# Uniform displacement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Topology
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level)


namespace Sweep.Sound

variable {L} {s : L.Sweep} (hs : s.Sound)
include hs

theorem strict : s.Strict := by
  intro A C f hf x hx
  refine ⟨s.jet.rat hf, ?_⟩
  rw [Bundle.obsDefect, x.toPoint.iso (s.jet.lossIso hf)]
  have := hf.domainTorsion
  exact hs.point _ x fun z hz => (hx z hz).eq

variable [SlopeKit B.R] [Spot B.R]

theorem jet_test [L.CompactLaws] (x : L.CompactPt)
    {A C : L.H.Bundle} {f} (hf : A.Rat C f)
    (h : ∀ g ∈ s.foot, (g • x).test.holds A C f 0) :
    (x.test.pull s.jet).holds A C f 0 :=
  (x.test_zero (s.jet.rat hf)).mpr <|
    hs.strict hf x.pt fun g hg => ((g • x).test_zero hf).mp (h g hg)

variable [TraceReading B.R]

theorem jet_readings (x : L.CompactPt) :
    (x.test.pull s.jet).Readings (fun t X => x.trace (s.jet.c X) t) :=
  x.test_readings.pull s.jet (hs.spectator x)


variable [L.CompactLaws] (x : L.CompactPt)

omit [TraceReading B.R] in
theorem jet_compare {u v : L.H.Isogeny} (c : ℝ)
    (hu : ∀ g ∈ s.foot, (g • x).test.Upper u c)
    (hv : ∀ g ∈ s.foot, (g • x).test.Lower v c) :
    (x.test.pull s.jet).Compare u v :=
  hs.jet_test x (u.inv_rat.tensor v.rat) fun g hg =>
    (g • x).test_basic.compare_of_bounds ((g • x).test_tensor) (hu g hg) (hv g hg) le_rfl

theorem jet_lower {u v : L.H.Isogeny} (c : ℝ) (pos : 0 < v.rank)
    (hu : ∀ g ∈ s.foot, (g • x).test.Lower u c)
    (hv : ∀ g ∈ s.foot, (g • x).test.Upper v c)
    {r} (h : x.test.Lower (s.jet.isogeny v) r) :
    x.test.Lower (s.jet.isogeny u) r := by
  rw [← DepthTest.pull_lower] at h ⊢
  exact (x.test_basic.pull _).lower_of_compare
    (hs.jet_readings x).depthSpectator pos (hs.jet_compare x c hv hu) h

theorem jet_upper {u v : L.H.Isogeny} (c : ℝ) (pos : 0 < v.rank)
    (hu : ∀ g ∈ s.foot, (g • x).test.Upper u c)
    (hv : ∀ g ∈ s.foot, (g • x).test.Lower v c)
    {r} (hr : 0 ≤ r) (h : x.test.Upper (s.jet.isogeny v) r) :
    x.test.Upper (s.jet.isogeny u) r := by
  rw [← DepthTest.pull_upper] at h ⊢

  exact (x.test_basic.pull _).upper_of_compare
    (hs.jet_readings x).depthSpectator pos (hs.jet_compare x c hu hv) hr h

end Sweep.Sound

namespace Bench

variable [L.CompactLaws] [SlopeKit B.R] [Spot B.R] [TraceReading B.R]
variable {L} {D : Set L.Sweep} (hb : L.Bench D)
include hb

open Set Filter


private theorem localEstimate {K : Set L.CompactPt}
    (inv : ∀ z : L.Z, MapsTo (z • ·) K K)
    {h : L.CompactPt → ℝ} (hc : ContinuousOn h K)
    (hn : ∀ x ∈ K, 0 ≤ h x)
    (z : L.Z) {η : ℝ} (he : 0 < η) (p) (hp : p ∈ K) :
    ∃ V ∈ 𝓝[K] p, ∃ U ∈ 𝓝 z, ∃ δ > 0, ∀ s ∈ D, s.Thin U δ →
      ∀ x ∈ V, s.Estimate h z η (5 * η * z.scale) x := by
  let m := h (z • p)
  have hm : 0 ≤ m := hn _ (inv z hp)
  obtain ⟨W,hW,hw⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp <|
    hc _ (inv z hp) (Ioo_mem_nhds (sub_lt_self m he) (lt_add_of_pos_right m he))
  obtain ⟨U,hU,V,hV,hv⟩ := mem_nhds_prod_iff.mp <|
    (continuous_fst.smul continuous_snd).continuousAt (x := (z,p)) hW
  obtain ⟨U₁,hU₁,δ₁,hd₁,hu₁⟩ := hb.near p.label z
    (show 0 < m+2*η by linarith) (show _ < m+3*η by linarith)
  let a := max (m-3*η) η
  obtain ⟨U₂,hU₂,δ₂,hd₂,hu₂⟩ := hb.near p.label z
    (show 0 < a from he.trans_le (le_max_right ..)) (lt_add_of_pos_right _ he)

  refine ⟨K ∩ (V ∩ {x | x.label = p.label}), inter_mem_nhdsWithin _
      (inter_mem hV ((CompactPt.isOpen_label p.label).mem_nhds rfl)),
    U ∩ U₁ ∩ U₂, inter_mem (inter_mem hU hU₁) hU₂,
    min δ₁ δ₂, lt_min hd₁ hd₂, ?_⟩
  rintro s hs ht x ⟨hk,hx,hl⟩ u
  have close (g : L.Z) (hg : g ∈ U) :
      h (g • x) ∈ Ioo (m-η) (m+η) :=
    hw ⟨hv (a := (g,x)) ⟨hg,hx⟩,inv g hk⟩
  obtain ⟨hlo,hhi⟩ := close z (mem_of_mem_nhds hU)
  have scale : ∀ {a b}, a ≤ b → z.scale * a ≤ z.scale * b :=
    fun h => mul_le_mul_of_nonneg_left h z.scale_pos.le
  have same (g : L.Z) : (g • x).label = p.label := by rw [CompactPt.label_smul]; exact hl
  constructor
  · intro hlow
    rcases le_total m (4*η) with hm₁|hm₂
    · apply x.test_basic.lower_mono (x.test_basic.lower_zero _)
      linarith [scale (show h (z • x) ≤ 5*η by linarith)]
    obtain ⟨v,pos,hv,hj⟩ := hu₂ s hs
      (ht.mono inter_subset_right (min_le_right ..))
    have ha : a = m-3*η := max_eq_left (by linarith)

    have lo := (hb.sound s hs).jet_lower x (a+η) pos (u := u)
      (fun g hg => (g • x).test_basic.lower_mono (hlow g hg) (by
        linarith [(close g (ht.1 hg).1.1).1]))
      (fun g _ => hv.upper _ (same g)) (hj.lower x hl)
    apply x.test_basic.lower_mono lo
    linarith [scale (show h (z • x) ≤ a + 5*η by linarith)]
  · intro hupp
    obtain ⟨v,pos,hv,hj⟩ := hu₁ s hs
      (ht.mono (fun _ h => h.1.2) (min_le_left ..))
    have hi := (hb.sound s hs).jet_upper x (m+2*η) pos (u := u)
      (fun g hg => (g • x).test_basic.upper_mono (hupp g hg) (by
        linarith [(close g (ht.1 hg).1.1).2]))
      (fun g _ => hv.lower _ (same g))
      (mul_nonneg z.scale_pos.le (by positivity))
      (hj.upper x hl)
    apply x.test_basic.upper_mono hi
    linarith [scale (show m+3*η ≤ h (z • x) + 5*η by linarith)]


theorem displaces : L.Displaces D where
  strict s hs := (hb.sound s hs).strict
  uniform {K} hk inv {h} hc hn z {ε} he := by
    obtain ⟨η,hη,rfl⟩ : ∃ η > 0, ε = 5 * η * z.scale :=
      ⟨ε / z.scale / 5, by have := z.scale_pos; positivity,
        by have := z.scale_ne_zero; field_simp⟩
    let p := fun S : Set L.CompactPt =>
      ∃ U ∈ 𝓝 z, ∃ δ > 0, ∀ s ∈ D, s.Thin U δ →
        ∀ x ∈ S, s.Estimate h z η (5 * η * z.scale) x
    have good : p K := by
      refine hk.induction_on ?_ ?_ ?_ ?_
      · exact ⟨_,univ_mem,_,hη,fun _ _ _ _ h => h.elim⟩
      · rintro _ _ h ⟨U,hU,δ,hd,t⟩
        exact ⟨U,hU,δ,hd,fun s hs ht x hx => t s hs ht x (h hx)⟩
      · rintro _ _ ⟨U,hU,a,ha,t⟩ ⟨V,hV,b,hb,t'⟩
        refine ⟨_,inter_mem hU hV,_,lt_min ha hb,fun s hs ht x hx => ?_⟩
        rcases hx with h|h
        · exact t s hs (ht.mono inter_subset_left (min_le_left ..)) x h
        · exact t' s hs (ht.mono inter_subset_right (min_le_right ..)) x h
      · exact hb.localEstimate inv hc hn z hη

    obtain ⟨U,hU,a,ha,t⟩ := good
    refine ⟨U,hU,_,lt_min ha hη,fun s hs ht x hx u => ?_⟩
    obtain ⟨lo,hi⟩ := t s hs (ht.mono le_rfl (min_le_left ..)) x hx u
    have he := min_le_right a η
    exact ⟨fun h => lo fun g hg => (g • x).test_basic.lower_mono (h g hg) (by linarith),
      fun h => hi fun g hg => (g • x).test_basic.upper_mono (h g hg) (by linarith)⟩

end Bench
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
