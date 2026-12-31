module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chord
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Cloud
public import OAI.NumberTheory.Langlands.AR.Room.SolarWindow
public import OAI.NumberTheory.Langlands.Compress.Local.LocalCompress
import OAI.NumberTheory.Langlands.PrismBelow
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.BTMetric
import OAI.NumberTheory.Langlands.Score.ScoreBounds

/-!
# Resonance after horizontal projection

Start from a fixed search output (one width, one place). Given horizontal
quotients, assume the kernel can be reached as support of a recognized
peak; so can a complement. Transfer solar equations for certified pairs
of scores at quotient-level.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
open _root_.Filter Topology

variable {I : Type} {n : I → ℝ} {R S : AR n} {s : R.Stationary} {s' : S.Stationary}
  {v : I} {x y : R.C} {x' y' : S.C}
  {C : Compress (R.degree x) (S.degree x')}
  {P : R.Room s v x} {P' : S.Room s' v x'}

/-- Data sufficient to relay to horizontal quotients. -/
public structure Relay (_ : C.Local P.prism P'.prism)
    (Q : R.Room s v y) (Q' : S.Room s' v y')
    (p : Mor x y) (q : Mor x' y') : Prop where
  flat : R.Flat
  flat' : S.Flat
  epic : (R.gen.map p).Epic
  epic' : (S.gen.map q).Epic
  mean : P.MeanLaw
  mean' : P'.MeanLaw
  small : Q.MeanLaw
  small' : Q'.MeanLaw
  ker : rk (R.gen.map p).ker = rk (S.gen.map q).ker
  head : ∃ a, C.Rec a ∧ a.gt 0 ≤ (R.gen.map p).ker ∧ (S.gen.map q).ker ≤ (C.S a).gt 0
  tail : ∃ a, C.Rec a ∧ IsCompl (R.gen.map p).ker (a.gt 0)

namespace Relay

open Langlands

variable {r : C.Local P.prism P'.prism}
  {Q : R.Room s v y} {Q' : S.Room s' v y'} {p : Mor x y} {q : Mor x' y'}
  (b : Relay r Q Q' p q)
  {f g h : Score (Sb (R.gen y))} {f' g' h' : Score (Sb (S.gen y'))}



include b

private lemma fades_solar {T : ℝ} (hT : 0 ≤ T)
    (hf : Cert C (R.gen.map p) (S.gen.map q) f f')
    (hz : 0 ≤ f) (hz' : 0 ≤ f') :
    Fades atTop (P'.prism.send ((S.gen.map q).canopy T f'))
      (fun N => r.R T (P.prism.send ((R.gen.map p).canopy N f))) := by
  refine P'.prism.fades_send ((S.gen.map q).canopy_range hz' hT)
    (Eventually.of_forall fun _ => (r.range hT _).1) ?_
  obtain ⟨a,ha,hk,hk'⟩ := b.head
  intro t ht
  refine ⟨_, (fades_cloud hz t).mono
    (hf.canopy_le_cloud (hk'.trans (le_cloud_of_head ha hk hz t))), ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with N hN
  have hh := (R.gen.map p).canopy_range hz hN
  have hb := C.inRange hh
  have hs := P'.prism.sends_bounded hb.bounded
  refine le_trans ?_ (r.lower hT hh.bounded hh.1)
  exact le_inf ((hs.strip_le _ _).trans (sup_le le_rfl (hs.bounds hb).1))
    ((P'.prism.strip_le ht.1.le _).trans (shift_mono le_rfl ht.2.le))

private lemma converges
    (hf : Sync (Cert C (R.gen.map p) (S.gen.map q)) f f')
    {T : ℝ} (hT : 0 ≤ T) (ht : f' ≤ .constant T) :
    Tendsto (fun N => r.R T (P.prism.send ((R.gen.map p).canopy N f))) atTop
      (𝓝 (P'.prism.send ((S.gen.map q).canopy T f'))) := by
  have hb := (S.gen.map q).canopy_range hf.nonneg' hT
  have hh := (P'.prism.sends_bounded hb.bounded).bounds hb
  rw [shift_zero] at hh
  refine (b.fades_solar hT hf.pair hf.nonneg hf.nonneg').tendsto_bt
    hh (Eventually.of_forall fun _ => r.range hT _) ?_
  obtain ⟨_,u,_,hu⟩ := hf.bounded
  obtain ⟨a,ha,hk⟩ := b.tail
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop u] with N hN hN'
  have h := r.clean hT ((R.gen.map p).canopy_range hf.nonneg hN) hN
    (b.flat.d_ker p) ha hk ((R.gen.map p).ker_le_ge_canopy f)
  rw [b.mean' _ hb.bounded, b.epic'.mean_canopy ht hf.bounded'.l2.l1]
  rw [P'.rk_zero, sub_zero, b.epic.mean_canopy (hu.trans (Score.constant_mono hN'))
    hf.bounded.l2.l1, hf.mean, b.ker] at h
  exact h.trans_eq (by ring)

omit b in
private lemma interp_iff {X : Type} [MetricSpace X] [CAT0 X]
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (u v w : X) :
    interp u v a = w ↔ dist w u = a * dist u v ∧ dist w v = (1-a) * dist u v := by
  constructor
  · rintro rfl
    exact ⟨dist_interp_left _ _ ha ha', dist_interp_right _ _ ha ha'⟩
  · rintro ⟨h₁,h₂⟩
    exact (eq_interp ha ha' h₁.le h₂.le).symm

omit b in
private lemma canopy_iff (hp : P.MeanLaw) (hq : Q.MeanLaw)
    (hs : R.Strict p) (he : (R.gen.map p).Epic)
    {a T : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hT : 0 ≤ T)
    (hf : f.InRange 0 T) (hg : g.InRange 0 T) (hh : h.InRange 0 T) :
    interp (P.prism.send ((R.gen.map p).canopy T f))
      (P.prism.send ((R.gen.map p).canopy T g)) a =
      P.prism.send ((R.gen.map p).canopy T h) ↔
      interp (Q.prism.send f) (Q.prism.send g) a = Q.prism.send h := by
  have := BT.cat P
  have := BT.cat Q
  rw [interp_iff ha ha', interp_iff ha ha',
    P.dist_canopy Q hp hq hs he hh hT hf,
    P.dist_canopy Q hp hq hs he hh hT hg,
    P.dist_canopy Q hp hq hs he hf hT hg]

private lemma sends_canopy_rk
    (hf : Sync (Cert C (R.gen.map p) (S.gen.map q)) f f')
    {T : ℝ} (hT : 0 ≤ T) (ht : f' ≤ .constant T) :
    rk (P'.prism.send ((S.gen.map q).canopy T f')) =
      rk (Q.prism.send f) + T * rk (S.gen.map q).ker := by
  rw [b.mean' _ ((S.gen.map q).canopy_range hf.nonneg' hT).bounded,
    b.small _ hf.bounded, b.epic'.mean_canopy ht hf.bounded'.l2.l1, hf.mean]

omit b in
private lemma bounded_event {L : Type} [CompleteLattice L] {f : Score L} (hf : f.Bounded) :
    ∀ᶠ T in atTop, f ≤ .constant T := by
  obtain ⟨_,u,_,hu⟩ := hf
  filter_upwards [eventually_ge_atTop u] with T hT using hu.trans (Score.constant_mono hT)

private lemma curve
    (hf : Sync (Cert C (R.gen.map p) (S.gen.map q)) f f')
    (hg : Sync (Cert C (R.gen.map p) (S.gen.map q)) g g')
    (hh : Sync (Cert C (R.gen.map p) (S.gen.map q)) h h')
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (e : interp (Q.prism.send f) (Q.prism.send g) a = Q.prism.send h) :
    interp (Q'.prism.send f') (Q'.prism.send g') a = Q'.prism.send h' := by
  have := BT.cat P'
  have := BTMetric.orderClosedTopology P'
  obtain ⟨T,hT,h₁,h₂,h₃⟩ := ((eventually_ge_atTop 0).and ((bounded_event hf.bounded').and
    ((bounded_event hg.bounded').and (bounded_event hh.bounded')))).exists
  apply (canopy_iff b.mean' b.small' (b.flat'.strict q) b.epic' ha ha' hT
    ⟨hf.nonneg',h₁⟩ ⟨hg.nonneg',h₂⟩ ⟨hh.nonneg',h₃⟩).mp
  apply eq_of_le_of_rk_ge
  · refine le_of_tendsto_of_tendsto
      ((b.converges hf hT h₁).interp (b.converges hg hT h₂) tendsto_const_nhds)
      (b.converges hh hT h₃) ?_
    filter_upwards [eventually_ge_atTop 0, bounded_event hf.bounded,
      bounded_event hg.bounded, bounded_event hh.bounded] with N hN H₁ H₂ H₃
    have e' := (canopy_iff b.mean b.small (b.flat.strict p) b.epic ha ha' hN
      ⟨hf.nonneg,H₁⟩ ⟨hg.nonneg,H₂⟩ ⟨hh.nonneg,H₃⟩).mpr e
    have F := (R.gen.map p).canopy_range hf.nonneg hN
    have G := (R.gen.map p).canopy_range hg.nonneg hN
    have H := (R.gen.map p).canopy_range hh.nonneg hN
    exact r.concave hT F.bounded F.1 G.bounded G.1 H.bounded H.1 a e'
  · rw [BT.rk_interp _ _ ha ha', b.sends_canopy_rk hf hT h₁, b.sends_canopy_rk hg hT h₂,
      b.sends_canopy_rk hh hT h₃, ← e, BT.rk_interp _ _ ha ha']
    exact le_of_eq (by ring)

public noncomputable def chord (b : Relay r Q Q' p q) :
    Chord Q.prism Q'.prism where
  mass := by
    have H : rk (⊤ : Sb (R.gen y)) + rk (R.gen.map p).ker = rk (⊤ : Sb (R.gen x)) := by
      simpa [Sb.rk_eq, b.epic.range] using (len _).sb_push_add (R.gen.map p) ⊤
    have H' : rk (⊤ : Sb (S.gen y')) + rk (S.gen.map q).ker = rk (⊤ : Sb (S.gen x')) := by
      simpa [Sb.rk_eq, b.epic'.range] using (len _).sb_push_add (S.gen.map q) ⊤
    rw [b.ker, ← C.mass, ← H'] at H
    exact add_right_cancel H
  cert := Cert C (R.gen.map p) (S.gen.map q)
  zero := Cert.constant b.epic' 0
  addConst h _ _ := h.addConst _
  sup := Cert.sup
  lub := Cert.lub
  send_eq hf hg e := by
    have := BT.cat Q
    have := BT.cat Q'
    simpa using b.curve hf hf hg (a := 0) le_rfl zero_le_one (by simpa)
  send_interp hf hg hh a e := by
    rw [← interp_clamp] at e ⊢
    exact b.curve hf hg hh (le_max_left ..) (max_le zero_le_one (min_le_right ..)) e

public lemma cert_chord : b.chord.cert = Cert C (R.gen.map p) (S.gen.map q) := by rfl

end Relay
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
