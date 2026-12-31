module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HostDensity
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Plant
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Conditions
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Unary.UnaryBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Debit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wired

/-!
# Desk background on a unary stage
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow Filter Topology Forms

variable {k : Type} [Field k]

lemma Forms.Desk.audit (X : Desk k) (h : X.s.HasDebit X.D)
    (hc : X.d.unitBills → TopologicalSpace.SeparableSpace X.A.Pt) : X.Audit := by
  obtain ⟨δ,hδ⟩ := h
  obtain ⟨S,hS,h⟩ : ∃ S : Set X.A.Pt, Dense S ∧ (X.d.unitBills → S.Countable) := by
    by_cases t : X.d.unitBills
    · obtain ⟨S,hs,hd⟩ := (hc t).exists_countable_dense
      exact ⟨_,hd,fun _ => hs⟩
    · exact ⟨_,dense_univ,fun h => (t h).elim⟩
  refine ⟨S,fun p => δ p, h, fun _ _ => hδ.nonneg _, fun x hx hz =>
    ⟨hx,fun p => ((hδ.strict hx).mpr ?_).2⟩, fun _ _ _ => hδ.move _ _,
      fun p x a b hx _ _ h => hδ.bound _ x a b hx (fun i j => (h i j).strictAt _)⟩
  exact closure_minimal (t := {p | δ p x = 0}) (fun p hp => hz ⟨p,hp⟩)
    (isClosed_eq (hδ.continuous hx) continuous_const) (hS p)

namespace Shadow.Stage.Unary

variable {G : Ground} {A : Arena G} {W : Wires A k}
  {P : Pool W.Live} {d : Model k P} {s : Scores A d.R}
  {M : Type} {B : Stage (fun _ : M => d)} {pose : G.Z → M}
  (u : B.Unary s pose)

include u

lemma bg_injective {I} {x y} (hx : x ∈ B.bg I) (hy : y ∈ B.bg I)
    (e : x (pose 1) = y (pose 1)) : x = y := by
  funext a
  obtain ⟨z,rfl⟩ := u.pose_bijective.surjective a
  rw [(u.bg_iff.mp hx).2.2 z, (u.bg_iff.mp hy).2.2 z, e]

variable [W.Laws] [s.Play d]
  {F : W.Frame d} (good : F.Good s)
include good

lemma closed_chart {I} {x} (hx : x ∈ d.onWord I) (hr : s.rat x)
    (y : ℕ → B.Chart) (hy : ∀ n, y n ∈ B.word I)
    (hl : Tendsto (fun n => s.rank (B.read (pose 1) (y n) - x)) atTop (𝓝 0)) :
    ∃ z ∈ B.word I, B.read (pose 1) z = x := by
  have hs := good.word_closed hx hr _ (fun n => ⟨Obs.supp (hy n) _,u.strict _⟩) hl
  have h : B.Obs I (u.family x) := by
    refine ⟨u.family_bg hs hx,fun a t y' hg => s.commute_of_rank_limit
      (fun n => Obs.accept (hy n) a t y' hg) ?_⟩
    obtain ⟨z,rfl⟩ := u.pose_bijective.surjective a
    refine hl.congr fun n => ?_
    rw [u.family_pose]
    change _ = s.rank (B.read (pose z) _ - _)
    rw [u.read_pose _ z, ← s.tr_sub z (u.rat _) hr, s.rank_tr z (s.rat_sub (u.rat _) hr)]
  exact ⟨_,h.chart_mem,u.family_one hr⟩

lemma background (e : Deco (CommAlgCat.of k B.Chart)) :
    (Desk.onWires B (pose 1) s e).Background where
  inj := u.bg_injective
  rat h := (u.bg_iff.mp h).1.rat
  fromStrict hx hs := ⟨_,u.family_bg hs hx,u.family_one hs.rat⟩
  clear := ⟨fun _ => 1,fun _ => ⟨isUnit_one,u.strict 1⟩, fun x => ⟨0,u.strict _⟩⟩
  closed y hx hr hy hl := by
    obtain ⟨z,_,hz⟩ := u.closed_chart good hx hr y (fun n => (hy n).1) hl
    exact ⟨z,hz,u.strict z⟩
  lsc y _ hx _ hy hl := (good.word_lsc hx y hy hl).2

lemma pure_bg :
    F.Pure B (pose 1) (fun _ _ => W.score.Strict) where
  rat h := h.rat
  strict := id
  seq hx hy := W.seq.strict hx hy
  inj := u.bg_injective
  image w f := by
    rw [← (good.pres w).strict_iff]
    constructor
    · rintro ⟨_,hx,e⟩
      exact e ▸ (u.bg_iff.mp hx).1
    · intro h
      exact ⟨_,u.family_bg h (good.mem ..),u.family_one h.rat⟩
