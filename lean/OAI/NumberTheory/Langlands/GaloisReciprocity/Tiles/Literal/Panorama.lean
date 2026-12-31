module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal.Pane
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelHit

/-!
# Real exposures across a shot
-/

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal

open ArithmeticGeometry.Langlands

open Logic.Langlands.Pulse

section Pointwise

private lemma bill_hit {L : Mill} (w : L.Works) {A : Alphabet} {D : Drum A}
    {b c : Band} {s : Shot}
    (fit : s.On (b.shape L.D .low) (c.shape L.D .high))
    (area : 0 < s.area (b.shape L.D .low) (c.shape L.D .high))
    (C : Climate L.S) (x : Stroke L D .low b) (y : Stroke L D .high c)
    {B : Pack.Box ℝ} {prec value : ℝ} {set : Set ℝ} {amp fee : ℝ}
    (bill : ∀ i l, 0 < s.area (x.pix.shape i) (y.pix.shape l) →
      Invoice B prec value set amp (y.level - pairing (x.tag C i) (y.tag C l) + fee)) :
    Invoice B prec value set amp (y.level - hit s (x.flag C) (y.flag C) + fee) := by
  obtain ⟨i,l,harea,ge⟩ := exists_ge_hit_paint w fit area x.pix y.pix (x.tag C) (y.tag C)
  obtain ⟨z,nn,thin,pay⟩ := bill i l harea
  exact ⟨z,nn,thin,pay.trans (add_le_add (sub_le_sub le_rfl ge) le_rfl)⟩

end Pointwise

variable [Scope] {M : Mission} {k : ℝ}
  {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}
  {B : ∀ [Tick], Pack.Box ℝ} {prec : ∀ [Tick], ℝ} {S : ∀ [Tick], Sheet M}
  {A V : ∀ [Tick], Alphabet}
  {b c : ∀ [Tick], Band}

namespace Paper

variable (paper : Paper k L P B prec S)
include paper

lemma venue (hb : Often b.Good) (hc : Often c.Good) : Often (Venue k L P B prec S b c) := by
  pulse [paper.world.valid,paper.world.works,paper.covers,paper.valid,hb,hc]
    with v w cov s gb gc
  exact ⟨v,w,cov,s,gb,gc⟩

variable [Clock] {d : ℕ} {a : ∀ [Tick], Setup S V A} (tune : Tune prec a)

include tune

section Test

variable [Tile.ExposureAPI] [EN.PredictionResults]

lemma edged (hb : Window b) (hc : Window c)
    {p : ∀ [Tick], Nat.Primes} {J : ∀ [Tick], ℝ} (t : Often (Test M d B prec b c p J))
    {ε : HR} (hε : fee k a J ≤ ε) (x y : ∀ [Tick], Bool) :
    Edge L.C (a.low L d b x) (a.high L d c y) (.refl A) (.refl A) p ε := by
  intro i l area
  refine (sub_le_sub le_rfl hε).trans ?_
  rw [fee, ← ink_sub]
  unfold dot
  apply ink_le
  pulse [paper.venue hb.good hc.good,t,tune.amp,area] with v t ha h
  rw [Rack.run_refl,Rack.run_refl]
  exact Focus.edge ⟨v,t.1,Nat.one_pos,h⟩ t a ha x y

lemma probed (hb : Window b) (hc : Window c)
    {u : ∀ [Tick], V → ℝ} {p : ∀ [Tick], Nat.Primes} {J : ∀ [Tick], ℝ}
    (t : Often (ProbeTest M d B prec b c u p J))
    {ε : HR} (hε : fee k a J ≤ ε) (y : ∀ [Tick], Bool) :
    Edge L.C (a.probe L d b u) (a.high L d c y) (.refl A) (.refl A) p ε := by
  intro i l area
  refine (sub_le_sub le_rfl hε).trans ?_
  rw [fee, ← ink_sub]
  unfold dot
  apply ink_le
  pulse [paper.venue hb.good hc.good,t,tune.amp,area] with v t ha h
  rw [Rack.run_refl,Rack.run_refl]
  exact Focus.probe_edge ⟨v,t.1,Nat.one_pos,h⟩ t a ha y

end Test

omit paper tune in
private lemma ink_bill {J value level hit : ∀ [Tick], ℝ} {D : ∀ [Tick], Set ℝ}
    (h : Often (Invoice B prec value D a.amp (level-hit+a.amp^2*k*J))) :
    ∃ z : ∀ [Tick], ℝ, Often (0 ≤ z) ∧ Often (B.Thin prec z value D) ∧
      ink (a.amp ^ 2 * z) ≤ ink level - ink hit + fee k a J := by
  unfold Invoice at h
  obtain ⟨z,r⟩ := h.choose
  refine ⟨z,?_,?_,?_⟩
  · pulse [r] with e; exact e.1
  · pulse [r] with e; exact e.2.1
  · rw [fee, ← ink_sub, ← ink_add]
    apply ink_le
    pulse [r] with e; exact e.2.2

variable [EN.InformationBoundResults]

lemma recorded {b c : ∀ [Tick], Band} (hb : Window b) (hc : Window c)
    {u : ∀ [Tick], V → ℝ} {D : ∀ [Tick], Set ℝ} {J : ∀ [Tick], ℝ}
    (r : Often (Record M d B b c u D J))
    {s : ∀ [Tick], Shot} (start : Often (s.start = .low))
    (hp : Often (M.good s.p)) (hj : Often (0 < s.j))
    (fit : Often (s.On (L.X .low b) (L.X .high c)))
    (area : Often (0 < s.area (L.X .low b) (L.X .high c))) :
  ∃ z : ∀ [Tick], ℝ, Often (0 ≤ z) ∧ Often (B.Thin prec z (M.value d s.p s.j) D) ∧
    ink (a.amp ^ 2 * z) ≤
      ink (a.high L d c true).level -
      ink (hit s ((a.probe L d b u).flag L.C) ((a.high L d c true).flag L.C))
      + fee k a J := by
  apply ink_bill
  pulse [paper.venue hb.good hc.good, tune.amp,r,start,hp,hj,fit,area]
    with v ha r low good pos onS ar
  refine bill_hit v.works onS ar L.C _ _ (fun i l active => ?_)
  refine Focus.record ⟨v,good,pos,?_⟩ r a ha
  rw [show (⟨s.p,s.j,.low⟩ : Shot) = s by rw [← low]]
  exact active

lemma billed {b c : ∀ [Tick], Band} (hb : Window b) (hc : Window c)
    {J : ∀ [Tick], ℝ} (r : Often (B.err + M.load d b + M.load d c ≤ J))
    {s : ∀ [Tick], Shot} (start : Often (s.start = .low))
    (hp : Often (M.good s.p)) (hj : Often (0 < s.j))
    (fit : Often (s.On (L.X .low b) (L.X .high c)))
    (area : Often (0 < s.area (L.X .low b) (L.X .high c))) :
  ∃ z : ∀ [Tick], ℝ, Often (0 ≤ z) ∧ Often (B.Thin prec z (M.value d s.p s.j) B.carrier) ∧
    ink (a.amp ^ 2 * z) ≤
      ink (a.high L d c true).level -
      ink (hit s ((a.low L d b true).flag L.C) ((a.high L d c true).flag L.C))
      + fee k a J := by
  apply ink_bill
  pulse [paper.venue hb.good hc.good, tune.amp,r,start,hp,hj,fit,area]
    with v ha r low good pos onS ar
  refine bill_hit v.works onS ar L.C _ _ (fun i l active => ?_)
  refine Focus.bill ⟨v,good,pos,?_⟩ r a ha
  rw [show (⟨s.p,s.j,.low⟩ : Shot) = s by rw [← low]]
  exact active

end Paper

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Literal
