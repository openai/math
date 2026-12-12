module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.MaskLattice

/-!
# Interpolation in masks

Adapts Conjecture.Template.Close.PeriodDetection and .Affine.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice OAI.Analysis GHZ Tensor.Flat
open scoped unitInterval
open Filter Topology

variable {ι : Type} {m : ValuedScale ι} {X Y : Safe m} {n : ℕ}

abbrev Course.slide (p q : Course m n) (t : Fraction m) := p.mix q t.toDrop

lemma Course.slide_self (p : Course m n) (t : Fraction m) :
    p.slide p t = p :=
  ext fun i => by simp [← add_smul]

namespace ColdModel

variable {b : ColdModel m}
variable [Hot] [PresentationLaws]

private def Skin (f : ∀ i, Tile (Y i)) (x : Ground b.C (b.row Y)) : Prop :=
  ∃ z : Track Y, (∀ i, z.tile i = f i) ∧ (∀ i, InMat ⊥ (z.tile i).gen.mat) ∧
    b.showCold z = x ∧ vol x = 0

namespace RealizesProfiles

variable {v : ι → Profile} (hb : b.RealizesProfiles v)
include hb

private lemma skin (d : Deck X Y n) (p : Course m n)
    {M : ι → ℝ} (hM : Cap m.U M) (hp : ∀ i, ‖p.seq i‖ ≤ M i) :
    Skin (fun i => (d.c i).mask (M i * m.step i) (p.loc i)) (b.onDeck d p) := by
  obtain ⟨z,hz,h⟩ := hb.mask d p M hp hM
  exact ⟨z,hz,fun i => by rw [hz i]; exact (d.c i).field_mat _, h _, b.vol_onDeck ..⟩

private lemma skin_call {x y : Ground b.C (b.row Y)} {f g}
    (hx : Skin f x) (hy : Skin g y) {r : ℝ} {s : ι → ℝ} (hs : Tendsto s m.U (𝓝 r)) :
    call x y r = trim b.C.ultra
      (fun j => (f j.1).ice (g j.1) 0 (s j.1) (v j.1) (b.side j.1)) := by
  obtain ⟨z,hz,hf,rfl,zero⟩ := hx
  obtain ⟨w,hw,hg,rfl,-⟩ := hy
  cases (funext hz).symm
  cases (funext hw).symm
  exact hb.call_show hf hg (.zero ..) zero hs

private lemma slide (d : Deck X Y n) (p q : Course m n) (t : Fraction m) :
    ∃ F : ∀ i, Patch (Y i),
      Skin (fun i => (F i).tile 0) (b.onDeck d p) ∧
      Skin (fun i => (F i).tile 1) (b.onDeck d q) ∧
      Skin (fun i => (F i).tile (t.seq i)) (b.onDeck d (p.slide q t)) := by
  let M (i) := max (max ‖p.seq i‖ ‖q.seq i‖) ‖(p.slide q t).seq i‖
  have hM : Cap m.U M := (p.cap.bothMax q.cap).bothMax (p.slide q t).cap
  refine ⟨fun i => (d.c i).patch (M i * m.step i) (p.loc i) (q.loc i), ?_⟩
  simp only [Chart.patch_tile, sub_zero, one_smul, zero_smul, add_zero, sub_self,
    zero_add, Course.slide, ← Course.loc_mix]
  exact ⟨hb.skin d p hM (fun _ => le_max_of_le_left (le_max_left ..)),
    hb.skin d q hM (fun _ => le_max_of_le_left (le_max_right ..)),
    hb.skin d (p.slide q t) hM (fun _ => le_max_right ..)⟩

variable {n'} {X' : Safe m}
variable (d : Deck X Y n) (d' : Deck X' Y n')
variable (p q : Course m n) (p' q' : Course m n')

lemma convex_trim (t : Fraction m) (r s : ℝ) :
    ∃ f g : (Σ i, b.J i) → ℝ,
      call (b.onDeck d p) (b.onDeck d' p') r = trim b.C.ultra f ∧
      call (b.onDeck d q) (b.onDeck d' q') s = trim b.C.ultra g ∧
      call (b.onDeck d (p.slide q t)) (b.onDeck d' (p'.slide q' t))
          ((1 - t.lim)*r + t.lim*s) ≤
        trim b.C.ultra (fun j => (1 - t.seq j.1)*f j + t.seq j.1*g j) := by
  obtain ⟨F, hp, hq, ht⟩ := hb.slide d p q t
  obtain ⟨F', hp', hq', ht'⟩ := hb.slide d' p' q' t
  refine ⟨_,_,hb.skin_call hp hp' tendsto_const_nhds,
    hb.skin_call hq hq' tendsto_const_nhds,?_⟩
  rw [hb.skin_call ht ht' (((t.tends.const_sub 1).mul_const r).add (t.tends.mul_const s))]
  refine trim_mono (.of_forall fun j => ?_)
  simpa [mix] using (F j.1).ice_tile (F' j.1) (0,0) (r,s) (hb.tight j.1) (hb.conic j.1)
    (b.side j.1) (t.bounds j.1)

lemma convex_call (t : I) (r s : ℝ) :
    call (b.onDeck d (p.slide q (.fixed t))) (b.onDeck d' (p'.slide q' (.fixed t)))
        ((1 - t)*r + t*s) ≤
      algebraMap ℝ _ (1-t) * call (b.onDeck d p) (b.onDeck d' p') r +
        algebraMap ℝ _ (t:ℝ) * call (b.onDeck d q) (b.onDeck d' q') s := by
  obtain ⟨f,g,h,k,w⟩ := hb.convex_trim d d' p q p' q' (.fixed t) r s
  rw [h,k,← trim_const_mul, ← trim_const_mul, ← trim_add]
  exact w

omit hb in
private lemma cross_eq (b : ColdModel m) (r r' : ℝ) :
    b.cross d d' p p' r r' =
      call (b.onDeck d p) (b.onDeck d' p') (r - r') + algebraMap ℝ _ r := by
  rw [← call_shift_right, ← zero_add r, ← call_shift_left, call_zero, gap,
    sup_comm, zero_add, vol_shift_of_origin (zeroPt ..), b.vol_onDeck,
    zero_add]
  change _ = _ - algebraMap ℝ _ r + _
  rw [sub_add_cancel]
  rfl

lemma convex (r s r' s' : ℝ) (t : I) :
    b.cross d d' (p.mix q (.fixed t)) (p'.mix q' (.fixed t))
        ((1-t)*r + t*s) ((1-t)*r' + t*s') ≤
      algebraMap ℝ _ (1-t) * b.cross d d' p p' r r' +
        algebraMap ℝ _ (t:ℝ) * b.cross d d' q q' s s' := by
  rw [cross_eq,cross_eq,cross_eq, add_sub_add_comm, ← mul_sub, ← mul_sub,
    map_add, map_mul, map_mul, mul_add, mul_add]
  conv_rhs => rw [add_add_add_comm]
  exact add_le_add (hb.convex_call ..) le_rfl

variable {p q p' q' d d'}

lemma convex_real (t : Fraction m) (r s : ℝ)
    (hp : b.screen.InFrame (d.play p)) (hp' : b.screen.InFrame (d'.play p'))
    (hq : b.screen.InFrame (d.play q)) (hq' : b.screen.InFrame (d'.play q')) :
    call (b.onDeck d (p.slide q t)) (b.onDeck d' (p'.slide q' t))
        ((1 - t.lim)*r + t.lim*s) ≤
      liftH ((1 - t.lim)*call (b.image d p) (b.image d' p') r +
             t.lim*call (b.image d q) (b.image d' q') s) := by
  obtain ⟨_,_,h,k,w⟩ := hb.convex_trim d d' p q p' q' t r s
  have ht := t.tends.comp b.follows
  exact w.trans_eq (trim_tendsto_iff.mpr (((ht.const_sub 1).mul
    (trim_tendsto_iff.mp ((hp.call hp' r).trans h).symm)).add
    (ht.mul (trim_tendsto_iff.mp ((hq.call hq' s).trans k).symm))))

end RealizesProfiles
end ColdModel

section
open CAT
variable [Hot] {C : PriceSystem ι} {Z : Reg ι}

/-- ShiftedLattice bound along a segment from one end. -/
def MetricFlow (x y : Room C Z) (t : I) (z : Ground C Z) :=
  (∀ r, call x.val z (t*r) ≤ liftH (t * call x y r)) ∧
  (∀ r, call z x.val (t*r) ≤ liftH (t * call y x r))

namespace MetricFlow
variable {x y : Room C Z} {t : I}

-- Replaces Clock.thin and dist_clock.
private lemma thin {a b : Ground C Z}
    (h : ∀ r, call a b (t*r) ≤ liftH (t * call x y r)) : Thin a b :=
  ⟨_, integrable_call x y, fun r hr =>
    (call_anti _ _ (mul_le_of_le_one_left hr t.2.2)).trans
      ((h r).trans (HeightGroup.strictMono_liftH.monotone
        (mul_le_of_le_one_left (call_nonneg x y r) t.2.2)))⟩

lemma same {z : Ground C Z} (h : MetricFlow x y t z) : Same (zeroPt C Z) z :=
  x.same.trans ⟨thin h.1, thin h.2⟩

lemma dist {z : Room C Z} (h : MetricFlow x y t z.val) :
    dist z x ≤ t * dist x y := by
  have h₁ (r : ℝ) : call x z (t*r) ≤ t * call x y r :=
    HeightGroup.strictMono_liftH.le_iff_le.mp
      ((Component.liftH_call ..).trans_le (h.1 r))
  have h₂ (r : ℝ) : call z x (t*r) ≤ t * call y x r :=
    HeightGroup.strictMono_liftH.le_iff_le.mp
      ((Component.liftH_call ..).trans_le (h.2 r))
  by_cases ht : (t:ℝ) = 0
  · specialize h₁ 0
    specialize h₂ 0
    rw [ht, zero_mul, zero_mul, call_zero] at h₁ h₂
    have he : z = x := le_antisymm (gap_eq_zero.mp (h₁.antisymm (gap_nonneg ..)))
      (gap_eq_zero.mp (h₂.antisymm (gap_nonneg ..)))
    simp [he, ht]
  rw [← dist_chord_left]
  apply dist_le_of_call <;> intro r <;> rw [← mul_div_cancel₀ r ht]
  · rw [call_from_chord]
    exact h₂ _
  · rw [call_to_chord]
    exact h₁ _

end MetricFlow
end

namespace ColdModel
variable [Hot] [PresentationLaws] {b : ColdModel m} {v : ι → Profile}

namespace RealizesProfiles

lemma interpolate (hb : b.RealizesProfiles v) (d : Deck X Y n) (p q : Course m n)
    (hp : b.screen.InFrame (d.play p)) (hq : b.screen.InFrame (d.play q)) (t : Fraction m) :
    b.screen.InFrame (d.play (p.slide q t)) ∧
      b.image d (p.slide q t) = CAT.chord (b.image d p) (b.image d q) t.time := by
  have ip : (b.image d p).val = b.onDeck d p := hp.val
  have iq : (b.image d q).val = b.onDeck d q := hq.val
  have l : MetricFlow (b.image d p) (b.image d q) t.time (b.onDeck d (p.slide q t)) := by
    constructor <;> intro s <;> rw [ip]
    · simpa only [mul_zero,zero_add,Course.slide_self,call_zero,gap_self]
        using! hb.convex_real t 0 s hp hp hp hq
    · simpa only [mul_zero,zero_add,Course.slide_self,call_zero,gap_self]
        using! hb.convex_real t 0 s hp hp hq hp
  have r : MetricFlow (b.image d q) (b.image d p) (σ t.time) (b.onDeck d (p.slide q t)) := by
    constructor <;> intro s <;> rw [iq]
    · simpa only [mul_zero,add_zero,Course.slide_self,call_zero,gap_self]
        using! hb.convex_real t s 0 hq hp hq hq
    · simpa only [mul_zero,add_zero,Course.slide_self,call_zero,gap_self]
        using! hb.convex_real t s 0 hp hq hq hq
  have he : b.screen.InFrame (d.play (p.slide q t)) := l.same
  rw [← show (b.image ..).val = b.onDeck d (p.slide q t) from he.val] at l r
  exact ⟨he, CAT.eq_chord l.dist (by rw [dist_comm (b.image d p)]; exact r.dist)⟩

lemma scene (hb : b.RealizesProfiles v) : b.Scene where
  mask := hb.mask_form
  eq _ _ := hb.eq_pick
  zero := b.vol_onDeck
  convex := hb.convex
  interpolate := hb.interpolate

end RealizesProfiles
end ColdModel

theorem MaskConvexityLaws.of_prerequisites [Hot] [PresentationLaws] : MaskConvexityLaws :=
  ⟨SupportedAction.exact_price, inferInstance, fun _ _ h => h.V.scene⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
