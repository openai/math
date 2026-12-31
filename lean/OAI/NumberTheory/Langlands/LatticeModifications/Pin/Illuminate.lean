module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Spotting
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Slide
import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Projector.Exposure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Take
import OAI.NumberTheory.Langlands.Harness
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ordered
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Cog

/-!
# Insertion of a boxed axis into the physical path
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Digit Matrix Fr FieldSetup FieldSetup.Scope

attribute [local instance] laneDec

section

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} (r : S.Reading)

local notation "X" x:arg i:arg => Quake.Site.plate (Quake.Pair.site x (r i))

lemma ref_eq {x y : q.Pair} (he : y.label = x.label) (i b) :
    (X y i).ref b = (X x i).ref b := by
  cases b
  · have hh : (X y i).h = (X x i).h :=
      congrArg (fun z => (MGL.toAuto_surjective z).choose) he
    change (X y i).mainRat = (X x i).mainRat
    rw [Plate.mainRat, Plate.mainRat, hh]
  · rfl

def backdrop (x : q.Pair) (t i) (j : ℝ) (k : ℤ) (v : ℝ) :=
  let b := S.clock.reads i
  Fr.rat ((X x i).ref b) *
    GeneralLinearGroup.scalar _
      (Coil.amplitude (S.dial t none) (X x i).z b (v + (j + k * logP p))) *
    (l.splitBasis b)⁻¹

lemma step (x : q.Pair) (t i j k) : StepOn (backdrop r x t i j k) (slit p) :=
  (Coil.step_amplitude (S.dial t none) (S.clock.reads i) (X x i).z
    (j + k * logP p)).map (fun a =>
      Fr.rat ((X x i).ref _) * GeneralLinearGroup.scalar _ a * (l.splitBasis _)⁻¹)

lemma play_eq [HaveBridge] {x y : q.Pair} (he : y.label = x.label)
    {i t J j v k} (ht : Ordered p q.shape (r i) t) (hs : Slot S J t i j)
    (ha : J.Active p v k)
    {g h : q.shape.InkFrame r i (FrameC p)}
    (hg : Coset.mk (AinfC p) g = y.prev r i)
    (hh : Coset.mk (AinfC p) h = y.post r i) :
    deck ((play y (r i) t i j).M v) =
      deck ((glasses q.shape r i).negative k (backdrop r x t i j k v) g h) := by
  obtain ⟨g',h',hg',hh',e⟩ := frames r y i
  rw [(glasses q.shape r i).deck_negative k _ (hg.trans hg'.symm) (hh.trans hh'.symm)]
  let b := S.clock.reads i
  change deck (((X y i).traj _ b).M (v+j)) = _
  rw [(X y i).traj_eq_take (ht.ready l none) (slide_hit ht hs ha), Plate.take,
    Plate.pose, Plate.stage, ref_eq r he, e]
  obtain ⟨m,hm⟩ := all_mate_iff.mp (fun d => (l.integral_splitBasis b d).symm)
  rw [inv_one,one_mul] at hm

  rw [add_assoc]
  nth_rw 2 [← hm]
  exact Projector.deck_twist_inside ..

lemma tag_eq (i) : q.readTag r i = (q.tag i).z := by
  change (q.tag _).z = _
  rw [QuakeShape.spot, Equiv.apply_symm_apply]

end

lemma cap_bound {p J v k} (op : Open J) (ha : J.Active p v k) :
    J.cap * Real.exp (-v) ≤ (p : ℝ)^k * J.depth := by
  have h := mul_le_mul_of_nonneg_right ha.1.le (Real.exp_pos (-v)).le
  have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
  rw [← Real.exp_add,add_comm v,add_assoc,add_neg_cancel,add_zero,
    logP, ← Real.log_zpow, Real.exp_log (zpow_pos hp _)] at h
  rw [cap,mul_right_comm]
  exact mul_le_mul_of_nonneg_right h op.depth_pos.le

public theorem illuminate [HaveBridge] : Spotting where
  light {F} _ _ {S p l q r} X i {J t j} ht op hs := by
    let L := glasses q.shape r i.1
    let put k w := L.expose k (q.tag i.1) (q.shape.markCoord r i.1 i.2) w (X.frame i.1)
    refine ⟨⟨fun k v => put k (backdrop r X.center t i.1 j k v),
      fun k => (step ..).map (put k), ?_, ?_⟩⟩
    · intro v k _ ha
      have h := X.post i.1
      rw [tag_eq] at h
      exact L.exposure _ _ _ _ _ (rank ..) (play_eq r rfl ht hs ha (X.pre _) h)
    · rintro v k _ ha y _ exact ⟨a,u,h,w,hu,rfl,hd,he⟩ hy
      obtain ⟨g,hg,h₁,h₂⟩ := w.pivot
      rw [tag_eq] at h₂
      exact L.expose_turn _ _ _ _ _ (rank ..) (play_eq r hy ht hs ha h₁ h₂)
        hg (cap_bound op ha) hu hd he

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
