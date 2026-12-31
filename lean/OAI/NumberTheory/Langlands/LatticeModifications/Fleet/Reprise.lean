module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Art
public import OAI.NumberTheory.Langlands.LatticeModifications.Slow
public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Chime
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilAhead
import OAI.NumberTheory.Langlands.LatticeModifications.ExchangeStation
import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws
import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Good.VocalContact
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Terminal contact, including slow chips
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fleet

open CategoryTheory.Langlands

open Filter
set_option autoImplicit false

variable [GenericKit.{0}] [VelocityKit.{0}] [HaveTrajectory] [FeedbackKit]
  {K : LabelKit} {M : RateAtlas K}

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {r : Station I l y} {A : Badges} {i : I}

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {D : ∀ i, Vox M p (C i)} {f : Fleet M p}
  (rig : f.Rigorous)
include rig

private lemma replay (hD : ∀ i, f.has (D i)) {k b} {B : Badges}
    (hv : r.Valid U A) (hf : r.Fast U A k b) (hB : B ⊆ A.atSlot k) (hv' : r.Valid U B)
    (hs : B.slots = {k})
    (q : Gears) (P : Reserve) {g} {tip : Badge → ℝ}
    (ht : b ∈ B → g = tip b) (hz : ∀ c ∈ B, c ≠ b → tip c = 0)
    {d : Drum S I} {t : d.Tape B} (hd : d.Good r U t) :
    r.Terminal U B k b g (d.capsule r D q P B t)
      (d.capsule (r.tip tip) D q P B t).cut := by
  intro R h hr hh hgap n ε he
  have fb : f.Feedback := FeedbackKit.feedback f rig
  have hc := fb.clarity l.kinematics l.heights
  obtain ⟨δ,hδ,hst⟩ := Drum.stave hd hv' (div_pos he hh)
  obtain ⟨a,ha,ha'⟩ := r.small_note b
  filter_upwards [hst,hv.toll hf.slot,
    chime_fair fb hc hD hv hf hh hr ha hδ hB hv' (fun hb => (ht hb) ▸ hgap) hz n,
    chime_echo fb hc hD hv hf hh hr ha hB hv' hd n]
    with i hst htoll hfair hecho u W hu hW w L z hw hz hk X Y hx hy hl ho hx' hy'
  have hch := hv.chime hf.1 hs htoll (FieldSetup.Scope.Quake.Anvil.ahead _)
    ha ha' hr hu hw hz hl ho hx' hy'
  have hf' := hfair u hu X Y hch hx hy
  have hx' := hecho u hu X Y hch hx hy
  obtain ⟨v,hv,heq⟩ := rig.member (hD i)
  let := hv.scalar
  rw [← heq] at hf' hx'
  have hxy := hst.dyad v (hv.vocal.rankLaw ..) (hv.vocal.contactLaw v.choir v.tuner)
    (mul_pos hu hh) hf' hx' P
  rw [heq] at hxy
  exact Dyad.endgame hh hW hxy

omit rig [GenericKit] [VelocityKit] [HaveTrajectory] [FeedbackKit] in
private lemma here {k} (hs : A.slots = {k}) {b : Badge} (hb : b ∈ A) :
    b.slot = k :=
  Finset.mem_singleton.mp (hs ▸ Finset.mem_image_of_mem _ hb)

public lemma reprise_ends (l : S.Scope p) : f.Ends l := by
  intro I U C _ _ _ _ _ _ _ D hD y r A k b hs hv hf d q P t hd g _
  exact replay rig hD hv hf (fun c h => Badges.mem_atSlot.mpr ⟨h,here hs h⟩)
    hv hs q P (fun _ => by simp) (fun _ _ h => by simp [h]) hd

public lemma reprise_slow (l : S.Scope p) : f.SlowService l := by
  intro I U _ C _ _ _ _ _ _ _ _ _ _ D hD y r A k b c hs hv hf hc hne q P g
  let d : Drum S I := ⟨0,b,fun _ => default,fun _ => 0⟩
  have hc' := Badges.mem_atSlot.mpr ⟨hc,here hs hc⟩
  have h : ({c} : Badges).slots = {k} := by simp [Badges.slots, here hs hc]
  have out := replay rig hD hv hf (Finset.singleton_subset_iff.mpr hc') (hv.singleton hc) h
    q P (g := g) (tip := 0) (by simp [Ne.symm hne]) (by simp) (d := d) (t := []) (by simp [Drum.Good])
  change r.Terminal U {c} k b g (r.capsule D q P {c}) ((r.tip 0).capsule D q P {c}).cut at out
  have he : ((r.tip 0).capsule D q P {c}).cut = (r.capsule D q P {c}).cut :=
    funext fun i => funext fun X => Station.cut_tip_zero (r := r) (D i) P X
  rw [he] at out
  exact out

end OAI.NumberTheory.Langlands.LatticeModifications.Fleet
