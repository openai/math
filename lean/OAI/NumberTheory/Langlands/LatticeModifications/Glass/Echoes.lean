module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Yoke.Share
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum

/-!
# Echoes through attained depths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open Crystal

variable {X : Role U r} {b : Audio f C P v} {N : Stand r.v Z}

def Role.Echoes (X : Role U r) (b : Audio f C P v) (N : Stand r.v Z) :=
  ∀ k s z, z ∈ N.cone → ∀ radius, (∀ i, 0 < radius i) →
    ∀ h, X.Sold b s (N.arrived r X.A k v.width z radius) h (X.board b N s z h)

namespace Yoke

variable (s : Yoke X Z)

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))] [U.CI]

variable (hl : s.c.left.Ready b (s.left N)) (hr : s.c.right.Ready b (s.right N))
    (el : s.c.left.Echoes b (s.left N)) (er : s.c.right.Echoes b (s.right N))
include hl hr el er

lemma echo : X.Echoes b N := by
  intro j t z hz rad hp h
  have xy := N.goodCone.toWing hz
  have x := proj_wing s.lmem xy
  have y := proj_wing s.rmem xy
  rcases le_or_gt h 0 with hn|hn
  · rw [((s.ready b N hl hr).outline t).free xy hn]
    exact (X.surface b t).forms_free (fun _ _ => hn)
  rw [s.duo b N hl hr xy t, (s.pairing b).duo_nonneg hn.le]
  have lt := (hl.track x t).film hn.le le_rfl
  have rt := (hr.track y t).film hn.le le_rfl
  rcases Finset.mem_union.mp (s.eq.ge j.2) with jL|jR
  · refine (s.c.rectangle b s.apart ?_ t).sell _ hn.le
      lt (el ⟨_, jL⟩ t _ (fun _ => hz _) rad hp h)
      rt (hr.rich.sold y t h)
    intro i a c d ha hc
    have hslot := s.west.ge jL
    constructor
    · rintro ⟨jd, pd⟩
      obtain ⟨ja, jc⟩ := (s.jobs N _ _ ha hc).mp jd
      refine ⟨⟨ja, ?_⟩, jc⟩
      intro _
      rw [← ha.pair]
      exact pd _
    · rintro ⟨⟨ja, p⟩, jc⟩
      refine ⟨(s.jobs N _ _ ha hc).mpr ⟨ja, jc⟩, ?_⟩
      intro _
      rw [ha.pair ⟨_, hslot⟩]
      exact p _
  · refine (s.c.rectangle b s.apart ?_ t).sell _ hn.le
      lt (hl.rich.sold x t h)
      rt (er ⟨_, jR⟩ t _ (fun _ => hz _) rad hp h)
    intro i a c d ha hc
    have hslot := s.east.ge jR
    constructor
    · rintro ⟨jd, pd⟩
      obtain ⟨ja, jc⟩ := (s.jobs N _ _ ha hc).mp jd
      refine ⟨ja, jc, ?_⟩
      intro _
      rw [← hc.pair]
      exact pd _
    · rintro ⟨ja, jc, p⟩
      refine ⟨(s.jobs N _ _ ha hc).mpr ⟨ja, jc⟩, ?_⟩
      intro _
      rw [hc.pair ⟨_, hslot⟩]
      exact p _

end Yoke

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
