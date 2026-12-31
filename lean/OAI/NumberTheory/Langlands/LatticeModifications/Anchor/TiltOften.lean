module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Spike
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
public import OAI.NumberTheory.Langlands.LatticeModifications.Hatch
import OAI.NumberTheory.Langlands.LatticeModifications.Strict

/-!
# Tilt law under the filter
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}
namespace Anchor

open CategoryTheory.Langlands
open Filter Capsule

variable {r : Station I l y} {A : Badges} {U : UFrame I}

section
variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
variable {c : Capsule C (r.poses A)}

def SquareOn (c : Capsule C (r.poses A)) (i : I) : Prop :=
  ∀ (P Q : r.poses A i) j, P.Tilt Q j → c.cut i P = c.cut i Q

def SquareAE (c : Capsule C (r.poses A)) (U : UFrame I) : Prop :=
  ∀ᶠ i in U.f, SquareOn c i

lemma SquareOn.ray {v : Viewport U} {H} (q : c.Dials v) (sq : SquareOn c q.1)
    {P Q : r.poses A q.1} {j} (h : P.Tilt Q j) :
    c.ray v H q P = c.ray v H q Q := by
  simp only [Capsule.ray,scan]
  congr 1
  ext
  simp only [rainCost,sq _ _ _ h]

end

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}

def Squared (f : Fleet R p) (l : S.Scope p) : Prop :=
  ∀ {I : Type} (U : UFrame I) {C : I → Ac.{0}}
    [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
    [∀ i, LengthComplete (C i)] [∀ i, LocalCore (C i)]
    [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    (D : ∀ i, Vox R p (C i)), (∀ i, f.has (D i)) →
    ∀ {y} (r : Station I l y) A, r.Valid U A →
      ∀ g P, SquareAE (r.capsule D g P A) U

open FieldSetup
variable [ShellAPI]
variable (hk : l.Kinematics) (hd : l.Detection)
include hk hd

lemma tilt_signal {v : Venue l y} {Z} {P Q : v.Pose Z} {j} (h : P.Tilt Q j)
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} (hD : D.choir.Valid)
    (x m r s) (i : Sigil)
    (hi : Ordered p (y i.1.slot) (s.side i.1.col) (s.color i.1.col)) :
    D.signalCut x m r s P i = D.signalCut x m r s Q i := by
  by_cases hz : i.1.slot ∈ Z
  · obtain ⟨b,eq⟩ := h.2 ⟨_,hz⟩
    let w : l.Window := (1,j ⟨_,hz⟩,b)
    rw [← Vox.signalCut_reframe hk hd (show w.1 = 1 from rfl) hD _ _ _ _ _ _ hi,
      D.signalCut_eq _ _ _ _ _ _ hz,D.signalCut_eq _ _ _ _ _ _ hz]
    unfold Venue.Pose.songs Venue.Pose.site
    simp only [eq,h.1]
    rfl
  · simp only [Vox.signalCut, dite_eq_right hz]

variable [VelocityKit.{0}] {f : Fleet R p}

theorem squared (hf : f.Rigorous) : Squared f l := by
  intro I U C _ _ _ _ _ _ _ D hd₀ y r A hr g W
  filter_upwards [hr.keeps_strict] with i str
  intro P Q j tilt
  refine (D i).weave.tuck_congr _ _ _ fun z hz =>
    tilt_signal hk hd tilt (hf.consistent (hd₀ i)).choir _ _ _ _ _ ?_

  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
  exact str k hk

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
