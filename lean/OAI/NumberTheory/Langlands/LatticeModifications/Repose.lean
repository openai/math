module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Viewlet
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier

/-! Reconstructing physical poses on a selected side using frozen markings. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Scene FieldSetup.Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {Z : Finset ℕ}

namespace FieldSetup.Scope.Quake.Pair

lemma sync_end {q : l.Quake} (x : q.Pair) :
    (x.string false).lat (Fin.last _) = (x.string true).lat (Fin.last _) := by
  apply x.compat.2
  have el (s) : (q.profile s).word.length = (q.shape.order s).length := List.length_map ..
  simp only [Fin.val_last, el]
  change ((q.shape.order false).take (q.shape.order false).length).Perm
    ((q.shape.order true).take (q.shape.order true).length)
  rw [List.take_length,List.take_length]
  exact (List.perm_ext_iff_of_nodup (q.shape.nodup _) (q.shape.nodup _)).mpr
    fun _ => iff_of_true (q.shape.mem ..) (q.shape.mem ..)

lemma bounded_both {q : l.Quake} (x : q.Pair) (s t : Bool) (n : ℤ) :
    (x.string s).Bounded n ↔ (x.string t).Bounded n := by
  cases s <;> cases t <;> simp only [Tags.String.Bounded, sync_end]

end FieldSetup.Scope.Quake.Pair

namespace Viewlet

variable {B : Type} [Fintype B] [DecidableEq B] {w : Viewlet l y B}
  {v : Venue l y} {Q : Shape (l.roster B)} {C : Scene Q l.field}

namespace Views

lemma label_eq_iff (hv : w.Views Z) (x y : v.Pose Z) :
    hv.label x = hv.label y ↔ x.label = y.label := by
  constructor
  · intro h; funext k
    obtain ⟨i,rfl⟩ := hv.index.surjective k
    exact congrFun h i
  · intro h; funext i
    exact congrFun h (hv.index i)

end Views

namespace Sees

open AlgebraicGeometry.Langlands

variable (h : w.Sees v C) (hv : w.Views Z)

lemma label_eq_bounded (x y : v.Pose Z) (hl : y.label = x.label) {n}
    (hx : x.Tier n) :
    y.Tier n ↔ C.Bounded (h.strings hv.mem y) n := by
  cases h
  constructor
  · intro hy i
    exact (hy (hv.index i)).bound _
  · intro hb k
    refine ⟨?_,?_⟩
    · change y.label k ∈ _
      rw [hl]; exact (hx k).label
    · obtain ⟨i,rfl⟩ := hv.index.surjective k
      exact fun s => ((y.pair _).bounded_both (w.side i) s n).mp (hb i)

open Classical in
def repose (x : v.Pose Z) (z : C.Strings) : v.Pose Z :=
  if hc : ∀ k : Z, (v.quake k).Complete then
    h.pose hv hc z (hv.label x) x.offset
  else x

@[simp] lemma repose_strings (x : v.Pose Z) :
    h.repose hv x (h.strings hv.mem x) = x := by
  unfold repose
  split
  · exact h.pose_strings ..
  · rfl

@[simp] lemma label_repose (x : v.Pose Z) (z) :
    (h.repose hv x z).label = x.label := by
  unfold repose
  split
  · exact (hv.label_eq_iff ..).mp (h.label_pose ..)
  · rfl

@[simp] lemma offset_repose (x : v.Pose Z) (z) :
    (h.repose hv x z).offset = x.offset := by
  unfold repose; split <;> rfl

variable (hc : ∀ k : Z, (v.quake k).Complete)
include hc

lemma strings_repose (x : v.Pose Z) (z) :
    h.strings hv.mem (h.repose hv x z) = z := by
  rw [repose, dite_eq_left hc, strings_pose]

lemma tier_repose (x : v.Pose Z) {n} (hx : x.Tier n)
    {z} (hz : C.Bounded z n) :
    (h.repose hv x z).Tier n := by
  rw [h.label_eq_bounded hv x _ (label_repose ..) hx, h.strings_repose hv hc]
  exact hz

open Sampling Berk

lemma print_repose {u : v.Pose Z → ℝ} {wgt : Q.Panel → ℝ} {n : ℕ}
    {b ε : ℝ} (x : v.Pose Z) (hx : x.Tier n)
    (hu : ∀ {A : Type} [NormedCommRing A] [NormedAlgebra l.field.K A] [IsUltrametricDist A]
      [CompleteSpace A] [Affinoid l.field.K A] [Nontrivial A] (_ : IsCurve A)
      (p : C.Path A) {r}, r ≤ b → p.Harbor r n →
      ∀ y : (A →ₐ[l.field.K] l.field.K) → v.Pose Z, (∀ z, (y z).Tier n) →
        (∀ z, (y z).label = x.label) → (∀ z, (y z).offset = x.offset) →
        (∀ z, h.strings hv.mem (y z) = p.strings z) →
        AW (inner l.field.K A) (ε*r) (fun z => u (y z) - p.current wgt z)) :
    C.Print wgt b (u ∘ h.repose hv x) n ε := by
  intro _ _ _ _ _ _ _ ha p r hr hp hb
  exact hu ha p hr hp (fun z => h.repose hv x (p.strings z))
    (fun z => h.tier_repose hv hc x hx (hb z))
    (fun _ => label_repose ..) (fun _ => offset_repose ..)
    (fun _ => h.strings_repose hv hc ..)

omit hc
open Tags.String

lemma morale_strings (x : v.Pose Z) (i : B) :
    C.morale (h.strings hv.mem x) i = ((x.pair (hv.index i)).string (w.side i)).spirit := by
  cases h; rfl

lemma mono_anchor (i : B) (one : ∀ j, j = i)
    (x : (v.quake (w.slot i)).String (w.side i)) :
    ∃ z, h.atSlot i z = x := by
  cases h
  let z : (w.scene v).Strings := fun j => by rw [one j]; exact x
  exact ⟨z, rfl⟩

lemma mono_cross {v' : Venue l y} {C' : Scene Q l.field} (h' : w.Sees v' C')
    (i : B) (one : ∀ j, j = i) {z : C.Strings} {d} (x : v'.Pose Z)
    (hz : Synch d (h.atSlot i z) ((x.pair (hv.index i)).string (w.side i))) :
    CrossNear (.const d) z (h'.strings hv.mem x) := by
  cases h; cases h'
  refine ⟨?_,?_⟩ <;> intro j <;> rw [one j]
  · exact hz.lat
  · exact hz.aux
