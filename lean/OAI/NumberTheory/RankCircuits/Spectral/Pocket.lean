/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Hull
public import OAI.NumberTheory.RankCircuits.NSA.IPredSum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Pt

open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {A : Arena G} {V : A.Obj} {J : NSA.Obj.{0}} [G.Small J] [Nonempty J]

open IPred
open scoped Classical

/-- Core on the portion selected by s plus a fixed basepoint. -/
def pocket (w : J → V.Pt) (b : J) (s : IPred J) :=
  core (fun j => w (if j ∈ s then j else b))

variable [A.BoxCompact]

@[legal] theorem legal_pocket : Legal (@pocket _ A) := by unfold pocket; legal

variable {w : J → V.Pt} (l : Legal w) (b : J)
include l

theorem pocket_iff (s) {D : V.Pt} :
    D ≤ pocket w b s ↔ ∀ j ∈ plus b s, D ≤ w j := by
  unfold pocket; rw [core_iff (by legal)]
  constructor
  · intro h j k; specialize h j
    by_cases d : j ∈ s
    · rwa [ite_eq_left d] at h
    · rwa [ite_eq_right d, ← (mem_plus.mp k).resolve_right d] at h
  · intro h j; apply h; split <;> simp [*]

theorem pocket_le (s j) (h : j ∈ plus b s) : pocket w b s ≤ w j :=
  (pocket_iff l b s).mp le_rfl j h

theorem pocket_glb (s) :
    IsGLB {D | ∃ j ∈ plus b s, w j = D} (pocket w b s) :=
  ⟨by rintro _ ⟨j,h,rfl⟩; exact pocket_le l b s j h,
  fun _ h => (pocket_iff l b s).mpr (fun j d => h ⟨j,d,rfl⟩)⟩

theorem pocket_empty : pocket w b emptyP = w b :=
  le_antisymm (pocket_le l b _ b (by simp)) ((pocket_iff l b _).mpr (by simp))

omit [A.BoxCompact] l in
theorem pocket_full : pocket w b fullP = core w := by simp [pocket]

theorem pocket_plus (i s) :
    pocket w b (plus i s) = pocket w b s ⊓ w i := by
  apply le_antisymm
  · exact le_inf ((pocket_iff l b s).mpr (fun j d =>
      pocket_le l b _ _ (mem_plus.mpr ((mem_plus.mp d).imp_right
        (fun h => mem_plus.mpr (.inr h)))))) (pocket_le l b _ _ (by simp))
  · refine (pocket_iff l b _).mpr ?_
    intro j d
    by_cases h : j = i
    · rw [h]; exact inf_le_right
    exact inf_le_left.trans (pocket_le l b s j (by simpa [h] using d))

end OAI.NumberTheory.RankCircuits.Arena.Pt
