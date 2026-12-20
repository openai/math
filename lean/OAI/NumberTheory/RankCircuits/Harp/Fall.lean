/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Duet
public import OAI.NumberTheory.RankCircuits.Harp.Flaw
public import OAI.NumberTheory.RankCircuits.Harp.Voucher

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Harp Arena
set_option synthInstance.maxSize 4096

namespace Harp

variable {E : EC.Env}

structure PencilPair (s : Rod E) (T H : Pick E) : Prop where
  ne : Distinct T H
  vivid : Vivid (probeLine s T)
  mate : Vivid (probeLine s H)

theorem PencilPair.symm {s : Rod E} {T H} (p : PencilPair s T H) :
    PencilPair s H T := ⟨p.ne.symm,p.mate,p.vivid⟩

theorem pair_basic (s : Rod E) :
    PencilPair s (basicPick E (std false)) (basicPick E (std true)) := by
  refine ⟨?_,(basic_blue _ _).vivid _,(basic_blue _ _).vivid _⟩
  convert distinct_basic E (std false) using 2
  standardize; rfl

theorem dyed_probe_zero (T : Pick E) {I : NSA.Obj.{0}} (c : ToneSpace E ⟶ᵢ I) :
    Dyed c (probeLine 0 T) := by standardize; intros; rfl

end Harp

namespace Archive

open ScaleSeq

variable (z : Archive) [z.Ukulele]

/-- Price used in the **sharp** leakage bound: literal probe at the
final octave on this axis, unsubsidized. -/
def toot (X : z.Z.Pt) (s : Rod z.E) (q : ℝˢ) :=
  (z.tap (up s (peak z.E q 0)) (octaveRate z.E q (peak z.E q 0)) (std false) X).val

/-- Guarding a priced axis for static erosions. -/
structure PaidTap (X : z.Z.Pt) (s : Rod z.E) (q : ℝˢ) : Prop where
  fine : Fine z.E gS q
  taps (i : Bool) : gS.Mod (z.tap s q (std i) X).val

/-- Guarding a priced axis for charged offsets.
From earlier `Crystal.Guarded`; prices/taps sparsified here. -/
structure Guarded (X : z.Z.Pt) (s : Rod z.E) (q : ℝˢ) : Prop where
  fine : Fine z.E gS q
  leash : gS.Tiny (z.leash s X).val
  taps (i : Bool) : gS.Mod (z.tap s q (std i) X).val

theorem Guarded.paid {z : Archive} [z.Ukulele] {X : z.Z.Pt} {s q}
    (h : z.Guarded X s q) : z.PaidTap X s q :=
  ⟨h.fine, h.taps⟩

/-- Sparse replacement at priced axes. Vouchers are on the ordinary
(unsplit) axes; besides leash, the smallness assumptions
on leakage only charge octave probes (which cover in particular
the final probe defining `toot`). -/
def SharpErosion : Prop :=
  ∀ {I : NSA.Obj.{0}} {c : ToneSpace z.E ⟶ᵢ I}
    {X : z.Z.Pt} {s t : Rod z.E} {q r : ℝˢ} {d e m n : ℕˢ} {u},
    z.Mellow c X → X.Fits gS → z.PaidTap X s q → z.PaidTap X t r →
    ((m = 0 ∧ n = 0) ∨
      (gS.Tiny (z.leash s X).val ∧ gS.Tiny (z.leash t X).val)) →
    Voucher c s t d e m n u → Vivid u →
    gS.Mod (d*q) → gS.Mod (e*r) →
    gS.Tiny (m / tiltBudget) → gS.Mod (n / tiltBudget) →
    (z.noise u X (X.shift (topS.res ((n - (m : ℝˢ)) / tiltBudget)))).val ≤ₐ[gS.v]
      d*q*z.toot X s q + 8*(e*r*z.toot X t r)

def SlantLeash : Prop :=
  ∀ {I : NSA.Obj.{0}} {P : Pool z.E I} {X : z.Z.Pt} {v : Slant I},
    z.Bass P X → BassMod v → gS.Tiny (z.leash (P.rod v) X).val

/-- Interface: sharp voucher leakage, leash
propagation, and literal resonance (`PitchEngine`, see `Console`). -/
class RichHarp : Prop extends z.PitchEngine where
  voucher : z.SharpErosion
  trace_leash : z.SlantLeash

variable [z.RichHarp]

theorem sharp_erosion : z.SharpErosion := RichHarp.voucher

variable {z}

theorem Bass.leash {I : NSA.Obj.{0}} {P : Pool z.E I} {X : z.Z.Pt} {v : Slant I}
    (h : z.Bass P X) (s : BassMod v) :
    gS.Tiny (z.leash (P.rod v) X).val :=
  RichHarp.trace_leash h s

end Archive
end OAI.NumberTheory.RankCircuits
