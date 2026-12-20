module
public import OAI.NumberTheory.RankCircuits.Marker.Slide
public import OAI.NumberTheory.RankCircuits.Marker.Variation
public import OAI.NumberTheory.RankCircuits.Hearth.Play
public import OAI.NumberTheory.RankCircuits.Ramp.Sum
public import OAI.NumberTheory.RankCircuits.Flags.UI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Harp.Instrument
open NSA Igneous Sync Hearth Growth ScaleSeq

variable {A : Arena topS} {E : EC.Env} {V : A.Obj}

section
variable [A.BoxCompact]
variable (D : Instrument E V) (S : V.Pt)
variable (P : Sync.Play V) (f : Ramp.Profile)

/-- A marker action presents precise cross-distance and UI laws
on Trail pairs. Relative coordinate change is specified by a
`Passage` at the permitted retirement count. -/
structure Unison : Prop where
  legal : Legal (fun s => P s)
  steady {p : Permit} {X} : RetireOK p.retire → D.Trail p S X →
    Steady P p.retire X
  cross {p : Permit} {X Y s t x} : RetireOK p.retire →
    D.Trail p S X → D.Trail p S Y →
    Passage p.retire s t x →
    ((P s X).d (P t Y)).val ^ 2 =ₐ[scoreBudget]
      (X.d Y).val ^ 2 + f.sum x
  ui {p : Permit} {X s t x} : RetireOK p.retire → D.Trail p S X →
    Passage p.retire s t x → variation x ≼ 1 →
    (P s X).UI (P t X)

end
end Harp.Instrument

namespace Igneous.Sync
open NSA Arena Growth ScaleSeq

variable {A : Arena topS} {V : A.Obj}

variable (P : Play V) (S : V.Pt) (f : Ramp.Profile)

/-- Starting-state geometry. -/
structure Profiled : Prop where
  legal : Legal (fun s => P s)
  mod : gS.Mod (len S 0)
  turn (s u) : Realizes s (wide u) → Turn u → gS.Tiny (len S (P s S))
  shear (s d) : Realizes s (bitShear d) → gS.Tiny (len S (P s S))
  law {x} : ScoreOK 0 outer x → lap P S S x =ₐ[Q 720] f.sum x
  tail {x} : ScoreOK 0 outer x → variation x ≼ 1 → S.UI (P (strike x) S)

variable {P S f}

private theorem base {k a x} (h : ScoreOK k a x) : ScoreOK 0 a x :=
  ⟨h.1,h.2.1,fun _ hi => absurd (mem_pool_zero _) hi,h.2.2.2⟩

namespace Profiled

theorem steady (h : Profiled P S f) (k) : Steady P k S :=
  ⟨h.mod,fun r t _ => h.turn _ _ r t⟩

theorem ref (h : Profiled P S f) {k} (hk : RetireOK k) : Reference P k S where
  retirement := hk
  legal := h.legal
  steady := h.steady _
  bound x hx := by trop only [h.law (base hx), f.sum_le_sq x, f.sum_nonneg x,hx.norm]
  apart x y hx hy d le := by
    have z := h.law (base (hx.add hy d le))
    rw [f.sum_add d] at z
    trop only [z,h.law (base hx),h.law (base hy)]

theorem onset (h : Profiled P S f) : Onset P S := by
  refine ⟨h.steady _,h.shear,?_⟩
  intro i j n r p b
  let x := duolog i j r
  have hx : ScoreOK 0 outer x :=
    (score_duolog n (mem_pool_zero _) (mem_pool_zero _) (show |r| ≤ noteCap by trop)).mono (by trop)
  have v : variation x ≤ |r| + |r| := by
    simp only [x, duolog]
    exact (variation_sub ..).trans_eq (by rw [variation_single,variation_single])
  change lap P S S x ≼ m⁻¹
  trop [h.law hx, f.sum_le_sq x, f.sum_nonneg x, hvnorm_le_variation x,hvnorm_nonneg x]

theorem shift {k x} (h : Profiled P S f) (hx : ScoreOK k scoreBudget x) :
    lap P S S x =ₐ[Q 720] f.sum x :=
  h.law ((base hx).mono (by trop))

theorem ui_pos (h : Profiled P S f) {k s t x X} (ok : RetireOK k)
    (a : Echo P k S X) (c : Passage k s t x) (v : variation x ≼ 1) :
    (P s X).UITail (P t X) := by
  intro b hb lb
  have q := (h.tail ((base c.1).mono (by trop)) v).pos hb lb
  rtrop [passage_tail (h.ref ok) a c (-b)]

end Profiled
end Igneous.Sync

namespace Harp.Instrument
open NSA Igneous Sync Hearth Growth ScaleSeq

variable {A : Arena topS} {E : EC.Env} {V : A.Obj} [A.BoxCompact]
variable {D : Instrument E V} {S : V.Pt} {P : Sync.Play V} {f : Ramp.Profile}

theorem unison_of_echo (h : Profiled P S f)
    (echo : ∀ p : Permit, RetireOK p.retire → ∀ X, D.Trail p S X → Echo P p.retire S X) :
    D.Unison S P f where
  legal := h.legal
  steady ok a := (echo _ ok _ a).steady
  cross {p X Y s t x} ok a b c := by
    change dsq _ _ =ₐ[scoreBudget] dsq X Y + _
    trop only [passage_cross (h.ref ok) (echo _ ok _ a) (echo _ ok _ b) c,h.shift c.1]
  ui ok a c v :=
    ⟨h.ui_pos ok (echo _ ok _ a) c v,h.ui_pos ok (echo _ ok _ a) c.reverse (by simpa)⟩

end Harp.Instrument
end OAI.NumberTheory.RankCircuits
