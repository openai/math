module
public import OAI.NumberTheory.ShaFiniteness.FS.Square
public import OAI.NumberTheory.ShaFiniteness.Fee.Probe
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Impose

/-!
# Slot fee values
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Cabinet
open Filter OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness.Stage OAI.NumberTheory.ShaFiniteness.Stage.Obj OAI.NumberTheory.RankCircuits NSA

set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} (C : Cabinet D) (s : C.menu)

/-- Cutting off the beginning up to an optional thinner stamp. -/
def suffix (t : Option Stamp) : (C.slot s).obj.Cut :=
  (Fee.request C.menu s.val t).elim ⊤ (fun v => (C.res s v).ker)

@[simp] theorem suffix_none : C.suffix s none = ⊤ := rfl

theorem suffix_some {v : C.menu} (h : v.val.Thin s.val) :
    C.suffix s (some v.val) = (C.res s v).ker := by
  rw [suffix,Fee.request_some h]; rfl

/-- Direct sum of suffix cuts. -/
def web {ι : Type} (b : D.S ⟶ᵢ fixed ι) (thinner : ι → Option Stamp) : (C.slot s).obj.Cut :=
  ⨆ i, ((C.slot s).block b i).map (C.suffix s (thinner i))

def probe (p : Fee.Probe D) : (C.slot s).obj.Cut :=
  ((C.slot s).act p.A).map (C.web s p.block p.thinner)

/-- Shrinkage via the extra conditions.
At places with no lattice change these conditions are automatic. -/
def shrink (p : Fee.Probe D) (u : FinPlace D.K) : ((C.slot s).loc u).Lat :=
  ((C.slot s).base u).imposeSet p.extra ((C.slot s).hot u) ((C.slot s).base u)

variable (p : Fee.Probe D)

theorem mem_shrink {u : FinPlace D.K} {x : (C.slot s).loc u} :
    x ∈ C.shrink s p u ↔ x ∈ (C.slot s).base u ∧
      ∀ T ∈ p.extra, (C.slot s).hot u T x ∈ (C.slot s).base u :=
  Tower.Lat.mem_imposeSet

theorem shrink_le (u) : C.shrink s p u ≤ (C.slot s).base u :=
  fun _ h => ((C.mem_shrink s p).mp h).1

theorem ram_le_shrink (u) :
    ((C.slot s).enf u).down (s.val.ram D u.1) ≤ C.shrink s p u := by
  intro x h
  refine (C.mem_shrink s p).mpr ⟨(C.slot s).ram u h, fun T hT => ?_⟩
  have hT := (p.okExtra T hT).good
  exact (C.slot s).ram u (((C.full s).enf_maps hT.rat u (hT.integralAt _)).down _ h)

theorem shrink_eq {u} (h : (C.slot s).enf u = (C.slot s).base u) :
    C.shrink s p u = (C.slot s).base u := by
  refine le_antisymm (C.shrink_le ..) ?_
  intro x hx
  refine (C.mem_shrink s p).mpr ⟨hx, fun T hT => ?_⟩
  rw [← h] at hx ⊢
  have hT := (p.okExtra T hT).good
  exact (C.full s).enf_maps hT.rat u (hT.integralAt _) hx

theorem shrink_fin :
    ∀ᶠ u in cofinite, C.shrink s p u = (C.slot s).base u :=
  (C.slot s).enf_fin.mono fun _ => C.shrink_eq s p

abbrev shrunk (w : ℝ) : C.W.Bundle :=
  ((C.slot s).can w).modify (C.shrink s p) (C.shrink_fin s p)

/-- Ordinary fee. -/
def ordinary : ℝ :=
  ((C.slot s).can s.val.width).mass

/-- Extra fee. -/
def extra : ℝ :=
  C.ordinary s - (C.shrunk s p s.val.width).price (C.probe s p)

open Classical in
def fee (f : Fee D) : ℝ :=
  if h : f.Valid C.menu then
    f.probe.elim (C.ordinary ⟨_,h.mem⟩) (C.extra ⟨_,h.mem⟩)
  else 0

theorem fee_invalid {f} (h : ¬ Fee.Valid C.menu f) : C.fee f = 0 := dite_eq_right h

@[simp] theorem fee_ordinary : C.fee (.ordinary s.val) = C.ordinary s := by
  rw [fee, dite_eq_left (Fee.valid_ordinary s.prop)]; rfl

theorem fee_extra {s : C.menu} {p : Fee.Probe D}
    (h : Fee.Valid C.menu ⟨s.val,some p⟩) :
    C.fee ⟨s.val,some p⟩ = C.extra s p := by
  rw [fee,dite_eq_left h]; rfl

theorem all_fee {P : ℝ → Prop} (zero : P 0)
    (ordinary : ∀ s, P (C.ordinary s)) (extra : ∀ s p, P (C.extra s p)) (f) :
    P (C.fee f) := by
  rw [fee]
  split
  · cases f.probe with
    | none => exact ordinary _
    | some p => exact extra _ p
  · exact zero

end OAI.NumberTheory.ShaFiniteness.Cabinet
