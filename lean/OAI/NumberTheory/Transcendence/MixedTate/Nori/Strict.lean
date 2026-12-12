module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Fiber
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Strict
public import OAI.NumberTheory.Transcendence.Groups.RSys.StrictKernel

/-!
# Gauges realize the entire group for Nori systems

And a kernel criterion for generation by any subclass.
-/

public section

namespace OAI.NumberTheory.Transcendence.MixedTate

open Groups

variable [Cell.HBFinite] [Cell.Frames.Existence]

lemma NSys.cells_strictSlots : cells.StrictSlots := by
  apply (GSys.cells_strictSlots qbarMap).transfer
  · rintro ⟨_,_,_,b,rfl⟩
    exact ⟨_, (Cell.Frames.ofB b).cells_nsys, rfl⟩
  · rintro ⟨_,_,_,r,rfl⟩
    exact ⟨_, Cell.cells_gsys qbarMap r.b, rfl⟩

lemma isNoriSys_strictSlots : IsNoriSys.StrictSlots :=
  NSys.cells_strictSlots.generate

namespace IsNoriSys

variable [NGaugeJumps] {n : Type} [DecidableEq n] [Fintype n] {X : NSys n}

lemma group_eq_range (hx : IsNoriSys X) : SetLike.coe X.group = Set.range X.T :=
  isNoriSys_strictSlots.group_eq hx hx.jump_mem_range

lemma mem_group (hx : IsNoriSys X) {a} : a ∈ X.group ↔ ∃ g, X.T g = a :=
  Set.ext_iff.mp hx.group_eq_range a


variable [RSys.GenerationByKernel.{1}]

lemma generate_iff (hx : IsNoriSys X) {p : RSys.Pred qbar (Gauge qbarMap)}
    (hp : p ≤ IsNoriSys) :
    p.Generate X ↔ ∀ g, (∀ v : p.Obj, v.sys.T g = 1) → X.T g = 1 :=
  isNoriSys_strictSlots.generate_iff_kernel tensorClosed_isNoriSys
    (fun v => jump_mem_range v.prop) hp hx

lemma generatedBy_iff (hx : IsNoriSys X)
    {m : Type} [DecidableEq m] [Fintype m] {Y : NSys m} (hy : IsNoriSys Y) :
    X.GeneratedBy Y ↔ ∀ g, Y.T g = 1 → X.T g = 1 := by
  rw [RSys.GenerationByKernel.criterion]
  constructor
  · intro h g e
    apply h
    rw [← e]
    exact (Y.sum X).T_mem_group g
  · intro h b hb
    obtain ⟨g,e⟩ := (mem_group (.sum hy hx)).mp hb
    obtain ⟨h',rfl⟩ := Prod.mk.inj (glSum_injective e)
    exact h g h'

end IsNoriSys

end OAI.NumberTheory.Transcendence.MixedTate
