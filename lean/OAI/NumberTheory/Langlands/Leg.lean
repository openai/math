module

public import OAI.NumberTheory.Langlands.LatticeModifications.Summit
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic
import OAI.NumberTheory.Langlands.Plaque.Geo.OK.Fare
import OAI.NumberTheory.Langlands.Plaque.GeoPi

/-!
# Leg projections on joint labels
-/

public section
namespace OAI.NumberTheory.Langlands

open Plaque Plaque.Geo

section
variable {J D H : Type} [Group J] [Group H] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D] [TopologicalSpace H]
  {G : Geo J D H} (ok : G.OK) {Ω : Set H}
include ok

private lemma sure (h : Ω.Nonempty) (b) :
    Function.Surjective (Track.leg b : G.Track Ω → D) := by
  intro d
  obtain ⟨g,hg⟩ := h
  cases b
  · exact ⟨⟨d,g,hg⟩,rfl⟩
  refine ⟨⟨G.shift d g⁻¹,g,hg⟩,?_⟩
  exact (ok.shift_shift _ _ _).trans (by rw [inv_mul_cancel,ok.shift_one])

private lemma tandem {x y : G.Track Ω}
    (l : x.left = y.left) (r : x.right = y.right) : x = y := by
  refine Track.ext l (mul_inv_eq_one.mp (ok.free_offset x.left _ 1 ?_).1)
  unfold Track.right at r
  rw [ok.as_shift,← ok.shift_shift,r,ok.shift_shift,mul_inv_cancel,ok.shift_one,l]
end

namespace LatticeModifications

open Wall MGL

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
  {Ω : Set (Offset S.n K)}
  [HaveLocale]

lemma Spire.Marks.unique {d d' : l.Imprint Ω} {x}
    (m : s.Marks d x) (m' : s.Marks d' x) : d = d' :=
  letI := l.action
  letI := piAction l.J (AutoSpace S.n K) Unit
  tandem (l.geometry_OK.pi Unit)
    (funext fun ⟨⟩ => m.left.trans m'.left.symm)
    (funext fun ⟨⟩ => m.right.trans m'.right.symm)

namespace FieldSetup.Scope

variable (l) (h : Ω.Nonempty)

lemma exists_view (b) :
    ∃ v : (l.imprint h).View (l.setting Unit), ∀ x,
      v.project ((l.imprint h).etch x) = (l.setting Unit).etch (Track.leg b x) := by
  let := l.action
  let := piAction l.J (AutoSpace S.n K) Unit
  have hn : ((fun x : Unit → _ => x ()) ⁻¹' Ω).Nonempty := ⟨fun _ => h.some,h.some_mem⟩
  have ok := l.geometry_OK.pi Unit
  exact Setting.exists_view _ (sure ok hn _)
    (fun j x => ok.leg_trans j.unop x b)
    (fun _ => ok.track_leg_large hn b)

lemma small_leg (b) (s : Set (l.setting Unit).D) :
    letI := (l.setting Unit).action
    letI := (l.imprint h).action
    s ∈ (l.setting Unit).plaques.small →
    Track.leg b ⁻¹' s ∈ (l.imprint h).plaques.small := by
  let := l.action
  let := piAction l.J (AutoSpace S.n K) Unit
  exact (l.geometry_OK.pi Unit).track_leg_small ⟨fun _ => h.some,h.some_mem⟩ b

end FieldSetup.Scope

end LatticeModifications
end OAI.NumberTheory.Langlands
