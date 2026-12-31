module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Frost
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.TrajWindow
import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-!
# Drift and separation of reductions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup Scope Scope.Quake Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}

namespace FieldSetup.Scope.Quake
namespace SameReduction

variable {x y z : q.String s}

lemma via_box_iff : SameReduction x y ↔
    ∃ d > 0, Tags.String.Box (Fr.ideal p) (fun _ ↦ d) x y :=
  ⟨fun ⟨_,h,u,v⟩ ↦ ⟨_,h,⟨u,v⟩⟩, fun ⟨_,h,t⟩ ↦ ⟨_,h,t.lat,t.aux⟩⟩

private lemma flip (h : SameReduction x y) : SameReduction y x := by
  rw [via_box_iff] at *
  obtain ⟨_,d,h⟩ := h
  exact ⟨_,d,h.symm⟩

private lemma link (h : SameReduction x y) (k : SameReduction y z) : SameReduction x z := by
  rw [via_box_iff] at *
  obtain ⟨a,d,h⟩ := h
  obtain ⟨b,e,k⟩ := k
  exact ⟨min a b, lt_min d e, (h.mono (fun _ _ ↦ Fr.ideal_anti) (fun _ ↦ min_le_left ..)).trans
    (k.mono (fun _ _ ↦ Fr.ideal_anti) (fun _ ↦ min_le_right ..))⟩

private lemma turn (h : SameReduction x y) (j) :
    SameReduction (q.shift j x) (q.shift j y) := by
  obtain ⟨_,d,h,k⟩ := h
  refine ⟨_, d, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [shift_lat, shift_lat]; exact (h i).smul (.refl ..)
  · rw [shift_aux, shift_aux]; exact k i

end SameReduction

namespace Site

def MatchAt (x y : q.Site s) (w : l.Window) : Prop :=
  (x.window w).label = y.label ∧ SameReduction (x.window w).string y.string

namespace MatchAt

variable {x y z : q.Site s} {w v : l.Window}

lemma common (h : x.MatchAt y w) : (x.window w).Common y := by
  obtain ⟨e,_,d,h,-⟩ := h
  refine ⟨e, ?_⟩
  rw [plate_degree, plate_degree]
  exact (h (Fin.last _)).redDegree d

variable [HaveLocale]

lemma trans (h : x.MatchAt y w) (k : y.MatchAt z v) : x.MatchAt z (w*v) := by
  rw [MatchAt, window_mul]
  exact ⟨(h.common.window v).1.trans k.1, (h.2.turn _).link k.2⟩

lemma symm (h : x.MatchAt y w) : y.MatchAt x w⁻¹ := by
  have hr : x = ((x.window w).window w⁻¹) := by rw [← window_mul, mul_inv_cancel, window_one]
  rw [hr]
  exact ⟨(h.common.window w⁻¹).1.symm, (h.2.turn _).flip⟩

end MatchAt
end Site
end FieldSetup.Scope.Quake

namespace SeedPatch
open Rates

theorem Distinct.of_not_frostApart [HaveLocale]
    {τ : Type} {P : τ → SeedPatch q s} {V} (hP : Distinct P V)
    {i j : τ} {g h} (hg : g ∈ (P i).mask) (hh : h ∈ (P j).mask)
    {u v} {x y : q.Site s}
    (hx : x.MatchAt ((P i).mark g) u)
    (hy : y.MatchAt ((P j).mark h) v)
    {m : Micro}
    (hsmall : ∀ z ∈ S.chart.cube m.coldSide, u.1⁻¹ * z * v.1 ∈ V)
    (hxy : ¬ FrostApart m x y) :
    i = j ∧ (g * u.1⁻¹)⁻¹ * (h * v.1⁻¹) ∈ S.chart.cube m.coldSide := by
  unfold FrostApart at hxy
  push Not at hxy
  obtain ⟨z,hz,eqn,hred⟩ := hxy
  have hxy : x.MatchAt y z := ⟨eqn.1, hred⟩
  have hm := (hx.symm.trans hxy).trans hy
  obtain ⟨e,t⟩ := hP _ _ hg _ _ hh (u⁻¹*z*v) (hsmall _ hz) hm.common hm.2
  change g * (u.1⁻¹ * z.1 * v.1) = h at t
  rw [← t]
  refine ⟨e, ?_⟩
  convert hz using 2
  group

end SeedPatch
end OAI.NumberTheory.Langlands.LatticeModifications
