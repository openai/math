module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog.Cost
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.FusingFuse
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Serre.AbelBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain

/-!
# PP tests in the through-fog category

Elementary criteria in terms of cost limits. `cut_le` is the
key to passing cut inclusions through the limit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog

open Filter
open scoped Ac Topology ENNReal

variable [Serre.Available.{0}]
variable {I : Type} (g : Fog I)


omit [Serre.Available] in
theorem le_iff_defect {D : Ac} [Abel D] {X : D} (S T : Sb X) :
    S ≤ T ↔ IsZeroA (S.defect T) := by
  have : S.incl ≫ₐ T.proj = 0 ↔ IsZeroA (S.incl ≫ₐ T.proj).range.obj :=
    Serre.map_eq_zero (.id D) _
  rw [← Mor.le_ker_iff, Sb.ker_proj, Mor.range_seq, Sb.range_incl] at this
  exact this

theorem isZero_obj (X : ∀ i, g.C i) :
    IsZeroA (g.fuse.obj X) ↔ Tendsto (g.cost X) g.U.f (𝓝 0) :=
  g.zero_iff _

theorem isZero_of_seam {X : ∀ i, g.C i} {x : g.world}
    (a : g.fuse.Seam X x) :
    IsZeroA x ↔ Tendsto (g.cost X) g.U.f (𝓝 0) := by
  rw [← isZero_obj, ← g.ν_eq_zero, ← g.ν_eq_zero, g.ν_iso a.iso]

variable {X Y : ∀ i, g.C i} (S T : ∀ i, Sb (X i)) (f : ∀ i, Mor (X i) (Y i))

theorem cut_le :
    g.fuse.cut S ≤ g.fuse.cut T ↔
      Tendsto (g.cost fun i => (S i).defect (T i)) g.U.f (𝓝 0) :=
  (le_iff_defect ..).trans (g.isZero_of_seam ⟨(g.fuse.defect_iso S T).some⟩)

theorem ν_cut_defect :
    g.ν ((g.fuse.cut S).defect (g.fuse.cut T)) =
      g.ν (g.fuse.obj fun i => (S i).defect (T i)) :=
  (g.ν_iso (g.fuse.defect_iso S T).some).symm

theorem sends_cut (T : ∀ i, Sb (Y i)) :
    (g.fuse.map f).Sends (g.fuse.cut S) (g.fuse.cut T) ↔
      Tendsto (g.cost fun i => ((f i).push (S i)).defect (T i)) g.U.f (𝓝 0) := by
  rw [Mor.sends_iff_push, ← g.fuse.cut_push, cut_le]

theorem map_monic_iff :
    (g.fuse.map f).Monic ↔ Tendsto (g.cost fun i => (f i).ker.obj) g.U.f (𝓝 0) := by
  have : (g.fuse.map f).Monic ↔ IsZeroA (g.fuse.map f).ker.obj :=
    Serre.map_monic (.id g.world) _
  exact this.trans (g.isZero_of_seam ⟨(g.fuse.ker_iso f).some⟩)

theorem map_epic_iff :
    (g.fuse.map f).Epic ↔ Tendsto (g.cost fun i => (f i).range.quot) g.U.f (𝓝 0) := by
  have : (g.fuse.map f).Epic ↔ IsZeroA (g.fuse.map f).range.quot :=
    Serre.map_epic (.id g.world) _
  exact this.trans (g.isZero_of_seam ⟨(g.fuse.coker_iso f).some⟩)

theorem map_eq_zero_iff :
    g.fuse.map f = 0 ↔ Tendsto (g.cost fun i => (f i).range.obj) g.U.f (𝓝 0) := by
  have : g.fuse.map f = 0 ↔ IsZeroA (g.fuse.map f).range.obj :=
    Serre.map_eq_zero (.id g.world) _
  exact this.trans (g.isZero_of_seam ⟨(g.fuse.arrow_map f).range.obj_iso.some⟩)

variable {S T f}

omit [Serre.Available] in
theorem tendsto_zero_of_eventually (h : ∀ᶠ i in g.U.f, IsZeroA (X i)) :
    Tendsto (g.cost X) g.U.f (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h] with i hi
  erw [cost, Film.isZero _ hi, zero_div]

theorem cut_mono (h : ∀ᶠ i in g.U.f, S i ≤ T i) :
    g.fuse.cut S ≤ g.fuse.cut T :=
  (g.cut_le S T).mpr (g.tendsto_zero_of_eventually
    (h.mono fun _ hi => (le_iff_defect ..).mp hi))

theorem cut_congr (h : ∀ᶠ i in g.U.f, S i = T i) :
    g.fuse.cut S = g.fuse.cut T :=
  le_antisymm (g.cut_mono (h.mono fun _ e => e.le)) (g.cut_mono (h.mono fun _ e => e.ge))

theorem map_eq_zero (h : ∀ᶠ i in g.U.f, f i = 0) : g.fuse.map f = 0 := by
  refine (g.map_eq_zero_iff f).mpr (g.tendsto_zero_of_eventually ?_)
  filter_upwards [h] with i hi
  exact (Serre.map_eq_zero (.id (g.C i)) (f i)).mp hi

theorem map_congr {k : ∀ i, Mor (X i) (Y i)}
    (h : ∀ᶠ i in g.U.f, f i = k i) : g.fuse.map f = g.fuse.map k := by
  rw [← sub_eq_zero, sub_eq_add_neg, ← g.fuse.map_neg, ← g.fuse.map_add]
  exact g.map_eq_zero (h.mono fun _ e => by rw [e, add_neg_cancel])

theorem map_monic (h : ∀ᶠ i in g.U.f, (f i).Monic) : (g.fuse.map f).Monic := by
  refine (g.map_monic_iff f).mpr (g.tendsto_zero_of_eventually ?_)
  filter_upwards [h] with i hi
  exact (Serre.map_monic (.id (g.C i)) (f i)).mp hi

theorem map_epic (h : ∀ᶠ i in g.U.f, (f i).Epic) : (g.fuse.map f).Epic := by
  refine (g.map_epic_iff f).mpr (g.tendsto_zero_of_eventually ?_)
  filter_upwards [h] with i hi
  exact (Serre.map_epic (.id (g.C i)) (f i)).mp hi

theorem map_isIso (h : ∀ᶠ i in g.U.f, (f i).IsIso) : (g.fuse.map f).IsIso :=
  Mor.isIso_iff.mpr
    ⟨g.map_monic (h.mono fun _ a => a.monic), g.map_epic (h.mono fun _ a => a.epic)⟩

theorem iso_obj (h : ∀ᶠ i in g.U.f, Nonempty (IsoA (X i) (Y i))) :
    Nonempty (IsoA (g.fuse.obj X) (g.fuse.obj Y)) := by
  classical
  let f i : Mor (X i) (Y i) :=
    if hi : Nonempty (IsoA (X i) (Y i)) then hi.some.hom else 0
  refine ⟨(g.map_isIso (f := f) ?_).iso⟩
  filter_upwards [h] with i hi
  dsimp only [f]
  rw [dite_eq_left hi]
  exact IsoA.hom_isIso _

theorem cut_surjective (X : ∀ i, g.C i) : Function.Surjective (g.fuse.cut (X := X)) := by
  intro S
  obtain ⟨T,e⟩ := g.quo.sub_surj (C := g.sky) (X := X) S
  exact ⟨fun i => (Ac.eval _ i).sub T, (congrArg g.fuse.af.sub (Fuse.pack_eval T)).trans e⟩

theorem ν_bip (x y : g.world) :
    g.ν (bip x y) = g.ν x + g.ν y := by
  have e := (g.tendsto_cost (g.repr x)).add (g.tendsto_cost (g.repr y))
  apply tendsto_nhds_unique (g.tendsto_cost (g.repr (bip x y)))
  refine e.congr ?_
  intro i
  rw [← ENNReal.ofReal_add (g.nonneg ..) (g.nonneg ..)]
  dsimp only [cost]
  rw [← add_div, ← Film.cost_bip]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac Topology ENNReal

variable {I : Type}

/-- The unit gauge. -/
abbrev haze (U : UFrame I) (p : I → Film) : Fog I := { U, p }

namespace haze

variable (U : UFrame I) (p : I → Film)
variable {X Y : ∀ i, (p i).C}

theorem cost_eq (X : ∀ i, (p i).C) :
    (haze U p).cost X = fun i => (p i).ν (X i) :=
  funext fun _ => div_one _

variable [Serre.Available.{0}]

theorem tendsto (X : ∀ i, (p i).C) :
    Tendsto (fun i => ENNReal.ofReal ((p i).ν (X i))) U.f
      (𝓝 ((haze U p).ν ((haze U p).fuse.obj X))) := by
  simpa only [cost_eq] using! (haze U p).tendsto_cost X

theorem finite_iff (X : ∀ i, (p i).C) :
    (haze U p).Finite ((haze U p).fuse.obj X) ↔
      ∃ c : ℝ, ∀ᶠ i in U.f, (p i).ν (X i) ≤ c := by
  simpa only [cost_eq] using! (haze U p).finite_iff X

theorem isZero_obj (X : ∀ i, (p i).C) :
    IsZeroA ((haze U p).fuse.obj X) ↔ Tendsto (fun i => (p i).ν (X i)) U.f (𝓝 0) := by
  simpa only [cost_eq] using! (haze U p).isZero_obj X

theorem cut_le (S T : ∀ i, Sb (X i)) :
    (haze U p).fuse.cut S ≤ (haze U p).fuse.cut T ↔
      Tendsto (fun i => (p i).ν ((S i).defect (T i))) U.f (𝓝 0) := by
  simpa only [cost_eq] using! (haze U p).cut_le S T

end haze

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
