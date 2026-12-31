module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna

/-! Joint show closure. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Supply Terrain _root_.Filter _root_.Topology
open scoped Classical

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
    {D : Dress} {J : Type*} [Fintype J] {z : ℝ}

namespace Show
variable (G : J → Show S f D)
noncomputable def combo : Show S f D :=
  fun m => Finset.univ.biUnion fun j => G j m

lemma sub_combo (m j) : G j m ⊆ combo G m :=
  fun _ h => Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,h⟩

lemma combo_thin (h : ∀ j, (G j).Thin) : (combo G).Thin := by
  have lim : Tendsto (fun m => ∑ j, ((G j m).card : ℝ) * Rates.super m)
      (comap Micro.M atTop) (𝓝 0) :=
    (Finset.sum_const_zero (s := Finset.univ) (M := ℝ) (ι := J)) ▸
      tendsto_finsetSum _ (fun j _ => h j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
  · intro m;exact mul_nonneg (Nat.cast_nonneg _) (Rates.super_pos _).le
  · intro m
    dsimp only
    rw [← Finset.sum_mul,← Nat.cast_sum]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_biUnion_le) (Rates.super_pos _).le

end Show

namespace Antenna
variable [GenericKit.{0}] [VelocityKit.{0}] {a a' : Antenna S B b f t}
  {G : J → Show S f D}

lemma combo_guards (h : ∀ j, a.Guards (G j)) : a.Guards (Show.combo G) := by
  intro lo pos
  filter_upwards [eventually_all.mpr fun j => h j lo pos]
    with i k c on d le x mem r hr
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hr
  exact k j c on d le x mem r hj

lemma combo_good (h : ∀ j, Good a a' (G j) z) : Good a a' (Show.combo G) z := by
  refine ⟨?_,Show.combo_thin G fun j => (h j).thin, combo_guards fun j => (h j).left,
    combo_guards fun j => (h j).right⟩
  filter_upwards [eventually_all.mpr fun j => (h j).fits] with m k r hr
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hr
  exact k j r hj

lemma Watches.sub {P : a.s.Party a.o D} {G H : Show S f D} (h : a.Watches G P)
    (sub : ∀ m, H m ⊆ G m) : a.Watches H P :=
  h.mono fun _ => Exists.imp fun _ => And.imp_right (Gallery.Shows.mono (sub _))

lemma Watches.of_combo {P : a.s.Party a.o D} (h : a.Watches (Show.combo G) P) (j) :
    a.Watches (G j) P := h.sub fun m => Show.sub_combo G m j

end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
