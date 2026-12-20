module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Carpet
public import OAI.NumberTheory.RankCircuits.LT.Finite.Pad.Tilt
import Mathlib.Analysis.Matrix.Normed

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Pad

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {s : Finset Nat.Primes}

open scoped Matrix

abbrev Mat (K : Type) [Field K] [NumberField K] (s : Finset Nat.Primes) :=
  Matrix (Fin 2) (Fin 2) (Bin K s)

open scoped Matrix.Norms.Operator in
lemma openEmbedding_mat : IsOpenEmbedding (GL2.mat (R := Bin K s)) := by
  have hc : CompleteSpace (Mat K s) := inferInstanceAs (CompleteSpace (Fin 2 → Fin 2 → Bin K s))
  have h : IsOpenEmbedding (Units.val (α := Mat K s)) := Units.isOpenEmbedding_val
  exact h.comp (GL2.homeomorph (R := Bin K s)).isOpenEmbedding

namespace Carpet

variable (C : Carpet K s)

def cell (i j : Fin 2) := if i = 0 ∧ j = 1 then C.weft else C.warp

lemma thick (i j) : Thick (C.cell i j) := by
  rw [cell]
  split
  · exact C.thickWeft
  · exact C.thickWarp

@[no_expose] def grid : AddSubgroup (Mat K s) where
  carrier := {x | ∀ i j, x i j ∈ C.cell i j}
  zero_mem' _ _ := zero_mem _
  add_mem' hx hy i j := add_mem (hx i j) (hy i j)
  neg_mem' hx i j := neg_mem (hx i j)

lemma mem_grid (x : Mat K s) : x ∈ C.grid ↔ ∀ i j, x i j ∈ C.cell i j := by rfl

lemma entry (x : C.grid) (i j) : x.val i j ∈ C.cell i j :=
  (C.mem_grid _).mp x.property i j

lemma nhd_grid : (C.grid : Set (Mat K s)) ∈ 𝓝 0 := by
  change ∀ᶠ x : Mat K s in 𝓝 0, ∀ i j, x i j ∈ C.cell i j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have c : Continuous (fun x : Mat K s => x i j) := by fun_prop
  exact (c.tendsto 0) (C.thick i j).nhd

instance : CompactSpace C.grid :=
  isCompact_iff_compactSpace.mp
    (show IsCompact (C.grid : Set (Mat K s)) from
      isCompact_pi_infinite fun i => isCompact_pi_infinite fun j => (C.thick i j).compact)

lemma contract : Contract (pitch s) C.grid := by
  intro x
  rw [tendsto_subtype_rng]
  change Tendsto (fun z : ℕ × C.grid => pitch s ^ z.1 • z.2.val) _ (𝓝 0)
  simp_rw [← Nat.cast_smul_eq_nsmul (Bin K s), Nat.cast_pow]
  have h := ((tendsto_pitch K s).comp tendsto_fst).smul
    ((continuous_subtype_val.tendsto x).comp tendsto_snd)
  rwa [zero_smul] at h

def Clip (β : Bin K s) : Prop :=
  ∀ x y : C.grid, ∃ z : C.grid, β • (x.val*y.val) = pitch s • z.val

lemma eventually_clip : ∀ᶠ β in 𝓝 0, C.Clip β := by
  let u := (pitch_unit K s).unit
  have h : ∀ᶠ β in 𝓝 (0 : Bin K s), ∀ z : C.grid × C.grid,
      ((u⁻¹).val * β) • (z.1.val * z.2.val) ∈ C.grid := by
    apply eventual_all
    intro z
    rw [← nhds_prod_eq]
    have hc : Continuous (fun v : Bin K s × C.grid × C.grid =>
        ((u⁻¹).val * v.1) • (v.2.1.val * v.2.2.val)) := by fun_prop
    have ht := hc.tendsto (0,z)
    simp only [mul_zero, zero_smul] at ht
    exact ht C.nhd_grid
  refine h.mono fun β hβ x y => ⟨⟨_, hβ (x,y)⟩, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul (Bin K s)]
  change _ = u.val • (((u⁻¹).val * β) • (x.val * y.val))
  rw [← mul_smul, ← mul_assoc, Units.mul_inv, one_mul]

variable {C} {β : Bin K s}

lemma Clip.mem (h : C.Clip β) (x y : C.grid) : β • (x.val*y.val) ∈ C.grid := by
  obtain ⟨z, he⟩ := h x y
  rw [he]
  exact nsmul_mem z.property _

@[no_expose] def Clip.times (h : C.Clip β) (x y : C.grid) : C.grid :=
  ⟨_, h.mem x y⟩

lemma Clip.val_times (h : C.Clip β) (x y : C.grid) :
    (h.times x y).val = β • (x.val*y.val) := by rfl

@[fun_prop] lemma Clip.continuous_times (h : C.Clip β) :
    Continuous (fun z : C.grid × C.grid => h.times z.1 z.2) := by
  rw [continuous_induced_rng]
  simp only [Function.comp_def, Clip.val_times]
  fun_prop

lemma Clip.tilt {X : Type*} [AddCommGroup X] {f g F G : X → C.grid}
    (h : C.Clip β) (hf : Tilt (pitch s) f F) (hg : Tilt (pitch s) g G) :
    Tilt (pitch s) (fun x => h.times (f x) (g x)) (fun _ => 0) := by
  let b : C.grid →+ C.grid →+ C.grid :=
    { toFun := fun x =>
        { toFun := h.times x
          map_zero' := Subtype.ext (by simp [Clip.val_times])
          map_add' := fun y z => Subtype.ext (by simp [Clip.val_times,mul_add]) }
      map_zero' := AddMonoidHom.ext fun x => Subtype.ext
        (show (h.times 0 x).val = 0 by simp [Clip.val_times])
      map_add' := fun x y => AddMonoidHom.ext fun z => Subtype.ext
        (show (h.times (x+y) z).val = (h.times x z + h.times y z).val by
          simp [Clip.val_times,add_mul]) }
  refine hf.small hg b fun x y => ?_
  obtain ⟨z,e⟩ := h x y
  exact ⟨z, Subtype.ext e⟩

end Carpet

end Pad

end OAI.NumberTheory.RankCircuits.LT
