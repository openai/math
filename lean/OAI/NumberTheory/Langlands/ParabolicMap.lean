module

public import OAI.NumberTheory.Langlands.MGL.BasicMap
public import OAI.NumberTheory.Langlands.Parabolic

/-!
# Entrywise maps on parabolic groups
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

noncomputable section

variable {n : ℕ}

namespace Blocks

variable {ι : Type} [Fintype ι] [LinearOrder ι] (s : Blocks n ι)
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

lemma slice_val_map (g : MGL n R) (i j : ι) :
    s.slice (MGL.map f g).val i j = (s.slice g.val i j).map f := rfl

lemma map_block (d : ∀ i, MGL (s.size i) R) :
    MGL.map f (s.block d) = s.block fun i => MGL.map f (d i) := by
  refine s.mgl_ext fun i j => ?_
  rw [slice_val_map]
  by_cases h : i = j
  · subst j
    rw [slice_block, slice_block]
    rfl
  · rw [s.slice_block_of_ne _ h, s.slice_block_of_ne _ h]
    ext; exact map_zero f

lemma map_mem_parabolic {g : MGL n R} (hg : g ∈ s.parabolic R) :
    MGL.map f g ∈ s.parabolic S := by
  refine s.mem_parabolic.mpr fun i j h => ?_
  rw [Matrix.GeneralLinearGroup.map_apply, s.mem_parabolic.mp hg h, map_zero]

lemma map_mem_parabolic_iff (hf : Function.Injective f) (g : MGL n R) :
    MGL.map f g ∈ s.parabolic S ↔ g ∈ s.parabolic R := by
  refine ⟨fun hg => s.mem_parabolic.mpr fun i j h => hf ?_, s.map_mem_parabolic f⟩
  rw [map_zero]
  exact s.mem_parabolic.mp hg h

lemma map_mem_unipotent {g : MGL n R} (hg : g ∈ s.unipotent R) :
    MGL.map f g ∈ s.unipotent S := by
  refine s.mem_unipotent.mpr fun i j h => ?_
  rw [Matrix.GeneralLinearGroup.map_apply, s.mem_unipotent.mp hg h, Matrix.one_apply,
    Matrix.one_apply]
  split <;> simp

lemma map_mem_unipotent_iff (hf : Function.Injective f) (g : MGL n R) :
    MGL.map f g ∈ s.unipotent S ↔ g ∈ s.unipotent R := by
  refine ⟨fun hg => s.mem_unipotent.mpr fun i j h => hf ?_, s.map_mem_unipotent f⟩
  refine (s.mem_unipotent.mp hg h).trans ?_
  rw [Matrix.one_apply, Matrix.one_apply]
  split <;> simp

lemma map_mem_lower {g : MGL n R} (hg : g ∈ s.lower R) :
    MGL.map f g ∈ s.lower S := by
  rw [mem_lower_iff_transpose, ← MGL.map_transpose]
  exact s.map_mem_parabolic f (s.mem_lower_iff_transpose.mp hg)

lemma map_mem_lower_iff (hf : Function.Injective f) (g : MGL n R) :
    MGL.map f g ∈ s.lower S ↔ g ∈ s.lower R := by
  rw [mem_lower_iff_transpose, mem_lower_iff_transpose,
    ← MGL.map_transpose, s.map_mem_parabolic_iff f hf]

lemma map_mem_lowerUnipotent {g : MGL n R} (hg : g ∈ s.lowerUnipotent R) :
    MGL.map f g ∈ s.lowerUnipotent S := by
  rw [mem_lowerUnipotent_iff_transpose, ← MGL.map_transpose]
  exact s.map_mem_unipotent f (s.mem_lowerUnipotent_iff_transpose.mp hg)

lemma map_mem_lowerUnipotent_iff (hf : Function.Injective f) (g : MGL n R) :
    MGL.map f g ∈ s.lowerUnipotent S ↔ g ∈ s.lowerUnipotent R := by
  rw [mem_lowerUnipotent_iff_transpose, mem_lowerUnipotent_iff_transpose,
    ← MGL.map_transpose, s.map_mem_unipotent_iff f hf]

/-- Entrywise map on `parabolic`. -/
def parabolicMap : s.parabolic R →* s.parabolic S :=
  ((MGL.map f).comp (s.parabolic R).subtype).codRestrict _
    fun g => s.map_mem_parabolic f g.2

@[simp]
lemma coe_parabolicMap (g : s.parabolic R) :
    (s.parabolicMap f g).1 = MGL.map f g.1 := rfl

/-- Entrywise map on `unipotent`. -/
def unipotentMap : s.unipotent R →* s.unipotent S :=
  ((MGL.map f).comp (s.unipotent R).subtype).codRestrict _
    fun g => s.map_mem_unipotent f g.2

@[simp]
lemma coe_unipotentMap (g : s.unipotent R) :
    (s.unipotentMap f g).1 = MGL.map f g.1 := rfl

/-- Entrywise map on `lower`. -/
def lowerMap : s.lower R →* s.lower S :=
  ((MGL.map f).comp (s.lower R).subtype).codRestrict _
    fun g => s.map_mem_lower f g.2

@[simp]
lemma coe_lowerMap (g : s.lower R) :
    (s.lowerMap f g).1 = MGL.map f g.1 := rfl

/-- Entrywise map on `lowerUnipotent`. -/
def lowerUnipotentMap : s.lowerUnipotent R →* s.lowerUnipotent S :=
  ((MGL.map f).comp (s.lowerUnipotent R).subtype).codRestrict _
    fun g => s.map_mem_lowerUnipotent f g.2

@[simp]
lemma coe_lowerUnipotentMap (g : s.lowerUnipotent R) :
    (s.lowerUnipotentMap f g).1 = MGL.map f g.1 := rfl

lemma proj_parabolicMap (g : s.parabolic R) (i : ι) :
    s.proj (s.parabolicMap f g) i = MGL.map f (s.proj g i) := rfl

lemma lowerProj_lowerMap (g : s.lower R) (i : ι) :
    s.lowerProj (s.lowerMap f g) i = MGL.map f (s.lowerProj g i) := rfl

end Blocks

namespace MGL

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

abbrev unipMap : unip n R →* unip n S := (Blocks.ones n).unipotentMap f

lemma map_mem_unip {g : MGL n R} (h : g ∈ unip n R) : map f g ∈ unip n S :=
  (Blocks.ones n).map_mem_unipotent f h

lemma simpleSum_map (g : MGL n R) :
    simpleSum (map f g) = f (simpleSum g) := by
  simp [simpleSum, apply_ite f]

end MGL

end

end OAI.NumberTheory.Langlands
