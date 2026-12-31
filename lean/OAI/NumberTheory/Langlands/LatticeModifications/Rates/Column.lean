module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Play
import OAI.Combinatorics.Langlands.CyclicWalkGap

/-!
# Rational column algebra

Preliminaries for verifying mixed-column circuits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open ArithmeticGeometry.Langlands

open Digit
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
local notation "R" => AinfC p
variable {V : Type*} [AddCommGroup V] [Module (AinfC p) V]
local notation "Lat" => Submodule R V
variable {ι : Type*}

variable {U : Submodule (AinfC p) V} {L : ι → Submodule (AinfC p) V}

theorem sink_le (q : ℚ) (U : Lat) : sink q U ≤ U :=
  Submodule.map_le_iff_le_comap.mpr fun _ hx ↦ U.smul_mem _ hx

theorem mem_sink {q : ℚ} {x : V} :
    x ∈ sink q U ↔ ∃ y ∈ U, boxBracket p q • y = x := Submodule.mem_map

@[simp]
theorem sink_zero (U : Lat) : sink 0 U = U := by
  simp only [sink, boxBracket_zero, one_smul, Submodule.map_id]

theorem sink_anti {q q' : ℚ} (h : q ≤ q') (U : Lat) : sink q' U ≤ sink q U := by
  obtain ⟨a, e⟩ := boxBracket_dvd p h
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_sink.mp hx
  exact mem_sink.mpr ⟨a • y, U.smul_mem _ hy, by rw [e, mul_smul]⟩

@[simp]
theorem mem_columns {x : ι → V} : x ∈ columns L ↔ ∀ i, x i ∈ L i := by
  simp [columns]

theorem columns_mono {L' : ι → Lat} (h : L ≤ L') : columns L ≤ columns L' :=
  fun _ hx ↦ mem_columns.mpr fun i ↦ h i (mem_columns.mp hx i)

theorem columns_sup (L L' : ι → Lat) :
    columns L ⊔ columns L' = columns (fun i ↦ L i ⊔ L' i) := by
  refine le_antisymm (sup_le (columns_mono fun _ ↦ le_sup_left) ?_) ?_
  · exact columns_mono fun _ ↦ le_sup_right
  · intro x hx
    choose y hy z hz e using fun i ↦ Submodule.mem_sup.mp (mem_columns.mp hx i)
    exact Submodule.mem_sup.mpr ⟨y, mem_columns.mpr hy, z, mem_columns.mpr hz, funext e⟩

theorem columns_single [DecidableEq ι] {i : ι} {x : V} (hx : x ∈ L i) :
    Pi.single i x ∈ columns L := by
  rw [mem_columns]
  intro j
  by_cases h : j = i
  · subst i; simpa using hx
  rw [Pi.single_eq_of_ne h]
  exact zero_mem _

namespace Play

open Combinatorics.Langlands

open Submodule

/-- Precision-tagged equality. -/
def Same {D : Type*} [SemilatticeSup D] (n a b : D) : Prop :=
  a ⊔ n = b ⊔ n

section
variable {D : Type*} [SemilatticeSup D] {m n a b c : D}

theorem Same.trans (h : Same m a b) (g : Same m b c) : Same m a c :=
  Eq.trans h g

theorem Same.of_le (h : a ≤ b ⊔ m) (g : b ≤ a ⊔ m) : Same m a b :=
  le_antisymm (sup_le h le_sup_right) (sup_le g le_sup_right)

theorem Same.mono (h : Same m a b) (mn : m ≤ n) : Same n a b := by
  unfold Same at *
  rw [← sup_eq_right.mpr mn, ← sup_assoc, h, sup_assoc]

end

/-- Diagonal action by a tuple of brackets. -/
def diag (q : ι → ℚ) : (ι → V) →ₗ[R] (ι → V) where
  toFun x i := boxBracket p (q i) • x i
  map_add' _ _ := funext fun _ ↦ smul_add ..
  map_smul' _ _ := funext fun _ ↦ smul_comm ..

local notation "All" => Submodule R (ι → V)
variable (B : ι → Submodule (AinfC p) V)

/-- Cutoffs at given precisions. -/
def noise (d : ι → ℚ) : All := columns fun i ↦ sink (d i) (B i)

theorem noise_le (d : ι → ℚ) : noise B d ≤ columns B :=
  columns_mono fun _ ↦ sink_le ..

theorem noise_anti {d e : ι → ℚ} (h : d ≤ e) : noise B e ≤ noise B d :=
  columns_mono fun i ↦ sink_anti (h i) _

theorem same_columns {d : ι → ℚ} {L' : ι → Lat}
    (h : ∀ i, L i ⊔ sink (d i) (B i) = L' i ⊔ sink (d i) (B i)) :
    Same (noise B d) (columns L) (columns L') := by
  unfold Same noise
  rw [columns_sup, columns_sup, funext h]

theorem noise_eq (q : ι → ℚ) : noise B q = (columns B).map (diag q) := by
  apply le_antisymm
  · intro x hx
    choose y hy e using fun i ↦ mem_sink.mp (mem_columns.mp hx i)
    exact mem_map.mpr ⟨y, mem_columns.mpr hy, funext e⟩
  · exact map_le_iff_le_comap.mpr fun x hx ↦ mem_columns.mpr fun i ↦
      mem_sink.mpr ⟨x i, mem_columns.mp hx i, rfl⟩

@[simp]
theorem noise_zero : noise B 0 = columns B := by
  simp only [noise, Pi.zero_apply, sink_zero]

variable {q d : ι → ℚ}

theorem diag_add (hq : 0 ≤ q) (hd : 0 ≤ d) :
    diag (p := p) (V := V) (q + d) = diag q ∘ₗ diag d := by
  apply LinearMap.ext
  intro x
  funext i
  exact (congrArg (· • x i) (boxBracket_add p (hq i) (hd i))).trans (mul_smul ..)

@[simp]
theorem diag_zero : diag (p := p) (V := V) (ι := ι) 0 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  funext i
  change boxBracket p 0 • _ = x i
  rw [boxBracket_zero, one_smul]

theorem noise_add (hq : 0 ≤ q) (hd : 0 ≤ d) :
    noise B (q + d) = (noise B d).map (diag q) := by
  rw [noise_eq, noise_eq, diag_add hq hd, map_comp]

/-- Parallel profile at diagonal heating q. -/
def slide (q : ι → ℚ) (M : All) : All :=
  columns B ⊓ M.comap (diag q)

theorem slide_zero {M : All} (h : M ≤ columns B) : slide B 0 M = M := by
  rw [slide, diag_zero, comap_id, inf_eq_right.mpr h]

theorem slide_add (hq : 0 ≤ q) (hd : 0 ≤ d) (M : All) :
    slide B (q + d) M = slide B d (slide B q M) := by
  have incl : columns B ≤ (columns B).comap (diag d) := by
    rw [← map_le_iff_le_comap, ← noise_eq]
    exact noise_le B _
  rw [slide, slide, slide, comap_inf, ← inf_assoc, inf_eq_left.mpr incl,
    diag_add hq hd, comap_comp]

-- modular identity
theorem slide_sup (q : ι → ℚ) (M : All) {N : All} (h : N ≤ columns B) :
    slide B q (M ⊔ N.map (diag q)) = slide B q M ⊔ N := by
  rw [slide, slide, comap_sup_map]
  exact (inf_sup_assoc_of_le _ h).symm

variable {B}

theorem Same.slide {M N : All} (h : Same (noise B (q+d)) M N)
    (hq : 0 ≤ q) (hd : 0 ≤ d) :
    Same (noise B d) (slide B q M) (slide B q N) := by
  unfold Same at *
  rw [noise_add B hq hd] at h
  rw [← slide_sup _ _ _ (noise_le B d), h, slide_sup _ _ _ (noise_le B d)]

/-! ### Shears -/

variable [Fintype ι] [DecidableEq ι] [Module ℚ V]

/-- Shorthand. Row `j` += `a` × row `i`. -/
def shear (i j : ι) (a : ℚ) : (ι → V) →ₗ[R] (ι → V) :=
  rows R (Matrix.transvection j i a)

variable {i j k : ι} {a : ℚ}

theorem shear_apply (x : ι → V) :
    shear (p := p) i j a x = x + Pi.single j (a • x i) :=
  rows_transvection ..

theorem shear_other (h : k ≠ j) (x : ι → V) :
    shear (p := p) i j a x k = x k := by
  rw [shear_apply, Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

theorem shear_here (x : ι → V) :
    shear (p := p) i j a x j = x j + a • x i := by
  rw [shear_apply, Pi.add_apply, Pi.single_eq_same]

theorem shear_neg (h : i ≠ j) (a : ℚ) (x : ι → V) :
    shear (p := p) i j a (shear (p := p) i j (-a) x) = x := by
  rw [shear_apply, shear_other h, shear_apply, neg_smul, Pi.single_neg, neg_add_cancel_right]

/-- Admissible shear. -/
structure OK (B : ι → Lat) (i j : ι) (a : ℚ) : Prop where
  ne : i ≠ j
  map : (B i).map (a • LinearMap.id) ≤ B j

namespace OK

variable (ok : OK B i j a)
include ok

theorem bij : Function.Bijective (shear (p := p) (V := V) i j a) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨shear (p := p) i j (-a), by
      intro x
      simpa only [neg_neg] using shear_neg (p := p) ok.ne (-a) x,
      shear_neg ok.ne a⟩

theorem ambient : (columns B).map (shear i j a) = columns B := by
  have bump {x : ι → V} (hx : x ∈ columns B) :
      Pi.single j (a • x i) ∈ columns B :=
    columns_single (ok.map (mem_map.mpr ⟨_, mem_columns.mp hx i, rfl⟩))
  apply le_antisymm
  · rw [map_le_iff_le_comap]
    intro x hx
    rw [mem_comap, shear_apply]
    exact add_mem hx (bump hx)
  · intro x hx
    refine mem_map.mpr ⟨_, ?_, shear_neg ok.ne a x⟩
    rw [shear_apply, neg_smul, Pi.single_neg]
    exact add_mem hx (neg_mem (bump hx))

theorem commute (tie : q i = q j) :
    shear (p := p) (V := V) i j a ∘ₗ diag q = diag q ∘ₗ shear i j a := by
  apply LinearMap.ext
  intro x
  funext k
  change shear (p := p) i j a (diag (p := p) q x) k =
    boxBracket p (q k) • shear (p := p) i j a x k
  rcases eq_or_ne k j with rfl|ne
  · rw [shear_here, shear_here, smul_add]
    congr 1
    change a • boxBracket p (q i) • x i = _
    rw [tie, smul_comm]
  rw [shear_other ne, shear_other ne]
  rfl

theorem preserve (tie : q i = q j) :
    (noise B q).map (shear i j a) = noise B q := by
  rw [noise_eq, ← map_comp, ok.commute tie, map_comp, ok.ambient]

theorem same (tie : q i = q j) {M N : All}
    (h : Same (noise B q) M N) :
    Same (noise B q) (M.map (shear i j a)) (N.map (shear i j a)) := by
  unfold Same at *
  rw [← ok.preserve tie, ← Submodule.map_sup, h, Submodule.map_sup]

theorem slide_map (tie : q i = q j) (M : All) :
    slide B q (M.map (shear i j a)) = (slide B q M).map (shear i j a) := by
  apply comap_injective_of_surjective ok.bij.surjective
  rw [comap_map_eq_of_injective ok.bij.injective, slide, comap_inf,
    ← comap_comp, ← ok.commute tie, comap_comp, comap_map_eq_of_injective ok.bij.injective]
  have e : (columns B).comap (shear i j a) = columns B :=
    (congrArg (comap (shear i j a)) ok.ambient).symm.trans
      (comap_map_eq_of_injective ok.bij.injective _)
  rw [e]
  rfl

end OK

end Play
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
