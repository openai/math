module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.FeeGlass

/-!
# Packet form of the two-chart fee lemma

Here `f` and `g` are row-wise linear charts. The packet column target
is a plain row array. The packet digit target `Z` receives a direct
sum of the individual realizations (via `δ`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates.FeeGlass

open ArithmeticGeometry.Langlands


open Submodule Play Digit

variable {p : ℕ} [Fact p.Prime]
local notation "A" => AinfC p
variable {C V Z : Type} [AddCommGroup V] [Module (AinfC p) V]
  [AddCommGroup C] [Module (AinfC p) C]
  [AddCommGroup Z] [Module (AinfC p) Z]
variable {ι : Type} {Y : ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module (AinfC p) (Y i)]

/-- Chart of one row through bracket depth `q`. -/
structure Reads (f : C →ₗ[A] V) (g : C →ₗ[A] Z) (q : ℚ)
    (U M : Submodule A V) (std src : Submodule A Z) : Prop where
  range_col : LinearMap.range f = U
  range_digit : LinearMap.range g = std
  ker : LinearMap.ker f ≤ LinearMap.ker g
  overlap : ∃ L : Submodule A C, LinearMap.ker g ≤ L ∧
    Same (sink q U) M (L.map f) ∧ L.map g = src

variable (f : ι → C →ₗ[AinfC p] V) (g : ∀ i, C →ₗ[AinfC p] Y i)
  (δ : ∀ i, Y i →ₗ[AinfC p] Z)

abbrev joint : (ι → C) →ₗ[A] (ι → V) :=
  LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i

lemma joint_apply (x : ι → C) (i) : joint f x i = f i (x i) := rfl

lemma columns_joint (L : ι → Submodule A C) :
    (columns L).map (joint f) = columns (fun i => (L i).map (f i)) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact mem_columns.mpr fun i => ⟨_, mem_columns.mp hx i, rfl⟩
  · intro y hy
    choose x hx hm using fun i => mem_map.mp (mem_columns.mp hy i)
    exact ⟨x, mem_columns.mpr hx, funext hm⟩

lemma columns_top : columns (fun _ : ι => (⊤ : Submodule A C)) = ⊤ := by ext; simp

lemma range_joint : LinearMap.range (joint f) = columns fun i => LinearMap.range (f i) := by
  rw [← Submodule.map_top, ← columns_top, columns_joint]
  simp

/-- Direct subsum, using the designated maps to the packet target. -/
def includeRows (L : ∀ i, Submodule A (Y i)) : Submodule A Z :=
  ⨆ i, (L i).map (δ i)

variable [Fintype ι]

def intoPacket : (ι → C) →ₗ[A] Z :=
  ∑ i, δ i ∘ₗ g i ∘ₗ LinearMap.proj i

lemma intoPacket_apply (x) : intoPacket g δ x = ∑ i, δ i (g i (x i)) := by
  simp [intoPacket]

lemma columns_packet (L : ι → Submodule A C) :
    (columns L).map (intoPacket g δ) = includeRows δ (fun i => (L i).map (g i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [intoPacket_apply, includeRows]
    exact sum_mem (fun i _ => mem_iSup_of_mem i
      ⟨_, ⟨_, mem_columns.mp hx i, rfl⟩, rfl⟩)
  · apply iSup_le
    rintro i _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨Pi.single i x, columns_single hx, ?_⟩
    rw [intoPacket_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp

lemma range_packet :
    LinearMap.range (intoPacket g δ) = includeRows δ (fun i => LinearMap.range (g i)) := by
  rw [← Submodule.map_top, ← columns_top, columns_packet]
  simp

/-- Compare fees for a mixed packet. The standard/digit source is a direct sum across rows;
`δ` is independent (the inclusions are jointly injective). -/
theorem compare_packet {q : ℚ} {s : ℝ} {t : ι → ℝ} (ht : ∀ i, t i / s ≤ q * logP p)
    {U M : ι → Submodule A V} {std src : ∀ i, Submodule A (Y i)}
    (hr : ∀ i, Reads (f i) (g i) q (U i) (M i) (std i) (src i))
    (hind : ∀ y : ∀ i, Y i, (∑ i, δ i (y i)) = 0 → ∀ i, y i = 0)
    {T : Module.End A (ι → V)} {P : Module.End A Z} (hP : Function.Injective P)
    {e : (ι → C) ≃ₗ[A] (ι → C)}
    (hf : ∀ x, joint f (e x) = T (joint f x))
    (hg : ∀ x, intoPacket g δ (e x) = P (intoPacket g δ x)) :
    columnFee s U ((columns M).map T) t =
      s * boxGap p (includeRows δ std)
        ((includeRows δ src).map P ⊔ includeRows δ (fun i => floorLat (t i / s) (std i))) := by
  choose L hker hL hsrc using fun i => (hr i).overlap
  let H (i : ι) : Submodule A C := floorLat (t i / s) ⊤
  refine (compare (L := columns L) (H := columns H) ht hP hf hg ?_ ?_ ?_ ?_ ?_).trans ?_
  · rw [range_joint, funext fun i => (hr i).range_col]
  · intro x hx
    rw [LinearMap.mem_ker, intoPacket_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have he : g i (x i) = 0 := (hr i).ker (show x i ∈ LinearMap.ker (f i)
        from congrFun (LinearMap.mem_ker.mp hx) i)
    rw [he, map_zero]
  · intro x hx
    rw [LinearMap.mem_ker, intoPacket_apply] at hx
    exact mem_columns.mpr fun i => hker i (hind (fun i => g i (x i)) hx i)
  · rw [Same, sink_all, columns_joint, columns_sup, columns_sup]
    exact congrArg columns (funext hL)
  · rw [columns_joint]
    exact congrArg columns (funext fun i => by
      dsimp [H]; rw [floor_image, Submodule.map_top, (hr i).range_col])
  · rw [range_packet, funext fun i => (hr i).range_digit, columns_packet, funext hsrc,
      columns_packet]
    rw [show (fun i => (H i).map (g i)) = (fun i => floorLat (t i / s) (std i)) from
      funext fun i => by dsimp [H]; rw [floor_image, Submodule.map_top, (hr i).range_digit]]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates.FeeGlass
