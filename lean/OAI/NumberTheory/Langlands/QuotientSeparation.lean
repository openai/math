module

public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
public import OAI.NumberTheory.Langlands.CompactUnitary
import OAI.NumberTheory.Langlands.LieUnits
import OAI.NumberTheory.Langlands.PeterWeyl

/-!
# Quotients of unitary representations; separation and cofinality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.URep

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- Homomorphism into the units of the matrix algebra. -/
def matrixG (X : URep K) : K →ₜ* (Matrix (Fin X.dim) (Fin X.dim) ℂ)ˣ :=
  ⟨X.ρ.toHomUnits, Units.continuous_iff.mpr ⟨X.continuous_ρ, X.continuous_ρ.comp continuous_inv⟩⟩

@[simp] lemma matrixG_val (X : URep K) (g : K) : (X.matrixG g).val = X.ρ g := rfl

lemma matrixG_ker (X : URep K) : X.matrixG.toMonoidHom.ker = X.ρ.ker :=
  Subgroup.ext fun g => show X.matrixG g = 1 ↔ X.ρ g = 1 from
    ⟨congrArg Units.val, fun h => Units.ext h⟩

variable [CompactSpace K]

/-- The smallest quotient supporting a representation. -/
@[no_expose] def lieQuotient (X : URep K) : LieQuotient K :=
  LieQuotient.ofHom X.matrixG

@[simp] lemma kernel_lieQuotient (X : URep K) : X.lieQuotient.kernel = X.ρ.ker :=
  X.matrixG_ker

variable (X : URep K) {q : LieQuotient K}

@[no_expose] def descendG (h : X.lieQuotient ≤ q) :
    q.G →ₜ* (Matrix (Fin X.dim) (Fin X.dim) ℂ)ˣ :=
  q.lift X.matrixG h

lemma descendG_proj (h : X.lieQuotient ≤ q) (g : K) :
    X.descendG h (q.proj g) = X.matrixG g :=
  q.lift_proj _ _ _

/-- Model on any level fine enough. -/
def onQuotient (h : X.lieQuotient ≤ q) : URep q.G where
  dim := X.dim
  ρ := (Units.coeHom _).comp (X.descendG h).toMonoidHom
  continuous_ρ := Units.continuous_val.comp (map_continuous (X.descendG h))
  unitary g := by
    obtain ⟨g, rfl⟩ := q.proj_surjective g
    change (X.descendG h (q.proj g)).val ∈ _
    rw [descendG_proj, matrixG_val]
    exact X.unitary g

lemma onQuotient_proj (h : X.lieQuotient ≤ q) (g : K) :
    (X.onQuotient h).ρ (q.proj g) = X.ρ g :=
  congrArg Units.val (X.descendG_proj h g)

end OAI.NumberTheory.Langlands.URep

open Set Filter Topology TopologicalSpace

namespace OAI.NumberTheory.Langlands.LieQuotient

variable {K : Type*} [Group K] [TopologicalSpace K]

lemma nhds_detection (q : LieQuotient K) :
    ∃ U ∈ 𝓝 (1 : K), ∀ H : Subgroup K, (H : Set K) ⊆ U → H ≤ q.kernel := by
  obtain ⟨V, hV, h⟩ := IsLie.nss_zpow q.G
  refine ⟨q.proj ⁻¹' V, (map_continuous q.proj).continuousAt.preimage_mem_nhds
    (by simpa using hV), fun H hH g hg => (q.proj_eq_one _).mp (h _ ?_)⟩
  intro n
  rw [← map_zpow]
  exact hH (H.zpow_mem hg n)

variable [IsTopologicalGroup K] [CompactSpace K] [T2Space K]

lemma separates {x y : K} (h : x ≠ y) : ∃ q : LieQuotient K, q.proj x ≠ q.proj y := by
  obtain ⟨X, hX⟩ := exists_urep_separates h
  refine ⟨X.lieQuotient, fun e => hX ?_⟩
  rw [← X.onQuotient_proj le_rfl x, ← X.onQuotient_proj le_rfl y, e]

/-- Cylindrical neighborhoods form a basis. -/
lemma basis {x : K} {U : Set K} (hU : U ∈ 𝓝 x) :
    ∃ (q : LieQuotient K) (V : Set q.G),
      IsOpen V ∧ q.proj x ∈ V ∧ q.proj ⁻¹' V ⊆ U := by
  let S := (interior U)ᶜ
  have hS : IsCompact S := isOpen_interior.isClosed_compl.isCompact
  let B (q : LieQuotient K) := {y | q.proj y ≠ q.proj x}
  have hm : Monotone B := by
    intro q r h y hy e
    apply hy
    simpa only [projOfLE_proj] using congrArg (projOfLE h) e
  have hc : S ⊆ ⋃ q, B q := by
    intro y hy
    exact mem_iUnion.mpr (separates fun e => hy (e ▸ mem_interior_iff_mem_nhds.mpr hU))
  obtain ⟨q, hq⟩ := hS.elim_directed_cover B
    (fun q => isOpen_ne_fun (map_continuous q.proj) continuous_const)
    hc hm.directed_le
  exact ⟨q, (q.proj '' S)ᶜ, (hS.image (map_continuous _)).isClosed.isOpen_compl,
    fun ⟨_, hy, e⟩ => hq hy e,
    fun y hy => interior_subset (by_contra fun h => hy ⟨y, h, rfl⟩)⟩

lemma exists_kernel_subset {U : Set K} (h : U ∈ 𝓝 (1 : K)) :
    ∃ q : LieQuotient K, (q.kernel : Set K) ⊆ U := by
  obtain ⟨q, V, -, hx, hs⟩ := basis h
  exact ⟨q, fun y hy => hs (by simpa [(q.proj_eq_one y).mpr hy] using hx)⟩

variable (K) in
lemma exists_cofinal [FirstCountableTopology K] :
    ∃ q : ℕ → LieQuotient K, Monotone q ∧ ∀ r, ∃ n, r ≤ q n := by
  obtain ⟨U, hU⟩ := exists_antitone_basis (𝓝 (1 : K))
  choose Q hQ using fun n => exists_kernel_subset (hU.mem n)
  refine ⟨fun n => (Finset.range (n+1)).sup Q,
    fun _ _ h => Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h)), fun r => ?_⟩
  obtain ⟨V, hV, hd⟩ := r.nhds_detection
  obtain ⟨n, hn⟩ := hU.mem_iff.mp hV
  refine ⟨n, le_trans (b := Q n) ?_ (Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_self _)))⟩
  exact hd _ ((hQ n).trans hn)

end OAI.NumberTheory.Langlands.LieQuotient
