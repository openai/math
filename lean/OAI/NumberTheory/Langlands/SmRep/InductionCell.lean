module

public import OAI.NumberTheory.Langlands.SmRep.InductionBasic
public import OAI.Topology.Langlands.CompactOpen
import Mathlib.Tactic.Group

/-!
# Decomposition on double cosets

Fixed subspace isomorphism for induction. Finite spanning by single-cell
vectors for compact induction.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

open Topology.Langlands

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

open Set _root_.Topology

section

variable {f : H →ₜ* G} {x y : G} {K : Subgroup G}

def indCell (f : H →ₜ* G) (x : G) (K : Subgroup G) : Set G :=
  {y | ∃ h, ∃ k ∈ K, y = f h * x * k}

lemma mem_indCell : y ∈ indCell f x K ↔ ∃ h, ∃ k ∈ K, y = f h * x * k :=
  Iff.rfl

@[simp] lemma mem_indCell_self (f : H →ₜ* G) (x : G) (K : Subgroup G) :
    x ∈ indCell f x K := ⟨1, 1, K.one_mem, by simp⟩

lemma indCell_eq (h : y ∈ indCell f x K) :
    indCell f y K = indCell f x K := by
  rcases h with ⟨h, k, hk, rfl⟩
  ext g
  constructor <;> rintro ⟨h', k', hk', rfl⟩
  · exact ⟨h' * h, k * k', K.mul_mem hk hk', by simp [mul_assoc]⟩
  · exact ⟨h' * h⁻¹, k⁻¹ * k', K.mul_mem (K.inv_mem hk) hk', by simp [mul_assoc]⟩

def IndCell (f : H →ₜ* G) (K : Subgroup G) :=
  {s : Set G // ∃ x, indCell f x K = s}

namespace IndCell

instance : SetLike (IndCell f K) G where
  coe := Subtype.val
  coe_injective := fun _ _ => Subtype.ext

@[ext]
lemma ext {c d : IndCell f K} (h : ∀ x, x ∈ c ↔ x ∈ d) : c = d := SetLike.ext h

def mk (f : H →ₜ* G) (K : Subgroup G) (x : G) : IndCell f K :=
  ⟨indCell f x K, x, rfl⟩

@[simp] lemma coe_mk : ((mk f K x : IndCell f K) : Set G) = indCell f x K := rfl

def rep (c : IndCell f K) : G := c.property.choose

@[simp] lemma indCell_rep (c : IndCell f K) :
    indCell f c.rep K = (c : Set G) := c.property.choose_spec

@[simp] lemma mk_rep (c : IndCell f K) : mk f K c.rep = c :=
  Subtype.ext c.indCell_rep

lemma mk_eq {c : IndCell f K} : mk f K x = c ↔ x ∈ c := by
  constructor
  · rintro rfl
    exact mem_indCell_self f x K
  · intro h
    refine Subtype.ext ((indCell_eq ?_).trans c.indCell_rep)
    rwa [indCell_rep]

@[simp] lemma rep_mem (c : IndCell f K) : c.rep ∈ c := mk_eq.mp c.mk_rep

lemma mk_eq_mk : mk f K y = mk f K x ↔ y ∈ indCell f x K :=
  mk_eq

lemma mk_mul_mul (f : H →ₜ* G) (h : H) (x : G) {k : G} (hk : k ∈ K) :
    mk f K (f h * x * k) = mk f K x := mk_eq_mk.mpr ⟨h, k, hk, rfl⟩

@[simp] lemma mk_mul_left (f : H →ₜ* G) (K : Subgroup G) (h : H) (x : G) :
    mk f K (f h * x) = mk f K x := by
  simpa using mk_mul_mul f h x K.one_mem

lemma mk_mul_right (f : H →ₜ* G) (x : G) {k : G} (hk : k ∈ K) :
    mk f K (x * k) = mk f K x := by
  simpa using mk_mul_mul f 1 x hk

lemma locallyConstant [IsTopologicalGroup G] (f : H →ₜ* G) (hK : IsOpen (K : Set G)) :
    IsLocallyConstant (mk f K) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
  have lim : Tendsto (fun y => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := x⁻¹)).mul (show Tendsto (fun y => y) (𝓝 x) (𝓝 x) from tendsto_id)
  filter_upwards [lim.eventually (show ∀ᶠ k in 𝓝 1, k ∈ K from hK.mem_nhds K.one_mem)] with y hy
  simpa using mk_mul_right f x hy

end IndCell

lemma indCell_mul_mul (f : H →ₜ* G) (x y : G) (h : H) {k : G} (hk : k ∈ K) :
    f h * y * k ∈ indCell f x K ↔ y ∈ indCell f x K := by
  rw [← IndCell.mk_eq_mk, IndCell.mk_mul_mul _ _ _ hk, IndCell.mk_eq_mk]

lemma boundedMod_indCell [IsTopologicalGroup G] (f : H →ₜ* G) (x : G)
    (hK : IsCompact (K : Set G)) : BoundedMod f (indCell f x K) := by
  refine ⟨_, hK.image (continuous_const (y := x) |>.mul continuous_id), ?_⟩
  rintro y ⟨h, k, hk, rfl⟩
  exact ⟨h, x * k, ⟨k,hk,rfl⟩, mul_assoc ..⟩

lemma BoundedMod.finite [IsTopologicalGroup G] {S : Set G} (h : BoundedMod f S)
    (hK : IsOpen (K : Set G)) : (IndCell.mk f K '' S).Finite := by
  obtain ⟨C,hC,h⟩ := h
  have := isCompact_iff_compactSpace.mp hC
  refine ((IndCell.locallyConstant f hK).comp_continuous
    (continuous_subtype_val (p := (· ∈ C)))).range_finite.subset ?_
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨h, y, hy, rfl⟩ := h x hx
  exact ⟨⟨y,hy⟩, (IndCell.mk_mul_left ..).symm⟩

lemma IsCocompact.finite [IsTopologicalGroup G] (h : IsCocompact f)
    (hK : IsOpen (K : Set G)) : Finite (IndCell f K) :=
  Set.finite_univ_iff.mp (((h.boundedMod univ).finite hK).subset fun c _ =>
    ⟨c.rep, mem_univ _, c.mk_rep⟩)

def indStab (f : H →ₜ* G) (x : G) (K : Subgroup G) : Subgroup H :=
  K.comap ((MulAut.conj x⁻¹).toMonoidHom.comp f.toMonoidHom)

lemma mem_indStab {h : H} : h ∈ indStab f x K ↔ x⁻¹ * f h * x ∈ K := by
  change x⁻¹ * f h * x⁻¹⁻¹ ∈ K ↔ _
  rw [inv_inv]

lemma coe_indStab :
    (indStab f x K : Set H) = (fun h => x⁻¹ * f h * x) ⁻¹' (K : Set G) :=
  Set.ext fun _ => mem_indStab

variable [IsTopologicalGroup G]

lemma indStab_open (f : H →ₜ* G) (x : G) (hK : IsOpen (K : Set G)) :
    IsOpen (indStab f x K : Set H) := by
  rw [coe_indStab]
  exact hK.preimage (by fun_prop)

lemma indStab_co (hf : IsClosedEmbedding f) (x : G) (hK : IsCO K) :
    IsCO (indStab f x K) := by
  refine ⟨?_, indStab_open f x hK.isOpen⟩
  rw [coe_indStab]
  let e := (Homeomorph.mulLeft x⁻¹).trans (Homeomorph.mulRight x)
  exact (e.isClosedEmbedding.comp hf).isCompact_preimage hK.isCompact

lemma exists_indStab_le [T2Space G] [TotallyDisconnectedSpace G] [LocallyCompactSpace G]
    (hf : IsInducing f) (x : G) {S : Set H} (h : S ∈ 𝓝 1) :
    ∃ K : Subgroup G, IsCO K ∧ (indStab f x K : Set H) ⊆ S := by
  let e := (Homeomorph.mulLeft x⁻¹).trans (Homeomorph.mulRight x)
  rw [(e.isInducing.comp hf).nhds_eq_comap, show (e ∘ f) 1 = 1 by simp [e]] at h
  obtain ⟨T, hT, h⟩ := h
  obtain ⟨K, hK, hKT⟩ := exists_isCO_le hT
  exact ⟨K, hK, fun _ hh => h (hKT (mem_indStab.mp hh))⟩

end

section

variable {f : H →ₜ* G} {x : G} {K : Subgroup G} {π : SmRep H}

lemma exists_indSingleValue (g : G) :
    ∃ T : π.fixed (indStab f x K) →ₗ[ℂ] π,
      (g ∉ indCell f x K → ∀ v, T v = 0) ∧
      (∀ h, ∀ k ∈ K, g = f h * x * k → ∀ v, T v = π.ρ h v.val) := by
  by_cases hg : g ∈ indCell f x K
  · obtain ⟨h₀,k₀,hk₀,rfl⟩ := mem_indCell.mp hg
    refine ⟨π.ρ h₀ ∘ₗ (π.fixed _).subtype, fun hn => (hn hg).elim, ?_⟩
    intro h k hk e v
    have : h⁻¹ * h₀ ∈ indStab f x K := by
      rw [mem_indStab, map_mul, map_inv, show x⁻¹ * ((f h)⁻¹ * f h₀) * x =
        (x⁻¹ * (f h)⁻¹) * (f h₀ * x * k₀) * k₀⁻¹ by group, e,
        show x⁻¹ * (f h)⁻¹ * (f h * x * k) = k by group]
      exact K.mul_mem hk (K.inv_mem hk₀)
    change π.ρ h₀ v.val = _
    simpa only [← π.ρ_mul, mul_inv_cancel_left] using congrArg (π.ρ h) (v.property _ this)
  · exact ⟨0, fun _ _ => rfl, fun h k hk e => (hg ⟨h,k,hk,e⟩).elim⟩

def indSingleValue (g : G) : π.fixed (indStab f x K) →ₗ[ℂ] π :=
  (exists_indSingleValue g).choose

lemma indSingleValue_zero {g : G} (hg : g ∉ indCell f x K)
    (v : π.fixed (indStab f x K)) : indSingleValue g v = 0 :=
  (exists_indSingleValue g).choose_spec.1 hg v

lemma indSingleValue_cell (h : H) {k : G} (hk : k ∈ K)
    (v : π.fixed (indStab f x K)) : indSingleValue (f h * x * k) v = π.ρ h v.val :=
  (exists_indSingleValue _).choose_spec.2 _ _ hk rfl v

lemma indSingleValue_mul (h : H) (g : G) {k : G} (hk : k ∈ K)
    (v : π.fixed (indStab f x K)) :
    indSingleValue (f h * g * k) v = π.ρ h (indSingleValue g v) := by
  by_cases hg : g ∈ indCell f x K
  · obtain ⟨h',k',hk',rfl⟩ := hg
    rw [indSingleValue_cell h' hk', show f h * (f h' * x * k') * k =
      f (h * h') * x * (k' * k) by simp [mul_assoc],
      indSingleValue_cell _ (K.mul_mem hk' hk), π.ρ_mul]
  · rw [indSingleValue_zero hg, map_zero, indSingleValue_zero
      (mt (indCell_mul_mul _ _ _ _ hk).mp hg)]

lemma indSingleValue_fixed (g : G) {k : G} (hk : k ∈ K)
    (v : π.fixed (indStab f x K)) :
    indSingleValue (g * k) v = indSingleValue g v := by
  simpa using indSingleValue_mul 1 g hk v

variable [IsTopologicalGroup G]

/-- A vector supported on one cell, with prescribed value at x. -/
def indSingle (π : SmRep H) (f : H →ₜ* G) (x : G) (hK : IsCO K) :
    π.fixed (indStab f x K) →ₗ[ℂ] π.cind f where
  toFun v := π.mkCind f (fun g => indSingleValue g v)
    (fun h g => by simpa using indSingleValue_mul h g K.one_mem v)
    (by
      filter_upwards [hK.mem_nhds] with k hk
      exact fun g => indSingleValue_fixed g hk v)
    ((boundedMod_indCell f x hK.isCompact).mono fun g hg =>
      Classical.byContradiction fun hn => hg (indSingleValue_zero hn v))
  map_add' v w := π.ext_cind f fun g => map_add (indSingleValue g) v w
  map_smul' c v := π.ext_cind f fun g => map_smul (indSingleValue g) c v

lemma indSingle_zero (hK : IsCO K) (v : π.fixed (indStab f x K))
    {g : G} (hg : g ∉ indCell f x K) :
    π.evalCind f g (π.indSingle f x hK v) = 0 :=
  indSingleValue_zero hg v

lemma indSingle_cell (hK : IsCO K) (v : π.fixed (indStab f x K))
    (h : H) {k : G} (hk : k ∈ K) :
    π.evalCind f (f h * x * k) (π.indSingle f x hK v) = π.ρ h v.val :=
  indSingleValue_cell h hk v

@[simp] lemma indSingle_self (hK : IsCO K) (v : π.fixed (indStab f x K)) :
    π.evalCind f x (π.indSingle f x hK v) = v.val := by
  simpa using indSingle_cell hK v 1 K.one_mem

lemma indSingle_fixed (hK : IsCO K) (v : π.fixed (indStab f x K)) :
    π.indSingle f x hK v ∈ (π.cind f).fixed K :=
  (π.fixed_cind ..).mpr fun _ hk g => indSingleValue_fixed g hk v

lemma evalInd_cell {v : π.ind f} (hv : v ∈ (π.ind f).fixed K)
    (x : G) (h : H) {k : G} (hk : k ∈ K) :
    π.evalInd f (f h * x * k) v = π.ρ h (π.evalInd f x v) := by
  rw [(π.fixed_ind ..).mp hv _ hk, evalInd_mul]

lemma evalCind_cell {v : π.cind f} (hv : v ∈ (π.cind f).fixed K)
    (x : G) (h : H) {k : G} (hk : k ∈ K) :
    π.evalCind f (f h * x * k) v = π.ρ h (π.evalCind f x v) :=
  evalInd_cell ((π.cindToInd f).mem_fixed hv) x h hk

lemma evalInd_fixed {v : π.ind f} (hv : v ∈ (π.ind f).fixed K) (x : G) :
    π.evalInd f x v ∈ π.fixed (indStab f x K) := by
  intro h hh
  rw [← evalInd_mul]
  simpa [mul_assoc] using (π.fixed_ind ..).mp hv _ (mem_indStab.mp hh) x

lemma evalCind_fixed {v : π.cind f} (hv : v ∈ (π.cind f).fixed K) (x : G) :
    π.evalCind f x v ∈ π.fixed (indStab f x K) :=
  evalInd_fixed ((π.cindToInd f).mem_fixed hv) x

lemma indSingle_unique (hK : IsCO K) (v : π.fixed (indStab f x K)) {w : π.cind f}
    (hw : w ∈ (π.cind f).fixed K)
    (hs : ∀ g, g ∉ indCell f x K → π.evalCind f g w = 0)
    (hx : π.evalCind f x w = v.val) :
    w = π.indSingle f x hK v := by
  refine π.ext_cind f fun g => ?_
  by_cases hg : g ∈ indCell f x K
  · obtain ⟨h,k,hk,rfl⟩ := hg
    rw [indSingle_cell hK v h hk, evalCind_cell hw _ _ hk, hx]
  · rw [hs _ hg, indSingle_zero hK v hg]

lemma indSingle_natural (hK : IsCO K) (v : π.fixed (indStab f x K))
    {σ : SmRep H} (T : π.Hom σ) :
    T.cind f (π.indSingle f x hK v) =
      σ.indSingle f x hK (T.fixed _ v) := by
  refine indSingle_unique _ _ ((T.cind f).mem_fixed (indSingle_fixed hK v)) ?_ ?_
  · intro g hg
    rw [evalCind_cind, indSingle_zero hK v hg, map_zero]
  · rw [evalCind_cind, indSingle_self, Hom.coe_fixed]

variable [T2Space G] [TotallyDisconnectedSpace G] [LocallyCompactSpace G]

lemma exists_fixed_indStab (hf : IsInducing f) (x : G) (v : π) :
    ∃ K, IsCO K ∧ v ∈ π.fixed (indStab f x K) := by
  obtain ⟨K,hK,h⟩ := exists_indStab_le hf x (S := {h | π.ρ h v = v}) (π.smooth v)
  exact ⟨K,hK,fun _ hh => h hh⟩

lemma evalCind_surjective (π : SmRep H) (hf : IsInducing f) (x : G) :
    Function.Surjective (π.evalCind f x) := by
  intro v
  obtain ⟨K,hK,h⟩ := exists_fixed_indStab hf x v
  exact ⟨_, indSingle_self hK ⟨v,h⟩⟩

lemma evalInd_surjective (π : SmRep H) (hf : IsInducing f) (x : G) :
    Function.Surjective (π.evalInd f x) := by
  intro v
  obtain ⟨w,rfl⟩ := evalCind_surjective π hf x v
  exact ⟨π.cindToInd f w, rfl⟩

end

section

variable [IsTopologicalGroup G]
variable {π : SmRep H} {f : H →ₜ* G} {K : Subgroup G}

lemma fixed_ind_ext {v w : π.ind f} (hv : v ∈ (π.ind f).fixed K)
    (hw : w ∈ (π.ind f).fixed K)
    (h : ∀ c : IndCell f K, π.evalInd f c.rep v = π.evalInd f c.rep w) :
    v = w := by
  refine π.ext_ind f fun g => ?_
  generalize hc : IndCell.mk f K g = c
  have : g ∈ indCell f c.rep K := IndCell.mk_eq_mk.mp (hc.trans c.mk_rep.symm)
  obtain ⟨h', k, hk, rfl⟩ := this
  rw [evalInd_cell hv _ _ hk, evalInd_cell hw _ _ hk, h c]

lemma fixed_cind_ext {v w : π.cind f} (hv : v ∈ (π.cind f).fixed K)
    (hw : w ∈ (π.cind f).fixed K)
    (h : ∀ c : IndCell f K, π.evalCind f c.rep v = π.evalCind f c.rep w) :
    v = w :=
  cindToInd_injective (fixed_ind_ext ((π.cindToInd f).mem_fixed hv)
    ((π.cindToInd f).mem_fixed hw) h)

lemma exists_ind_of_cells (hK : IsOpen (K : Set G))
    (u : (c : IndCell f K) → π.fixed (indStab f c.rep K)) :
    ∃ v ∈ (π.ind f).fixed K, ∀ c : IndCell f K, π.evalInd f c.rep v = (u c).val := by
  let v := fun g => indSingleValue g (u (IndCell.mk f K g))
  have hh : ∀ h g, v (f h * g) = π.ρ h (v g) := by
    intro h g
    dsimp only [v]
    rw [IndCell.mk_mul_left]
    simpa only [mul_one] using indSingleValue_mul h g K.one_mem (u (IndCell.mk f K g))
  have hk : ∀ k ∈ K, ∀ g, v (g * k) = v g := by
    intro k hk g
    dsimp only [v]
    rw [IndCell.mk_mul_right _ _ hk, indSingleValue_fixed _ hk]
  refine ⟨π.mkInd f v hh (by filter_upwards [hK.mem_nhds K.one_mem] using hk),
    (π.fixed_ind ..).mpr hk, ?_⟩
  intro c
  erw [evalInd_mkInd]
  dsimp only [v]
  rw [IndCell.mk_rep]
  simpa using indSingleValue_cell 1 K.one_mem (u c)

/-- Invariants computed on representatives. -/
def indFixedEquiv (π : SmRep H) (f : H →ₜ* G) (hK : IsOpen (K : Set G)) :
    (π.ind f).fixed K ≃ₗ[ℂ] ((c : IndCell f K) → π.fixed (indStab f c.rep K)) :=
  LinearEquiv.ofBijective
    { toFun := fun v c => ⟨π.evalInd f c.rep v.val, evalInd_fixed v.property _⟩
      map_add' := fun _ _ => funext fun c => Subtype.ext (map_add (π.evalInd f c.rep) _ _)
      map_smul' := fun _ _ => funext fun c => Subtype.ext (map_smul (π.evalInd f c.rep) _ _) }
    (by
      constructor
      · intro v w e
        exact Subtype.ext (fixed_ind_ext v.property w.property
          fun c => congrArg Subtype.val (congrFun e c))
      · intro u
        obtain ⟨v,hv,h⟩ := exists_ind_of_cells hK u
        exact ⟨⟨v,hv⟩, funext fun c => Subtype.ext (h c)⟩)

lemma indFixedEquiv_apply (hK : IsOpen (K : Set G))
    (v : (π.ind f).fixed K) (c : IndCell f K) :
    (π.indFixedEquiv f hK v c).val = π.evalInd f c.rep v.val := rfl

lemma evalInd_indFixedEquiv_symm (hK : IsOpen (K : Set G))
    (u : (c : IndCell f K) → π.fixed (indStab f c.rep K)) (c : IndCell f K) :
    π.evalInd f c.rep ((π.indFixedEquiv f hK).symm u).val = (u c).val :=
  congrArg Subtype.val (congrFun ((π.indFixedEquiv f hK).apply_symm_apply u) c)

lemma Admissible.ind (h : π.Admissible) (hf : IsCocompact f) :
    (π.ind f).Admissible := by
  intro K hK
  have := hf.finite hK
  have : ∀ c : IndCell f K, FiniteDimensional ℂ (π.fixed (indStab f c.rep K)) :=
    fun c => h _ (indStab_open f c.rep hK)
  exact (π.indFixedEquiv f hK).symm.finiteDimensional

lemma Admissible.cind (h : π.Admissible) (hf : IsCocompact f) :
    (π.cind f).Admissible :=
  (π.cindIsoInd hf).isIso.admissible_iff.mpr (h.ind hf)

lemma finite_cind_eval (hK : IsOpen (K : Set G)) (v : π.cind f) :
    Set.Finite {c : IndCell f K | π.evalCind f c.rep v ≠ 0} :=
  ((boundedMod_cind v).finite hK).subset fun c h => ⟨c.rep, h, c.mk_rep⟩

lemma sum_indSingle (hK : IsCO K) {v : π.cind f} (hv : v ∈ (π.cind f).fixed K)
    (s : Finset (IndCell f K)) (hs : ∀ c, π.evalCind f c.rep v ≠ 0 → c ∈ s) :
    ∑ c ∈ s, π.indSingle f c.rep hK ⟨_, evalCind_fixed hv c.rep⟩ = v := by
  refine fixed_cind_ext (Submodule.sum_mem _ fun c _ => indSingle_fixed hK _) hv ?_
  intro c
  rw [map_sum, Finset.sum_eq_single c]
  · exact indSingle_self ..
  · intro b _ hb
    apply indSingle_zero
    rw [← IndCell.mk_eq_mk, c.mk_rep, b.mk_rep]
    exact Ne.symm hb
  · intro hc
    rw [indSingle_self]
    exact Classical.byContradiction (mt (hs c) hc)

lemma indSingle_induction (hK : IsCO K) {P : π.cind f → Prop}
    {v : π.cind f} (hv : v ∈ (π.cind f).fixed K)
    (zero : P 0) (add : ∀ v w, P v → P w → P (v + w))
    (cell : ∀ c : IndCell f K, ∀ u, P (π.indSingle f c.rep hK u)) : P v := by
  have h := finite_cind_eval hK.isOpen v
  rw [← sum_indSingle hK hv h.toFinset (fun c => h.mem_toFinset.mpr)]
  exact Finset.sum_induction _ P add zero fun c _ => cell c _

variable [T2Space G] [TotallyDisconnectedSpace G] [LocallyCompactSpace G]

lemma Admissible.of_cind (h : (π.cind f).Admissible) (hf : IsInducing f) : π.Admissible := by
  intro L hL
  obtain ⟨K,hK,hKL⟩ := exists_indStab_le hf 1 (hL.mem_nhds L.one_mem)
  have := h K hK.isOpen
  let T := (π.indSingle f 1 hK).codRestrict _ (indSingle_fixed hK)
  refine Module.Finite.of_injective
    (T.comp (Submodule.inclusion (π.fixed_anti hKL))) ?_
  intro v w e
  have := congrArg (fun x : (π.cind f).fixed K => π.evalCind f 1 x.val) e
  apply Subtype.ext
  simpa [T] using this

lemma Admissible.of_ind (h : (π.ind f).Admissible) (hf : IsInducing f) : π.Admissible :=
  (h.of_injective cindToInd_injective).of_cind hf

end

end OAI.NumberTheory.Langlands.SmRep
