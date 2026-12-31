module

public import OAI.NumberTheory.Langlands.Harmonic.Sectors

/-!
# Support on the unitarizable part
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Harmonic

open Arena HeckeLFunctions RAct

variable {K : Type} [Group K] [TopologicalSpace K] (H : Harmonic K)
  {Γ : Type} [Group Γ] {n : ℕ} (s : Routine K Γ n)

section helper


open PTensor

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {r : RAct Γ E} {b : RAct Γ F}

private lemma gets_zone {Q : Type} [Group Q] {q : Q →* Γ}
    (hq : Cover q) {x} (hx : x ∈ (r.res q).zone) : x ∈ r.zone := by
  obtain ⟨c,hc⟩ := hx
  obtain ⟨s,hs,h⟩ := hq
  obtain ⟨d,hd⟩ := (hs.image (fun g => ‖r g‖ * c)).bddAbove
  refine ⟨d,fun g => ?_⟩
  obtain ⟨p,hp,k,rfl⟩ := h g
  dsimp only
  rw [r.step]
  exact ((r p).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_left (hc k) (norm_nonneg _)).trans (hd ⟨p,hp,rfl⟩))

private lemma at_block [CompleteSpace E] [CompleteSpace F]
    {T : F →L[ℂ] F}
    (comm : ∀ g y, b g (T y) = T (b g y))
    (tight : ∀ y, Tight (fun g => b g (T y)))
    {x} (hx : ∀ g, r.tensor b g x = x)
    (l : F →L[ℂ] ℂ) :
    rightSlice (l.comp T) x ∈ r.zone := by
  let L := (rightSlice (𝕜 := ℂ) (E := E) (F := F)).flip x
  let w (g : Γ) := l.comp ((b g⁻¹).comp T)
  have hw : Bound w := uniform fun y => (((tight y).comp (·⁻¹)).bound.map l)
  have he g : L (w g) = r g (rightSlice (l.comp T) x) := by
    change rightSlice _ x = _
    conv_lhs => rw [← hx g]
    rw [tensor_run,rightSlice_map]
    congr 3
    ext
    simp [w,← comm,← b.step,b.start]
  rw [mem_zone]
  simp only [← he]
  exact hw.map L

end helper


open PTensor

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {r : RAct Γ E} {b : RAct Γ F}

namespace Routine
omit [TopologicalSpace K]

/-- Coefficient action with multidegree scale. -/
def gauged (a : Row n) (r : RAct Γ E) : RAct s.permutation.ker E :=
  (r.res s.permutation.ker.subtype).twist (s.gain a)

/-- Bounded (unitarizable) part of the multidegree-twisted coefficient action. -/
def hearth (a : Row n) (r : RAct Γ E) : Submodule ℂ E := (s.gauged a r).zone

lemma gauged_complementary (a : Row n) :
    s.gauged (flip a) (s.complementary r) = (s.gauged a r).dual := by
  refine RAct.ext fun g l => ContinuousLinearMap.ext fun x => ?_
  change (s.gain (flip a) g : ℂ) * s.complementary r g l x =
    l ((s.gain a g⁻¹ : ℂ) • r (g:Γ)⁻¹ x)
  rw [complementary_apply,map_inv,map_smul,smul_eq_mul,← s.gain_pair a,
    Units.val_inv_eq_inv_val]
  field_simp

end Routine

/-- Normalized action on a sector. -/
def sectorAct (a : Row n) : RAct s.permutation.ker (H.R n) :=
  ((H.action s).res s.permutation.ker.subtype).twist (s.gain a)⁻¹

lemma sector_tensor (a : Row n) (r : RAct Γ E) (g : s.permutation.ker) :
    H.pullRE (s.sub g) (r g) = (s.gauged a r).tensor (H.sectorAct s a) g := by
  have h := untwist (r.res s.permutation.ker.subtype)
    ((H.action s).res s.permutation.ker.subtype) (s.gain a)⁻¹ g
  rw [show (s.gain a)⁻¹⁻¹ = s.gain a by ext; simp] at h
  exact h

lemma sector_tmul_zone (h : H.TightForms) {a : Row n}
    {u} (hu : u ∈ s.hearth a r) (v) :
    u ⊗πₜ[ℂ] H.sector a v ∈ (r.tensor (H.action s)).zone := by
  apply gets_zone (cover_ker s.permutation)
  change Bound (fun g : s.permutation.ker => H.pullRE (s.sub g) (r g) _)
  simp only [H.sector_tensor s a,tensor_run,map_tmul]
  change Bound (fun g => s.gauged a r g u) at hu
  exact (hu.map (tmul ℂ)).apply ((H.sector_panel s h a).tight v).bound

/-- Sector projection with coefficients. -/
def sectorE (a : Row n) : H.RE E n →L[ℂ] H.RE E n :=
  map (.id _ _) (H.sector a)

lemma leftSlice_sectorE (a : Row n) (l) (x : H.RE E n) :
    leftSlice l (H.sectorE a x) = H.sector a (leftSlice l x) := leftSlice_map ..

/-- Algebraic tensor product of `U` with the given multidegree, as subspace. -/
def woven (a : Row n) (U : Submodule ℂ E) : Submodule ℂ (H.RE E n) :=
  Submodule.span ℂ {x | ∃ u ∈ U, ∃ v, x = u ⊗πₜ[ℂ] H.sector a v}

lemma woven_le (a : Row n) (U : Submodule ℂ E) (B : Submodule ℂ (H.RE E n))
    (h : ∀ u ∈ U, ∀ v, u ⊗πₜ[ℂ] H.sector a v ∈ B) :
    H.woven a U ≤ B :=
  Submodule.span_le.mpr <| by rintro _ ⟨u,hu,v,rfl⟩; exact h u hu v

lemma woven_leftSlice_zero {a : Row n} {U : Submodule ℂ E}
    (l : E →L[ℂ] ℂ) (hl : ∀ u ∈ U, l u = 0)
    {x} (hx : x ∈ H.woven a U) :
    leftSlice l x = 0 :=
  H.woven_le a U (leftSlice l).ker (by
    intro u hu v
    change leftSlice l _ = 0
    rw [leftSlice_tmul,hl u hu,zero_smul]) hx

lemma rightSlice_sectorE [CompleteSpace E] (h : H.TightForms)
    {x} (hx : x ∈ H.invar s.sub r) (a : Row n) (l) :
    rightSlice l (H.sectorE a x) ∈ s.hearth a r := by
  rw [sectorE,rightSlice_map]
  have p := H.sector_panel s h a
  refine at_block (b := H.sectorAct s a) ?_ p.tight (fun g => ?_) l
  · intro g y
    rw [sectorAct,twist_run,twist_run,p.comm,map_smul]
  · rw [← sector_tensor]
    exact hx _

variable [FiniteDimensional ℂ E]

lemma sectorE_sum (x : H.RE E n) : ∑ a, H.sectorE a x = x := by
  refine leftSlice_ext fun l => ?_
  simp only [map_sum,leftSlice_sectorE,sector_sum]

lemma sectorE_fixed (h : H.TightForms) {x} (hx : x ∈ H.invar s.sub r)
    (a : Row n) (g) :
    (s.gauged a r).tensor (H.sectorAct s a) g (H.sectorE a x) = H.sectorE a x := by
  rw [← sector_tensor]
  conv_rhs => rw [← hx g]
  refine leftSlice_ext fun l => ?_
  rw [leftSlice_sectorE,pullRE,leftSlice_map,leftSlice_sectorE,leftSlice_map]
  exact (H.sector_panel s h a).comm g _

lemma woven_sectorE [CompleteSpace E] (x : H.RE E n) (a : Row n) (U : Submodule ℂ E)
    (h : ∀ l, rightSlice l (H.sectorE a x) ∈ U) :
    H.sectorE a x ∈ H.woven a U := by
  obtain ⟨V,hv⟩ := U.exists_isCompl
  let p := (U.projectionOnto V hv).toContinuousLinearMap
  let q := U.subtypeL.comp p
  have e : map q (H.sector a) x = H.sectorE a x := by
    refine separates_finite.right fun l => ?_
    specialize h l
    rw [sectorE,rightSlice_map,ContinuousLinearMap.id_apply] at h
    rw [sectorE,rightSlice_map,rightSlice_map]
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hv ⟨_,h⟩)
  rw [← e]
  clear h e
  induction x using leftInduction with
  | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | tmul u v =>
    rw [map_tmul]
    exact Submodule.subset_span ⟨_,(p u).prop,v,rfl⟩

lemma sectorE_woven (h : H.TightForms) {x} (hx : x ∈ H.invar s.sub r) (a : Row n) :
    H.sectorE a x ∈ H.woven a (s.hearth a r) := by
  let := FiniteDimensional.complete ℂ E
  exact H.woven_sectorE x a _ (H.rightSlice_sectorE s h hx a)

end OAI.NumberTheory.Langlands.Harmonic
