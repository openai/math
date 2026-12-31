module

public import OAI.NumberTheory.Langlands.HilbRep.Mode
public import OAI.NumberTheory.Langlands.HilbRep.TimeDecomp.Decomp
public import OAI.NumberTheory.Langlands.Comp
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.HilbRep.ModeDecomp
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.URep.URepBasic
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.HilbRep.Basic

/-!
# Inflation and fixed vectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Function

variable {K G : Type*} [Group K] [TopologicalSpace K] [Group G] [TopologicalSpace G]
  (π : K →ₜ* G) (hπ : Surjective π)

lemma UDual.exists_comp_of_ker [CompactSpace K] [T2Space G] (r : UDual K)
    (hr : ∀ k, π k = 1 → r.ρ k = 1) :
    ∃ s : UDual G, s.comp π hπ = r := by
  have hh : ∀ x y, π x = π y → r.ρ x = r.ρ y := by
    intro x y h
    rw [show x = x * y⁻¹ * y by group, map_mul, hr, one_mul]
    rw [map_mul, map_inv, h, mul_inv_cancel]
  choose f hf using fun y => hπ y
  let g y := r.ρ (f y)
  have eg (x) : g (π x) = r.ρ x := hh _ _ (hf _)
  let ρ : G →* Matrix (Fin r.dim) (Fin r.dim) ℂ :=
    { toFun := g
      map_one' := by simpa using eg 1
      map_mul' := fun a b => by
        obtain ⟨a, rfl⟩ := hπ a
        obtain ⟨b, rfl⟩ := hπ b
        rw [← map_mul, eg, eg, eg, map_mul] }
  have hq : Topology.IsQuotientMap π :=
    π.continuous.isClosedMap.isQuotientMap π.continuous hπ
  have hc : Continuous ρ := hq.continuous_iff.mpr (r.urep.continuous_ρ.congr (fun x => (eg x).symm))
  let X : URep G := ⟨r.dim, ρ, hc, fun y => r.urep.unitary (f y)⟩
  have e' : X.comp π = r.urep :=
    (URep.mk.injEq ..).mpr ⟨rfl, heq_of_eq (DFunLike.ext _ _ eg)⟩
  have e : X.cl.comp π = r.val := by rw [← URep.cl_comp, e']; exact r.val.urep_cl
  exact ⟨⟨X.cl, (X.cl.simple_comp_of_surjective π hπ).mp (e.symm ▸ r.simple)⟩, UDual.ext e⟩

lemma UDual.ker_of_fixed (r : UDual K) (v : r.Space) (hv : v ≠ 0)
    (h : ∀ k, π k = 1 → r.act k v = v) : ∀ k, π k = 1 → r.ρ k = 1 := by
  let S : Submodule ℂ r.Space :=
    { carrier := { x | ∀ k, π k = 1 → r.act k x = x }
      zero_mem' := fun _ _ => map_zero _
      add_mem' := fun hx hy k hk => by rw [map_add, hx k hk, hy k hk]
      smul_mem' := fun c _ hx k hk => by rw [map_smul, hx k hk] }
  have hs (g) {x} (hx : x ∈ S) : r.act g x ∈ S := by
    intro k hk
    rw [← Module.End.mul_apply, ← map_mul, show k * g = g * (g⁻¹ * k * g) by group,
      map_mul, Module.End.mul_apply, hx]
    simp [hk]
  let V : r.rep.Subrep := ⟨S, hs⟩
  rcases r.simple.eq_bot_or_top V with hb|ht
  · have hm : v ∈ V := h
    rw [hb] at hm
    exact (hv hm).elim
  intro k hk
  apply (Matrix.toLpLinAlgEquiv 2).injective
  rw [map_one]
  refine LinearMap.ext fun x => ?_
  have hm : x ∈ V := by rw [ht]; trivial
  exact hm k hk

namespace TimeMode

variable (p : TimeMode G)

/-- Inflation along a continuous surjection. -/
def inflate : TimeMode K := (p.1.comp π hπ, p.2)

theorem dim_inflate : (p.inflate π hπ).dim = p.dim := p.1.dim_comp π hπ

theorem inflate_injective : Injective (inflate π hπ) := fun _ _ e =>
  TimeMode.ext (UDual.comp_injective π hπ (congrArg Prod.fst e)) (congrArg (fun z : TimeMode K => z.2) e)

theorem inflate_iso : (p.inflate π hπ).rep.Iso (p.urep.comp (TimeGroup.map π)).rep := by
  apply URep.cl_eq_iff.mp
  apply URep.Class.char_injective
  simp only [URep.char_cl]
  funext z
  change (p.inflate π hπ).char z = p.char (TimeGroup.map π z)
  rw [char_apply, char_apply, inflate]
  dsimp only
  rw [UDual.char_comp]
  rfl

variable [CompactSpace K] [T2Space G]

lemma exists_inflate_of_ker (r : TimeMode K)
    (hr : ∀ k, π k = 1 → r.1.ρ k = 1) :
    ∃ s : TimeMode G, s.inflate π hπ = r := by
  obtain ⟨s, hs⟩ := UDual.exists_comp_of_ker π hπ r.1 hr
  exact ⟨(s, r.2), ext hs rfl⟩

lemma exists_inflate_of_fixed (r : TimeMode K) (v : r.Space) (hv : v ≠ 0)
    (h : ∀ k, π k = 1 → r.act (1, k) v = v) :
    ∃ s : TimeMode G, s.inflate π hπ = r := by
  apply r.exists_inflate_of_ker
  exact r.1.ker_of_fixed π v hv (fun k hk => by simpa [r.act_apply] using h k hk)

end TimeMode

namespace HilbRep

variable {H : HilbRep (TimeGroup K)} {V : HilbRep (TimeGroup G)}

lemma TimeDecomp.coord_act (d : H.TimeDecomp) (hu : H.Unitary)
    (i : d.Index) (z) (x : H) :
    d.sum.linearIsometryEquiv (H.ρ z x) i =
      i.1.act z (d.sum.linearIsometryEquiv x i) := by
  apply ext_inner_left ℂ
  intro v
  rw [← d.inner_emb, hu.inner_right, ← d.emb_act, d.inner_emb,
    i.1.urep.inner_act, inv_inv]

/-- Isometric embedding intertwining along a straight transition. -/
def LevelMap (i : V →ₗᵢ[ℂ] H) : Prop :=
  ∀ z v, i (V.ρ (TimeGroup.map π z) v) = H.ρ z (i v)

namespace LevelMap

variable {π} {i : V →ₗᵢ[ℂ] H} (hi : LevelMap π i)

include hi

lemma map_isotypic (X : URep (TimeGroup G)) :
    (V.Isotypic X).map i.toLinearMap ≤ H.Isotypic (X.comp (TimeGroup.map π)) := by
  rw [Submodule.map_le_iff_le_comap, isotypic_le_iff]
  intro u v
  exact H.mem_isotypic (X.comp (TimeGroup.map π))
    (From.mk (i.toLinearMap.comp u.toLinearMap) fun z x =>
      (congrArg i (u.apply_act (TimeGroup.map π z) x)).trans (hi z _)) v

lemma map_mode (p : TimeMode G) :
    (V.mode p).map i.toLinearMap ≤ H.mode (p.inflate π hπ) := by
  unfold mode
  rw [H.isotypic_iso (p.inflate_iso π hπ)]
  exact hi.map_isotypic p.urep

lemma map_mode_eq (d : H.TimeDecomp) (hu : H.Unitary)
    (e : V.TimeDecomp) (vu : V.Unitary) (p : TimeMode G)
    (hm : d.mult (p.inflate π hπ) = e.mult p) :
    (V.mode p).map i.toLinearMap = H.mode (p.inflate π hπ) := by
  have := d.finiteDimensional_mode hu (p.inflate π hπ)
  apply Submodule.eq_of_le_of_finrank_eq (hi.map_mode hπ p)
  rw [← ((V.mode p).equivMapOfInjective i.toLinearMap i.injective).finrank_eq,
    d.finrank_mode hu, e.finrank_mode vu, hm, p.dim_inflate]

theorem fixed [CompactSpace K] [T2Space G] (d : H.TimeDecomp) (hu : H.Unitary)
    (h : ∀ p : TimeMode G, H.mode (p.inflate π hπ) ≤ i.toLinearMap.range) (x : H) :
    x ∈ Set.range i ↔ ∀ k, π k = 1 → H.ρ (1, k) x = x := by
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨x, rfl⟩ k hk
    rw [← hi, show TimeGroup.map π (1, k) = 1 from Prod.ext rfl hk, map_one]
    rfl
  · refine i.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto
      (d.hasSum_emb x) (.of_forall fun _ => i.toLinearMap.range.sum_mem fun j _ => ?_)
    by_cases hz : d.sum.linearIsometryEquiv x j = 0
    · rw [hz, map_zero]; exact zero_mem _
    obtain ⟨p, hp⟩ := j.1.exists_inflate_of_fixed π hπ _ hz fun k hk => by
      rw [← d.coord_act hu, hx k hk]
    exact h p (hp.symm ▸ d.mem_mode j _)

omit hi in
lemma range_le_of_modes (hd : V.DenseModes) (S : Submodule ℂ H)
    (hc : IsClosed (S : Set H)) (h : ∀ q, (V.mode q).map i.toLinearMap ≤ S) :
    i.toLinearMap.range ≤ S := by
  have hu : ⨆ q, V.mode q ≤ S.comap i.toLinearMap :=
    iSup_le fun q => Submodule.map_le_iff_le_comap.mp (h q)
  rintro _ ⟨x, rfl⟩
  exact closure_minimal (t := i ⁻¹' (S : Set H)) hu (hc.preimage i.continuous) (hd x)

include hπ in
lemma range_le (hd : V.DenseModes) :
    i.toLinearMap.range ≤ (⨆ p, H.mode p).topologicalClosure :=
  range_le_of_modes hd _ (Submodule.isClosed_topologicalClosure _) fun q =>
    (hi.map_mode hπ q).trans ((le_iSup H.mode _).trans (Submodule.le_topologicalClosure _))

open scoped InnerProductSpace
open Module

/-- The image on a mode is all of that mode in the range. -/
lemma map_mode_eq_inf (d : V.TimeDecomp) (hu : H.Unitary) (vu : V.Unitary)
    (q : TimeMode G) :
    (V.mode q).map i.toLinearMap = H.mode (q.inflate π hπ) ⊓ i.toLinearMap.range := by
  refine le_antisymm (le_inf (hi.map_mode hπ _) (LinearMap.map_le_range)) ?_
  rintro _ ⟨hm, v, rfl⟩
  refine ⟨v, ?_, rfl⟩
  have := d.finiteDimensional_mode vu q
  refine (V.mode q).closed_of_finiteDimensional.mem_of_tendsto
    (d.hasSum_emb v) (.of_forall fun _ => (V.mode q).sum_mem fun j _ => ?_)
  by_cases e : j.1 = q
  · subst q; exact d.mem_mode _ _
  have hz : d.sum.linearIsometryEquiv v j = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← d.inner_emb, ← i.inner_map_map]
    exact (hu.orthogonal_mode ((TimeMode.inflate_injective π hπ).ne e)).inner_eq
      (hi.map_mode hπ j.1 ⟨_, d.mem_mode _ _, rfl⟩) hm
  rw [hz, map_zero]
  exact zero_mem _

lemma orth_range (d : V.TimeDecomp) (hu : H.Unitary) (vu : V.Unitary)
    (p : TimeMode K) (S : Submodule ℂ H) (hm : S ≤ H.mode p)
    (hr : S ≤ i.toLinearMap.range)
    (hd : ∀ q : TimeMode G, p = q.inflate π hπ → finrank ℂ S = finrank ℂ (V.mode q))
    (x : H) (hx : x ∈ H.mode p) (ho : x ∈ Sᗮ) :
    x ∈ i.toLinearMap.rangeᗮ := by
  suffices ht : i.toLinearMap.range ≤ (innerSL ℂ x).ker from
    fun y hy => inner_eq_zero_symm.mp (ht hy)
  refine range_le_of_modes d.denseModes _ (innerSL ℂ x).isClosed_ker (fun q => ?_)
  by_cases e : p = q.inflate π hπ
  · subst p
    have := d.finiteDimensional_mode vu q
    have eq : S = (V.mode q).map i.toLinearMap := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [hi.map_mode_eq_inf hπ d hu vu]
        exact le_inf hm hr
      · rw [hd q rfl]
        exact ((V.mode q).equivMapOfInjective _ i.injective).finrank_eq
    rw [← eq]
    exact fun y hy => inner_eq_zero_symm.mp (ho y hy)
  exact fun y hy => (hu.orthogonal_mode e).inner_eq hx (hi.map_mode hπ q hy)

end LevelMap
end HilbRep
end OAI.NumberTheory.Langlands
