module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Converse
import OAI.RepresentationTheory.Langlands.Mirabolic.Formula.Rich
import OAI.NumberTheory.Langlands.SmRep.Pull
import OAI.NumberTheory.Langlands.SmRep.Dual

/-! Countable dimension of test space, and reciprocity. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Separation

open RepresentationTheory.Langlands

open Set _root_.Topology BZ MGL Mirabolic _root_.MeasureTheory

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : ℕ}

private def piece (ψ : AddCharacter K) (C U : Set (MGL n K)) :
    Submodule ℂ (Test ψ n) where
  carrier := {f | (∀ g, (¬ ∃ u : unip n K, ∃ x ∈ C, g = u.val * x) → eval g f = 0) ∧
    ∀ k ∈ U, ∀ g, eval (g*k) f = eval g f}
  add_mem' := by
    rintro f f' ⟨a,b⟩ ⟨a',b'⟩
    exact ⟨fun g h => by rw [map_add, a _ h, a' _ h, add_zero],
      fun k h g => by rw [map_add, map_add, b k h, b' k h]⟩
  zero_mem' := ⟨fun _ _ => map_zero _, fun _ _ _ => by rw [map_zero, map_zero]⟩
  smul_mem' := by
    rintro r f ⟨a,b⟩
    exact ⟨fun g h => by rw [map_smul, a _ h, smul_zero],
      fun k h g => by rw [map_smul, map_smul, b k h]⟩

private lemma fg (ψ : AddCharacter K) {C U : Set (MGL n K)}
    (hc : IsCompact C) (hu : U ∈ 𝓝 1) : (piece ψ C U).FG := by
  obtain ⟨t, -, ht⟩ := hc.elim_nhds_subcover (fun x => {y | x⁻¹*y ∈ U}) (fun x _ => by
    exact ((continuous_const.mul continuous_id).tendsto x)
      (by simpa using hu : U ∈ 𝓝 (x⁻¹*x)))
  let A := piece ψ C U
  let T : A →ₗ[ℂ] (t → ℂ) := LinearMap.pi fun x => (eval x.val).comp A.subtype
  refine Module.Finite.iff_fg.mp (FiniteDimensional.of_injective T
    ((injective_iff_map_eq_zero T).mpr ?_))
  rintro ⟨f,a,b⟩ hz
  apply Subtype.ext
  apply test_ext
  intro g
  simp only [ZeroMemClass.coe_zero, map_zero]
  by_contra hn
  obtain ⟨u,x,hx,rfl⟩ := not_not.mp (mt (a g) hn)
  obtain ⟨y,hy,hyx⟩ := mem_iUnion₂.mp (ht hx)
  have ey : eval y f = 0 := congrFun hz ⟨y,hy⟩
  exact hn (by rw [eval_mul f u.property, ← mul_inv_cancel_left y x, b _ hyx, ey, mul_zero])

public lemma test_countable (ψ : AddCharacter K) (n : ℕ) :
    ∃ x : ℕ → Test ψ n, Submodule.span ℂ (range x) = ⊤ := by
  let C := CompactExhaustion.choice (MGL n K)
  obtain ⟨U,-,hu⟩ := (nhds_basis_opens (1 : MGL n K)).exists_antitone_subbasis
  choose S hS eS using fun i j =>
    Submodule.fg_def.mp (fg ψ (C.isCompact i) (hu.mem j))
  obtain ⟨x,hx⟩ := ((countable_iUnion fun i => countable_iUnion fun j =>
    (hS i j).countable).insert 0).exists_eq_range (insert_nonempty ..)
  refine ⟨x, top_unique fun f _ => ?_⟩
  obtain ⟨D,hD,hd⟩ := eval_compact f
  obtain ⟨i,hi⟩ := C.exists_superset_of_isCompact hD
  obtain ⟨j,hj⟩ := hu.mem_iff.mp (eval_smooth f)
  have ss : S i j ⊆ range x := by
    rw [← hx]
    exact fun _ hy => .inr (mem_iUnion₂.mpr ⟨i,j,hy⟩)
  apply Submodule.span_mono ss
  rw [eS]
  refine ⟨fun g h => ?_, fun _ hk => hj hk⟩
  by_contra hz
  obtain ⟨u,y,hy,e⟩ := hd _ hz
  exact h ⟨u,y,hi hy,e⟩

variable [MeasurableSpace K] [BorelSpace K]

open Formula

public lemma separates_of_detect [BasicTheory K] [GK.Theory]
    (ψ : AddCharacter K) {μ : Measure (MGL n K)} (hμ : FiniteRS.IsMeasure μ)
    (detect : ∀ f : Test ψ⁻¹ n, f ≠ 0 →
      ∃ (π : SmRep (MGL n K)), π.Irred ∧ ∃ T : (Test ψ⁻¹ n).Hom π, T f ≠ 0) :
    Converse.Separates ψ μ := by
  obtain ⟨dn, dg, ⟨hnHaar, _⟩, ⟨hgHaar, _⟩, hq⟩ := hμ.qhaar
  intro f hf
  by_contra hn
  obtain ⟨π,hπ,T,hT⟩ := detect f hn
  have hd : π.dual.Irred :=
    (GK.Theory.dual_isIso hπ (BasicTheory.admissible hπ)).irred_iff.mpr
      (hπ.pull contragredient.surjective)
  obtain ⟨l,e⟩ := SmRep.exists_dual hT
  have H := (rich hq).density ψ⁻¹ π.dual (π.eval.flip.comp T.toLinearMap)
    (fun g x m => by
      change π.eval (π.dual.ρ g m) (T ((Test ψ⁻¹ n).ρ g x)) = π.eval m (T x)
      rw [T.comm, π.eval_invariant])
  rw [inv_inv] at H
  obtain ⟨L,hL⟩ := H
  have v := e.symm.trans (hL f l).2
  by_cases hz : L = 0
  · subst L
    simp [whFn_apply] at v
  exact one_ne_zero (v.trans (hf _ hd L hz l))

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Separation
