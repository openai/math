module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockCollapse
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus

/-! Collapses from diagonal residues in a tower. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
open WireSys

variable [HaveDiagLength]
variable {B : Base} [B.R.NeutralTensor] [B.Valid]
variable {T : Tower B} [T.Valid] [SecondCountableTopology T.K] (L : T.Lock)
variable {I J K : Type} [Finite I] [Finite J] [Finite K] {X : B.R.N} {y i : J}

lemma residue_mem (hi : i ≠ y) (z : T.Z) {x : (T.prod J).pred X} (hx : (L.prodSub J).mem x) :
    (L.prodSub J).mem (T.residue y i z x) := by
  classical
  rw [mem_prodSub] at *
  intro k hk
  let k' := Function.update k y (z.2 * k i * z.2⁻¹)
  have hk' (j) : k' j ∈ L.H := by
    by_cases h : j = y
    · simpa [k', h] using L.normal.conj_mem _ (hk i) z.2
    · simpa [k', h] using hk j
  let v : J → T.Z := fun j => (1, k' j)
  have hz : (v y)⁻¹ * z * v i = z := by ext <;> simp [v, k', hi, mul_assoc]
  have e := (T.diagLaws hi).residue_act v z x
  rw [hz, hx k' hk'] at e

  have hw : (fun j => (1,k j)) = T.here y ((1,k y) / v y) * v := by
    funext j
    by_cases h : j = y
    · simp [h]
    · simp [here_ne _ h, v, k', h]
  rw [hw, T.act_mul, ← T.actAt_eq, T.mem_const.mp (((T.diagLaws hi).tangent z).mem x)]
  exact e.symm

lemma exists_residue (hi : i ≠ y) (z : T.Z) :
    ∃ e : (L.prod J).Spec (L.prod J), ∀ {X} (x : (L.prod J).pred X),
      (L.prodSub J).incl (e.sp x) = T.residue y i z ((L.prodSub J).incl x) := by
  have h := (T.diagLaws hi).tangent z
  let g : (T.prod J).Spec (T.prod J) :=
    { h.obs.toSpMap with rk_sp := h.rank, sp_cyl Y _ x := h.cyl Y x }
  exact (g.comp (L.prodSub J).incl.spec).exists_lift (L.prodSub J).incl
    (fun x => ⟨⟨_, L.residue_mem hi z x.property⟩, rfl⟩)

variable [T.ProductLaws]

lemma exists_tie (hi : i ≠ y) (z : T.Z)
    (e : I ↪ J) (he : ∀ j, j ∈ Set.range e ↔ j ≠ y) :
    ∃ g : (L.prod J).Spec (L.prod I),
      (∀ {X} (x : (L.prod J).pred X),
        (L.prodSub J).incl (L.reindex e (g.sp x)) = T.residue y i z ((L.prodSub J).incl x)) ∧
      (∀ {X} (x : (L.prod I).pred X), g.sp (L.reindex e x) = x) ∧
      (∀ k, e k = i → ∀ {X} (x : L.unary.pred X),
        g.sp (L.axis y x) = L.axis k (L.shift z x)) := by
  have ht := (T.diagLaws hi).tangent z
  obtain ⟨d,hd⟩ := L.exists_residue hi z
  have hr {X} (x : (L.prod J).pred X) : ∃ a, L.reindex e a = d.sp x := by
    rw [L.reindex_iff]
    intro j hj
    have : j = y := by simpa [he] using hj
    change (T.const j).mem ((L.prodSub J).incl (d.sp _))
    rw [this, hd]
    exact ht.mem _
  obtain ⟨g,hg⟩ := d.exists_lift (L.reindex e) hr
  refine ⟨g, ?_, ?_, ?_⟩
  · intro X x
    rw [hg, hd]
  · intro X x
    apply (L.reindex e).injective
    rw [hg]
    apply (L.prodSub J).incl.injective
    rw [hd]
    apply ht.fixed
    exact (L.reindex_iff e _).mp ⟨x,rfl⟩ y (by simp [he])
  · intro k hk X x
    apply (L.reindex e).injective
    rw [hg, L.reindex_axis, hk]
    apply (L.prodSub J).incl.injective
    rw [hd, incl_axis, incl_axis, incl_shift, (T.diagLaws hi).residue_axis]

theorem canFold : L.CanFold := by
  have aux {K : Type} [Finite K] (n : ℕ) {J : Type} [Finite J]
      (f : J → K) (hn : Nat.card J < n) :
      ∃ g : (L.prod J).Spec (L.prod K),
        ∀ j {X} (x : L.unary.pred X), g.sp (L.axis j x) = L.axis (f j) x := by
    induction n generalizing J with
    | zero => omega
    | succ n ih =>
      by_cases h : Function.Injective f
      · exact ⟨(L.reindex ⟨f,h⟩).spec, fun j _ x => L.reindex_axis ..⟩
      obtain ⟨i,y,hf,hi⟩ := Function.not_injective_iff.mp h
      let e := Function.Embedding.subtype (fun j => j ≠ y)
      have he (j) : j ∈ Set.range e ↔ j ≠ y := ⟨by rintro ⟨k,rfl⟩; exact k.property,
        fun hj => ⟨⟨j,hj⟩,rfl⟩⟩
      obtain ⟨d,_,he',hy⟩ := L.exists_tie hi 1 e he
      have hc : Nat.card {j // j ≠ y} < Nat.card J := by
        classical
        let := Fintype.ofFinite J
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt (x := y) (by simp)
      obtain ⟨g,hg⟩ := ih (f ∘ e) (hc.trans_le (by omega))
      refine ⟨g.comp d, ?_⟩
      intro j X x
      rw [Spec.comp_sp]
      by_cases hj : j = y
      · have : L.shift 1 x = x := by simp [shift]
        rw [hj, hy ⟨i,hi⟩ rfl, this, hg, ← hf]
        rfl
      · obtain ⟨k,rfl⟩ := (he j).mpr hj
        rw [← L.reindex_axis, he', hg]
        rfl
  constructor
  intro J K _ _ f z
  obtain ⟨g,hg⟩ := aux _ f (lt_add_one _)
  refine ⟨g.comp (L.act z).spec, fun j _ x => ?_⟩
  rw [Spec.comp_sp, Emb.spec_sp, L.act_axis, hg]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
