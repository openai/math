module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.FormalAPI
public import OAI.NumberTheory.Langlands.LocalChar.LocalCharFinite
public import OAI.NumberTheory.Langlands.BZ.ClassificationMore
import OAI.NumberTheory.Langlands.ParamBlocks

/-! Formal properties of block extension. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec

open BZ

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  (r : ScRec K)

def mark : Seg K ≃ (UDual (LocalWeil K) × ℝ × ℕ) where
  toFun s := (r.equiv s.base,s.exp,s.ht)
  invFun b := ⟨⟨r.equiv.symm b.1,b.2.1⟩,b.2.2⟩
  left_inv s := by dsimp only; rw [Equiv.symm_apply_apply]; rfl
  right_inv b := by dsimp only [Seg.base,Seg.exp]; rw [Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency.types false in
lemma blocks_extend (π : Irr K) :
    (r.extend π).blocks = π.blocks.map r.mark := by
  simp [extend,block,mark]
  induction π.blocks using Multiset.induction_on <;> simp [*]

set_option backward.isDefEq.respectTransparency.types false in
lemma unitary_extend (π : Irr K) :
    (r.extend π).Unitary ↔ π.Tempered := by
  simp [Param.unitary_iff_blocks,blocks_extend,mark,Irr.Tempered]

set_option backward.isDefEq.respectTransparency.types false in
lemma extend_bind {π : Irr K} {b : Multiset (Irr K)} (h : π.blocks = b.bind Irr.blocks) :
    r.extend π = (b.map r.extend).sum := by
  simp [extend,h,Multiset.map_bind,Multiset.sum_bind]

variable [Classification K]

lemma extend_bijective : Function.Bijective r.extend := by
  refine ⟨fun π τ h => Irr.blocks_injective (Multiset.map_injective r.mark.injective ?_), ?_⟩
  · rw [← blocks_extend,← blocks_extend,h]
  · exact fun P => ⟨.ofBlocks (P.blocks.map r.mark.symm), Param.blocks_injective (by
      simp [blocks_extend,Irr.blocks_ofBlocks])⟩

lemma extend_st (s : Seg K) : r.extend s.st = r.block s := by
  simp [extend,Seg.blocks_st]

set_option backward.isDefEq.respectTransparency.types false in
lemma extend_usc (σ : UPCusp K) :
    r.extend σ.toIrr = (r.equiv σ).toParam.sp 0 := by
  simp [extend,σ.blocks_toIrr,block, Param.block_zero]

set_option backward.isDefEq.respectTransparency.types false in
lemma dim_extend (π : Irr K) : (r.extend π).dim = π.rank := by
  rw [← π.sum_blocks_rank]
  simp [extend,block,r.dim,Seg.rank,mul_comm]

set_option backward.isDefEq.respectTransparency.types false in
lemma extend_dual (π : Irr K) :
    r.extend π.dual = (r.extend π).dual := by
  simp [extend,Irr.blocks_dual,block,Param.block,Param.timeBlock,r.dual]

lemma weilPart_extend (π : Irr K) :
    (r.extend π).weilPart =
      (π.support.map (fun l => (r.equiv l.base).toParam.twist l.exp)).sum := by
  rw [← π.expand_blocks, extend, Param.weilPart_multiset_sum, Multiset.map_map, expand,
    Multiset.map_bind, Multiset.sum_bind]
  congr 2
  funext s
  simp [block,Param.block,Param.timeBlock,Param.weilPart_sp',Seg.letters, Function.comp_def]
  rfl

variable [LocalReciprocity]

lemma extend_twist (π : Irr K) (χ : LocalChar K) :
    r.extend (π.twist χ) = r.extend π * χ.toParam.sp 0 := by
  rw [extend,Irr.blocks_twist,Multiset.map_map, extend, ← Multiset.sum_map_mul_right]
  congr 2
  funext s
  simp only [Function.comp_apply,block,Param.block,Param.timeBlock,Seg.base_twist,Seg.exp_twist,Seg.ht_twist,
    r.twist _ _ χ.unitaryPart_isUnitary,Complex.ofReal_add]
  rw [← Param.twist_mul_twist,LocalChar.twist_toParam]
  have e : χ.unitaryPart * LocalChar.normPow K χ.exponent = χ := by
    simp [LocalChar.unitaryPart]
  rw [e,mul_comm,← Param.sp_zero_mul_sp,mul_comm]

lemma det_extend (π : Irr K) (g : LocalWeil K × SU2) :
    (r.extend π).det g = π.central (LocalWeil.classGeom K g.1) := by
  rw [Param.det_eq_weilPart,weilPart_extend,Irr.central_eq_support]
  induction π.support using Multiset.induction_on with
  | empty => simp
  | @cons l _ ih =>
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.prod_cons, Param.det_add,
      MonoidHom.mul_apply,ih]
    have e := congrArg (fun P => P.char g.1)
      (LocalChar.toParam_normPow (K := K) l.exp)
    simp at e
    simp [Letter.toIrr,Param.det_twist,r.dim,r.det,e,mul_comm]

lemma extend_ofChar (χ : LocalChar K) :
    r.extend (.ofChar χ) = χ.toParam.sp 0 := by
  rw [Param.eq_lineUnit_of_dim_eq_one (P := r.extend _) (by simp [dim_extend])]
  ext g
  change (r.extend (.ofChar χ)).det g = _
  rw [det_extend,Irr.central_ofChar, Param.sp_zero]
  rfl

omit [LocalReciprocity] in
lemma extend_letter (l : Letter K) : r.extend l.toIrr = r.block l.toSeg := by
  simp [extend,l.blocks_toIrr]

private lemma unram_block (s : Seg K) (h : (r.block s).Unramified) :
    s.ht = 0 ∧ s.toLetter.Unramified := by
  have sim : (Param.timeBlock (r.equiv s.base) s.exp).Simple := by simp
  obtain ⟨e,h'⟩ := (Param.unramified_sp _ _ sim.ne_zero).mp h
  obtain ⟨z,hz,w⟩ := sim.exists_unramLine h'
  let u := Units.mk0 z hz
  have eq : s.toLetter.toIrr = .ofChar (LocalChar.unram K u) :=
    r.extend_bijective.1 (by
      rw [extend_letter,extend_ofChar,LocalChar.toParam_unram]
      exact congrArg (fun P => P.sp 0) w)
  exact ⟨e,(congrArg Irr.rank eq).trans (by simp),by rw [eq]; simp⟩

variable [Satake.Classify]

lemma satake {π : Irr K} (h : π.Spherical) :
    (r.extend π).eulerRoots = π.satake := by
  rw [extend,h.data.blocks,Param.eulerRoots_multiset_sum]
  simp only [Multiset.map_map, Function.comp_def]
  have e (l) (hl : l ∈ π.support) : (r.block l.toSeg).eulerRoots = {l.root} := by
    have u := h.data.unramified l hl
    rw [← extend_letter,← Irr.ofChar_central (x := l.toIrr) u.1,
      extend_ofChar,LocalChar.eulerRoots_sp_zero_toParam,u.2.roots_eq]
    rfl
  rw [Multiset.map_congr rfl e]
  exact Multiset.bind_singleton ..

lemma unramified_extend (π : Irr K) :
    (r.extend π).Unramified ↔ π.Spherical := by
  constructor
  · intro h
    have all s (hs : s ∈ π.blocks) := unram_block r s
      ((Param.unramified_multiset_sum _).mp h _ (Multiset.mem_map.mpr ⟨s,hs,rfl⟩))
    refine (Satake.Classify.results K).spherical ?_ (fun s hs => (all s hs).1)
    rw [← π.expand_blocks]
    intro l hl
    obtain ⟨s,hs,hl⟩ := Multiset.mem_bind.mp hl
    obtain ⟨i,hi,rfl⟩ := s.mem_letters.mp (Multiset.mem_coe.mp hl)
    obtain ⟨z,h'⟩ := all s hs
    obtain rfl : i = 0 := by omega
    exact (show s.letter 0 = s.toLetter by ext <;> simp [z]).symm ▸ h'
  · intro h
    rw [← Param.card_eulerRoots_eq, dim_extend, satake r h]
    exact h.data.card

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec
