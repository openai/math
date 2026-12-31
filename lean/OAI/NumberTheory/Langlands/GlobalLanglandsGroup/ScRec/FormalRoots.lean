module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec.FormalCore
import OAI.NumberTheory.Langlands.Param.FactorTwist
import OAI.NumberTheory.Langlands.Param.Detector
import OAI.NumberTheory.Langlands.TimeRep
import OAI.NumberTheory.Langlands.Clebsch
import OAI.NumberTheory.Langlands.FRep.FRepHom
import OAI.NumberTheory.Langlands.FiniteRS.Rational

/-! Pair L compatibility from the pole rule on cuspidals. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec

open BZ FiniteRS WeilDegree

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

open Classical in
private lemma count_pair (A B : Param W) (ha : A.Simple) (hb : B.Simple) (s : ℂ) :
    ((A * B).sp 0).eulerRoots.count ((q W : ℂ)^s) =
      if A.twist s = B.dual then 1 else 0 := by
  let C : Param W := (1 : Param W).twist (-s)
  have adj : C.homDim (B * A) = (C * B.dual).homDim A := by
    have i := (C.rep_mul B.dual).trans ((FRep.Iso.refl _).tensor B.rep_dual)
    rw [Param.homDim, Param.homDim, (FRep.Iso.refl _).homDim (B.rep_mul A),
      FRep.homDim_tensor_right, i.homDim (.refl _)]
  rw [Param.count_eulerRoots_sp,Nat.cast_zero,zero_div,sub_zero,
    (show C.Simple by simp [C]).mult_eq_homDim, mul_comm A B, adj,
    Param.twist_mul,one_mul,
    (show (B.dual.twist (-s)).Simple by simp [hb]).homDim ha,
    ← Param.twist_inj (s := s), Param.twist_twist, neg_add_cancel, Param.twist_zero,
    eq_comm (a := B.dual)]

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [LocalReciprocity] [Classification K] (r : ScRec K)

lemma roots_usc (σ τ : UPCusp K) :
    (((r.equiv σ).toParam * (r.equiv τ).toParam).sp 0).eulerRoots = (uscRoots σ τ).val := by
  classical
  let m := (((r.equiv σ).toParam * (r.equiv τ).toParam).sp 0).eulerRoots
  have count (s : ℂ) : m.count ((resCard K : ℂ) ^ s) =
      if σ.toIrr.nu s = τ.toIrr.dual then 1 else 0 := by
    rw [← r.extend_bijective.1.eq_iff,Irr.nu,r.extend_twist,
      LocalChar.toParam_normPow, r.extend_usc,Param.sp_zero_mul_sp,Param.mul_twist,mul_one,
      r.extend_dual,r.extend_usc, Param.dual_sp,Param.sp_inj_left]
    exact count_pair _ _ (by simp) (by simp) _
  have hit {a} (ha : a ∈ m) : ∃ s : ℂ, a = (resCard K : ℂ) ^ s := by
    have h := one_lt_resCard K
    obtain ⟨z,rfl⟩ := Q_surj h a (by rintro rfl; exact Param.zero_notMem_eulerRoots _ ha)
    exact ⟨_,Q_apply h z⟩
  have mem (a) : a ∈ m ↔ IsUSCRoot σ τ a := by
    constructor
    · intro ha
      obtain ⟨s,rfl⟩ := hit ha
      refine ⟨s,rfl,?_⟩
      by_contra h
      rw [← Multiset.count_pos, count, ite_eq_right h] at ha
      omega
    · rintro ⟨s,rfl,h⟩
      rw [← Multiset.count_pos, count, ite_eq_left h]
      decide
  have hn : m.Nodup := by
    refine Multiset.nodup_iff_count_le_one.mpr fun a => ?_
    by_contra! hh
    obtain ⟨z,rfl⟩ := hit (Multiset.count_pos.mp (zero_lt_one.trans hh))
    rw [count] at hh
    split at hh <;> omega
  let t : Finset ℂ := ⟨m,hn⟩
  have hf : Set.Finite {a | IsUSCRoot σ τ a} :=
    t.finite_toSet.subset fun _ h => (mem _).mpr h
  rw [uscRoots,dite_eq_left hf]
  exact congrArg Finset.val (show t = hf.toFinset from Finset.ext fun a => by
    rw [Set.Finite.mem_toFinset]; exact mem a)

omit [LocalReciprocity] in
private lemma roots_sp (A : Param W) (z : ℂ) (h : ℕ) :
    ((A.twist z).sp h).eulerRoots =
      (A.sp 0).eulerRoots.map ((q W : ℂ) ^ (-(z + h/2)) * ·) := by
  rw [← Param.eulerRoots_twist]
  simp [Param.eulerRoots,Param.eulerPart, Param.kerPart_sp]

private lemma roots_block (s t : Seg K) :
    (r.block s * r.block t).eulerRoots = segRoots s t := by
  unfold block Param.block Param.timeBlock
  rw [Param.sp_mul_sp, Param.eulerRoots_sum]
  change (Multiset.range _).bind _ = _
  unfold segRoots
  refine Multiset.bind_congr fun j hj => ?_
  rw [Param.twist_mul_twist,roots_sp,roots_usc]
  have e : (s.exp : ℂ) + t.exp + ((s.ht+t.ht-2*j : ℕ) : ℂ)/2 =
      (s.exp : ℂ) + t.exp + ((s.ht : ℂ) + t.ht)/2 - j := by
    rw [Multiset.mem_range] at hj
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [e]; rfl

lemma extend_roots (π τ : Irr K) :
    (r.extend π * r.extend τ).eulerRoots = pairRoots π τ := by
  rw [extend, ← Multiset.sum_map_mul_right,
    Param.eulerRoots_multiset_sum, Multiset.map_map]
  unfold pairRoots
  change π.blocks.bind _ = _
  refine Multiset.bind_congr fun s _ => ?_
  rw [Function.comp_apply, extend, ← Multiset.sum_map_mul_left,
    Param.eulerRoots_multiset_sum, Multiset.map_map]
  change τ.blocks.bind _ = _
  exact Multiset.bind_congr fun t _ => roots_block r s t

public theorem proveFormal [Satake.Classify] : Formal K where
  isRec r := ⟨r.extend_bijective,r.dim_extend,r.extend_dual,r.det_extend,
    r.extend_bind,r.extend_twist,r.extend_ofChar,r.extend_roots,
    r.unitary_extend,r.unramified_extend,r.satake⟩
  usc r := r.extend_usc
  seg r := r.extend_st
  weilPart r := r.weilPart_extend

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec
