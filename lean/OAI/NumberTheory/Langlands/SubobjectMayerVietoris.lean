module

public import OAI.NumberTheory.Langlands.AbelSb
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Mayer–Vietoris sequences of subobjects
-/

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z : C}

namespace Sb

variable (U V : Sb X)

theorem mayer_obj :
    ∃ (i : Mor (U ⊓ V).obj (bip U.obj V.obj)) (p : Mor _ (U ⊔ V).obj),
      ShortExactA i p := by
  let a := U.lift (U ⊓ V).incl (by rw [range_incl]; exact inf_le_left)
  let b := V.lift (U ⊓ V).incl (by rw [range_incl]; exact inf_le_right)
  let d := bip.desc U.incl (-V.incl)
  have hd : d.range ≤ U ⊔ V := by simp [d,bip.range_desc]
  refine ⟨bip.lift a b, (U ⊔ V).lift d hd, ?_, ?_, ?_⟩
  · intro x y e
    apply incl_monic
    simpa [a] using congrArg (fun p => U.incl (bip.fst.act p)) e
  · intro z
    rw [← (U ⊔ V).incl_monic.eq_iff]
    simp only [lift_incl_apply,Mor.map_zero,d,bip.desc_apply,Mor.neg_apply,
      ← sub_eq_add_neg,sub_eq_zero]
    constructor
    · intro h
      have m : U.incl (bip.fst.act z) ∈ U ⊓ V := mem_inf.mpr ⟨U.incl_mem _, by rw [h]; apply incl_mem⟩
      obtain ⟨x,hx⟩ := mem_iff.mp m
      refine ⟨x,bip.el_ext (U.incl_monic ?_) (V.incl_monic ?_)⟩
      · simpa [a] using hx
      · simpa [b] using hx.trans h
    · rintro ⟨x,rfl⟩
      simp [a,b]
  · intro z
    obtain ⟨x,hx,y,hy,h⟩ := mem_sup.mp ((U ⊔ V).incl_mem z)
    obtain ⟨x,rfl⟩ := mem_iff.mp hx
    obtain ⟨y,rfl⟩ := mem_iff.mp hy
    exact ⟨bip.pair x (-y), incl_monic _ (by simpa [d])⟩

theorem mayer_quot :
    ∃ (i : Mor (U ⊓ V).quot (bip U.quot V.quot)) (p : Mor _ (U ⊔ V).quot),
      ShortExactA i p := by
  let a := (U ⊓ V).desc U.proj (by rw [ker_proj]; exact inf_le_left)
  let b := (U ⊓ V).desc V.proj (by rw [ker_proj]; exact inf_le_right)
  let c := U.desc (U ⊔ V).proj (by rw [ker_proj]; exact le_sup_left)
  let d := V.desc (U ⊔ V).proj (by rw [ker_proj]; exact le_sup_right)
  refine ⟨bip.lift a b, bip.desc c (-d), ?_, ?_, ?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := (U ⊓ V).proj_epic x
    obtain ⟨y,rfl⟩ := (U ⊓ V).proj_epic y
    simp only [a,b,bip.lift_apply,proj_desc_apply,bip.pair_inj]
    rintro ⟨e,f⟩
    rw [← sub_eq_zero,← Mor.map_sub,proj_eq_zero] at e f ⊢
    exact mem_inf.mpr ⟨e,f⟩
  · intro z
    rw [bip.desc_apply,Mor.neg_apply,← sub_eq_add_neg,sub_eq_zero]
    constructor
    · obtain ⟨x,hx⟩ := U.proj_epic (bip.fst.act z)
      obtain ⟨y,hy⟩ := V.proj_epic (bip.snd.act z)
      rw [← hx, ← hy]
      intro h
      simp only [c,d,proj_desc_apply] at h
      rw [← sub_eq_zero,← Mor.map_sub,proj_eq_zero,mem_sup] at h
      obtain ⟨u,hu,v,hv,h⟩ := h
      refine ⟨(U ⊓ V).proj (x - u),bip.el_ext ?_ ?_⟩
      · simp only [a,bip.lift_apply,bip.fst_pair,proj_desc_apply]
        rw [Mor.map_sub,proj_eq_zero.mpr hu,sub_zero,hx]
      · have eq : x - u = y + v := by
          rw [add_comm,sub_eq_iff_eq_add,add_comm _ u,← add_assoc,h,sub_add_cancel]
        rw [eq]
        simp only [b,bip.lift_apply,bip.snd_pair,proj_desc_apply]
        rw [Mor.map_add,proj_eq_zero.mpr hv,add_zero,hy]
    · rintro ⟨w,rfl⟩
      obtain ⟨x,rfl⟩ := (U ⊓ V).proj_epic w
      simp [a,b,c,d]
  · intro z
    obtain ⟨x,rfl⟩ := (U ⊔ V).proj_epic z
    exact ⟨bip.pair (U.proj x) 0, by simp [c]⟩

end Sb

/-- Push along a map out of the first term. -/
theorem ShortExactA.exists_push {i : Mor X Y} {p : Mor Y Z}
    (e : ShortExactA i p) {W : C} (f : Mor X W) :
    ∃ (J : C) (q : Mor (bip Y W) J) (p' : Mor J Z),
      ShortExactA (bip.lift i (-f)) q ∧ q ≫ₐ p' = bip.fst ≫ₐ p ∧
      ShortExactA (bip.inr ≫ₐ q) p' ∧
      (f.Epic → (bip.inl ≫ₐ q).Epic) := by
  let a := bip.lift i (-f)
  let q := a.range.proj
  have u : ShortExactA a q := by
    refine ⟨fun x y h => e.monic ?_, a.exact_range,a.range.proj_epic⟩
    simpa [a] using congrArg (@bip.fst C Y W).act h
  have r : a.range ≤ (bip.fst ≫ₐ p).ker := by
    rintro _ ⟨x,rfl⟩
    simpa [a] using (e.exact _).mpr ⟨x,rfl⟩
  let d := a.range.desc _ r
  have h z : d (q z) = p (bip.fst.act z) := by simp [d,q]
  refine ⟨_,q,d,u,a.range.proj_desc _ r,⟨?_,?_,?_⟩,?_⟩
  · intro x y g
    rw [← sub_eq_zero, ← Mor.map_sub,Mor.seq_apply] at g
    obtain ⟨w,hw⟩ := (u.exact _).mp g
    have : w = 0 := e.monic (by simpa [a] using congrArg (@bip.fst C Y W).act hw)
    subst w
    simpa [sub_eq_zero] using congrArg (@bip.snd C Y W).act hw.symm
  · intro z
    constructor
    · obtain ⟨t,rfl⟩ := u.epic z
      rw [h,e.exact]
      rintro ⟨x,hx⟩
      let v := t - a x
      have hv : bip.inr.act (bip.snd.act v) = v := bip.el_ext (by simp [v,a,hx]) (by simp)
      refine ⟨bip.snd.act v, ?_⟩
      rw [Mor.seq_apply,hv]
      rw [show v = t - a x from rfl,Mor.map_sub,(u.exact _).mpr ⟨x,rfl⟩,sub_zero]
    · rintro ⟨w,rfl⟩
      simp [h]
  · intro z
    obtain ⟨y,rfl⟩ := e.epic z
    exact ⟨q (bip.pair y 0), by simp [h]⟩
  · intro hf z
    obtain ⟨t,rfl⟩ := u.epic z
    obtain ⟨x,hx⟩ := hf (bip.snd.act t)
    let v := t + a x
    have hv : bip.inl.act (bip.fst.act v) = v := bip.el_ext (by simp) (by simp [v,a,hx])
    refine ⟨bip.fst.act v, ?_⟩
    rw [Mor.seq_apply,hv]
    rw [show v = t + a x from rfl,Mor.map_add,(u.exact _).mpr ⟨x,rfl⟩,add_zero]

end OAI.NumberTheory.Langlands
