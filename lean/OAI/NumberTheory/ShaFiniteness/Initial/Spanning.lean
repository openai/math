module
public import OAI.NumberTheory.ShaFiniteness.Bundle.WC

/-!
# Hot spanning lemma
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle

open Stage Stage.Obj Tower Filter Function
set_option synthInstance.maxSize 4096

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]


theorem Sync.rightInverse {A B : W.Bundle} {v f f' g g'}
    (a : A.Sync B f v f') (b : B.Sync A g v g')
    (k : Function.RightInverse g f) : Function.RightInverse g' f' := by
  have e : f.comp g = B.obj.id := Stage.Obj.Hom.ext k
  have h : f'.comp g' = (B.loc v).id := (a.comp b).unique (e.symm ▸ (B.spec_id v).sync)
  exact fun x => DFunLike.congr_fun h x

theorem spanning {A B C : W.Bundle}
    (ha : A.Semistable) (hb : B.Semistable) (hc : C.Semistable)
    {v f f' g g'}
    (i : A.Integral C f) (j : B.Integral C g)
    (h : A.Sync C f v f') (k : B.Sync C g v g')
    (bij : Bijective (fun a : A.obj ×ₒ B.obj => f a.1 + g a.2)) (c : C.loc v) :
    ∃ a b, f' a + g' b = c := by
  let r : (A.prod B).obj ≅ₒ C.obj :=
    ⟨f.comp (A.obj.fst B.obj) + g.comp (A.obj.snd B.obj), bij⟩
  let s := f'.comp ((A.loc v).fst (B.loc v)) + g'.comp ((A.loc v).snd (B.loc v))
  have rs : (A.prod B).Sync C r.hom v s :=
    (h.comp (A.spec_fst B v).sync).add (k.comp (A.spec_snd B v).sync)
  have m : (A.prod B).Integral C r.hom :=
    (i.comp (A.integral_fst B)).add (j.comp (A.integral_snd B))
  have n : C.Integral (A.prod B) r.symm.hom :=
    m.inverse r.symm_apply_apply r.apply_symm_apply (by rw [hc.mass, (ha.prod hb).mass])
  obtain ⟨x,hx⟩ := (rs.rightInverse (n.specialize v).sync r.apply_symm_apply).surjective c
  exact ⟨_,_,hx⟩

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
