module

public import OAI.NumberTheory.Langlands.AG.BComplex.Resolve
public import OAI.NumberTheory.Langlands.PerfModuleDefs

/-!
# Perfect modules are resolvable
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open AG AG.BComplex

variable {R : Type} [CommRing R]

lemma PerfModule.res {M : ModuleCat.{0} R} (h : PerfModule R M) (i : ℤ) : (single M i).Res := by
  obtain ⟨n,h⟩ := h
  induction n generalizing M with
  | zero =>
    rw [PerfLength] at h
    exact IsPerf.res h
  | succ n ih =>
    rw [PerfLength] at h
    obtain ⟨K,F,_,_,_,_,j,p,hj,s,hp,hf,hk⟩ := h
    have t := ses_single (M := ModuleCat.of R K) (N := ModuleCat.of R F)
      (P := M) (f := j) (g := p) hj s hp i
    exact t.qi.res.mp (res_cone _ (ih hk) (IsPerf.res hf))

end OAI.NumberTheory.Langlands
