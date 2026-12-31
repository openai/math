module

public import OAI.NumberTheory.Langlands.WD.Class.WDClassIndDefs
public import OAI.NumberTheory.Langlands.WD.Fss
import OAI.NumberTheory.Langlands.WD.WDIndBasic
import OAI.NumberTheory.Langlands.WD.FssBasic
import OAI.NumberTheory.Langlands.FRep.Semisimple

/-!
# Frobenius semisimplification and induction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open Function WeilDegree Module

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W]
  {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (D D' : WD k W) (E : WD k W')
  (f : W →* W') [f.range.FiniteIndex] (hf : Compatible f) (ho : IsOpenMap f)

theorem fss_ind_iff (hi : Injective f) : (D.ind f hf ho).Fss ↔ D.Fss := by
  rw [fss_iff_semisimple, fss_iff_semisimple, r_ind, D.r.semisimple_ind_iff hi]

theorem Fss.ind {D : WD k W} (hd : D.Fss) : (D.ind f hf ho).Fss :=
  (fss_iff_semisimple _).mpr (hd.semisimple.ind f)

private theorem eval_fss (m : E →ₗ[k] D)
    (hm : ∀ w, Semiconj m (E.r.ρ (f w)) (D.r.ρ w)) (g : W') (x : E)
    (h : m (E.fss.r.ρ g x) = 0) : m (E.r.ρ g x) = 0 := by
  obtain ⟨n, hn, _, w, hw⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (H := f.range) Subgroup.FiniteIndex.index_ne_zero g
  -- Unipotent part for g preserves the kernel since its nth power does,
  -- being recoverable from the action at f(w).
  have stable : ∀ y : E, m y = 0 → m ((Jordan.U (E.r.ρu g)).val y) = 0 := by
    refine Algebra.adjoin_induction
      (p := fun A _ => ∀ y, m y = 0 → m (A y) = 0)
      ?_ ?_ ?_ ?_ (Jordan.mem_adjoin_pow k (Jordan.unipotent_U (E.r.ρu g)) hn)
    · rintro _ rfl y hy
      rw [← Units.val_pow_eq_pow_val, ← Jordan.U_pow, ← map_pow, ← hw,
        Jordan.semiconj_U (B := D.r.ρu w) m (hm w), hy, map_zero]
    · intro c y hy
      change m (c • y) = 0
      rw [map_smul, hy, smul_zero]
    · intro A B _ _ ha hb y hy
      rw [LinearMap.add_apply, map_add, ha y hy, hb y hy, add_zero]
    · intro A B _ _ ha hb y hy
      exact ha _ (hb y hy)
  change m ((E.fss.r.ρu g).val x) = 0 at h
  rw [ρu_fss] at h
  change m ((E.r.ρu g).val x) = 0
  rw [← Jordan.U_mul_S (E.r.ρu g), Units.val_mul, End.mul_apply]
  exact stable _ h

/-- Induction along an open finite-index embedding commutes with
Frobenius semisimplification. -/
theorem fss_ind (hi : Injective f) :
    (D.ind f hf ho).fss.Iso (D.fss.ind f hf ho) := by
  let B := D.ind f hf ho
  let m : B →ₗ[k] D := D.r.indEval f 1
  have hm (w) : Semiconj m (B.r.ρ (f w)) (D.r.ρ w) :=
    (D.indCounit f hf ho).r.isIntertwining _ _ w
  let v : (B.fss.comp f hf).Hom D.fss :=
    .ofLinear m (fun w x => by
      change m (B.fss.r.ρ (f w) x) = D.fss.r.ρ w (m x)
      rw [ρ_fss, ρ_fss]
      exact Jordan.semiconj_ss m (hm w) x)
      (D.indCounit f hf ho).map_N
  let u := D.fss.indAdj B.fss f hf ho v
  refine u.iso (u.bijective_of_injective ((injective_iff_map_eq_zero u).mpr ?_) ?_)
  · intro x hx
    refine FRep.ind_ext (X := D.r) fun g => ?_
    have h : m (B.fss.r.ρ g x) = 0 := by
      have h : D.fss.r.indEval f g (u x) = 0 := by rw [hx, map_zero]
      rwa [indEval_adj] at h
    have h := eval_fss D B f m hm g x h
    change D.r.indEval f 1 ((D.r.ind f).ρ g x) = 0 at h
    rw [FRep.indEval_ρ, one_mul] at h
    rwa [map_zero]
  · change (D.fss.r.ind f).dim ≤ (D.r.ind f).dim
    rw [FRep.dim_ind _ hi, FRep.dim_ind _ hi]
    exact le_rfl

theorem Class.fss_ind_iff (x : Class k W) (hi : Injective f) :
    (x.ind f hf ho).Fss ↔ x.Fss :=
  (x.out.ind f hf ho).out_cl.fss_iff.trans (x.out.fss_ind_iff f hf ho hi)

theorem Class.fss_ind (x : Class k W) (hi : Injective f) :
    (x.ind f hf ho).fss = x.fss.ind f hf ho :=
  (((x.out.ind f hf ho).out_cl.fss.trans (x.out.fss_ind f hf ho hi)).trans
    (x.out.fss.out_cl.symm.ind f hf ho)).cl

end OAI.NumberTheory.Langlands.WD
