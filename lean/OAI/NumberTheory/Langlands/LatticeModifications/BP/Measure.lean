module

public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Score

import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Rescaling scores and comparing exact ones
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.BP

open DG Lab

variable {ι κ : Type} {L : Lab ι} {M : Lab κ}
  {m : Seal.Mode} {p : Route ι κ} {r : ℝ}

section

variable {V : Venue M} {q : V.C.Obj → ℂ}

private theorem scale_charge {C : TriCat} {x : C → ℂ}
    (h : IsCharge (C := C) x) (r : ℝ) :
    IsCharge (C := C) (r • x) := by
  intro _ _ _ e
  simp only [Pi.smul_apply, h e, smul_add]

private theorem scale_funds {z k} (h : V.Funds z k q) (hr : 0 ≤ r) :
    V.Funds z (r * k) (r • q) := by
  intro x
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) hr

private theorem scale_late [BookLaw] (v : V.License L p)
    (h : V.Through (p L.base) q) (hr : 0 ≤ r) :
    V.late L p (r • q) = r • V.late L p q := by
  have h' : V.Through (p L.base) (r • q) :=
    ⟨scale_charge h.isCharge _, _, scale_funds h.bound.choose_spec hr⟩
  have pr := v.stock.inPrint
  have c := h.defer
  have c' := h'.defer
  funext x
  obtain ⟨b, ⟨i⟩⟩ := pr.valid.exists_rep x
  exact ((c'.take_isCharge pr).iso i).symm.trans <|
    (tendsto_nhds_unique ((c'.summable pr).tendsto pr.valid b)
      (((c.summable pr).tendsto pr.valid b).const_smul r)).trans <|
    congrArg _ ((c.take_isCharge pr).iso i)

end

abbrev Spec.reweight (s : Spec κ) (r : ℝ) : Spec κ :=
  ⟨s.exact, r • s.writer⟩

variable {A : Scene L} {X : Gadget A M} [BookLaw]
  {s : Spec κ} {k : ℝ} {x : (A.sec m).C.Obj → ℂ}

/-- Compensate for the r⁻¹ in collect. -/
theorem Score.reweight (h : Score m p X s k x) (v : Valid m p X) (hr : 0 ≤ r) :
    Score m p X (s.reweight r) (r * k) (r • x) := by
  obtain ⟨q,hq,f,⟨t,G,ticket,rfl⟩,a⟩ := h
  refine ⟨r • q, scale_charge hq _, scale_funds f hr, ⟨t,G,ticket,?_⟩,
    ⟨fun e y => congrArg _ (a.prescribed e y), ?_⟩⟩
  · rw [scale_late v.license (f.through hq) hr]
    exact funext fun _ => smul_comm t⁻¹ r _
  · intro y z twin
    simp only [LinearMap.smul_apply, Pi.smul_apply, ← smul_sub,
      a.change y z twin]

theorem Score.compare_exact [SealLaw]
    {s' : Spec κ} {k'} {x'}
    (h : Score m p X s k x) (v : Valid m p X) (e : s.exact)
    (h' : Score m p X s' k' x') (e' : s'.exact)
    (cmp : ∀ y, s.writer (X.V.P.χ y) = s'.writer (X.V.P.χ y)) :
    x = x' := by
  obtain ⟨q,c,f,t,a⟩ := h
  obtain ⟨q',_,_,t',a'⟩ := h'
  have : q = q' := funext fun y =>
    (a.prescribed e y).trans ((cmp y).trans (a'.prescribed e' y).symm)
  subst q'
  exact t.unique v.ready v.license (f.through c) t'

end OAI.NumberTheory.Langlands.LatticeModifications.BP
