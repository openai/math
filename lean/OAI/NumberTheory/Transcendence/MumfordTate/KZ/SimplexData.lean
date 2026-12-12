module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.SimplexQEPI
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.CellData
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.NFormsEff
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.API

/-!
# Effective Betti and de Rham inputs for the simplex reduction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Rect

open Set Filter Topology


open AlgebraicGeometry CategoryTheory Betti Geo Effective

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

set_option synthInstance.maxSize 1000

/-! ## Betti section -/

section

variable [ESATheory]

attribute [local effect] Eqns.finSumEff

lemma Leaf.Good.esa_named :
    Can (INPUT n, INPUT l : Leaf n, ALL h : l.Good, esa (h.named ratPlace)) := by
  eff_intro n l h
  eff_change esa (fun b => (((h.named ratPlace b).base : ℚ → ℂ), (h.named ratPlace b).name))
  simp only [named_code, named_name, Eqns.digits, Eqns.pack, Function.comp_def]
  unfold times
  esa_eff

lemma Leaf.Good.esa_sing :
    Can (INPUT n, INPUT l : Leaf n, ALL h : l.Good, esa (h.sing ratPlace)) := by
  eff_intro n l h
  eff_apply esa.of_eval
  eff_intro (q, hq)
  eff_change esa (fun u : AGFrame.CName l.p.space => q.f u.pt) at hq
  eff_change esa (fun b => q.f (h.named ratPlace b).pt)
  eff_apply esa.comp _ _ _ (fun u : AGFrame.CName l.p.space => q.f u.pt) (h.named ratPlace)
  · eff_apply hq
  · eff_apply esa_named <;> eff

attribute [local instance] ratRepHB

lemma Leaf.Good.eff_eval :
    Can (INPUT n, INPUT l : Leaf n, ALL h : l.Good,
      INPUT x : l.p.diagram.cell.HB ratPlace ℚ 0,
        getE ((h.sect ratPlace).evalH x : ℚ)) := by
  eff_intro n l h
  eff_apply FaceData.Section.eff_evalH
  · eff_change finData (Σ k, FaceIdx n k)
    eff
  · eff_change getE (fun i : Σ k, FaceIdx n k => i.1)
    eff
  · eff_change INPUT i : Σ k, FaceIdx n k, esa ((h.onFace i.2).sing ratPlace)
    eff [esa_sing]
  · eff

lemma Leaf.Good.eff_functional :
    Can (INPUT n, INPUT l : Leaf n, ALL h : l.Good, getE (h.periodFunctional ratPlace ℚ)) := by
  eff_intro n l h
  eff_rep
  eff_intro x
  rw [periodFunctional_apply]
  eff [eff_eval]

end

/-! ## Differential form -/

namespace Eqns

variable [ViewAPI]

@[local effect] lemma eff_dxWord :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m) (r : Fin m), getE (p.dxWord r)) := by
  eff_intro n m p r
  eff_change getE [(p.global (p.y r), List.ofFn fun i => p.global (p.x i))]
  eff

@[local effect] lemma eff_dx :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m) (r : Fin m), ALL (q : ℤ) (h : q=n),
      getE (p.dx r h)) := by
  unfold dx
  eff

variable [EDRSemi]

@[local effect] lemma eff_form :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m) (r : Fin m), getE (p.form r)) := by
  eff_intro n m p r
  eff_change INPUT (i : Σ k, FaceIdx n k) (q : ℤ), getE (show
    (NForms.cx (p.onFace i.2).space).E q from (p.form r).val i q)
  unfold form top
  dsimp only
  eff_intro i q
  eff_cases h : i = ⟨n, FaceIdx.top n⟩ ∧ q=i.1
  · eff
  · erw [dite_eq_left h]
    eff_change getE ((p.onFace i.2).dx r h.2)
    eff
  · erw [dite_eq_right h]
    eff_change getE (0 : (NForms.cx (p.onFace i.2).space).E q)
    eff

lemma eff_class [ESATheory] [FreeAbAPI] :
    Can (INPUT (n m : ℕ) (p : Rect.Eqns n m) (r : Fin m), getE (p.fClass r)) := by
  eff_intro n m p r
  eff_have : getE ((p.diagram.cell.coh (NΓ ℚ)).cl (p.form r))
  · eff_use p.form r
    · eff
    · exact ⟨p.form_cycle r, rfl⟩
  unfold fClass
  esa_eff

end Eqns

attribute [local instance] ratRepHB

theorem assemblyStepSimplexData [ESATheory] [ViewAPI] [EDRSemi] [FreeAbAPI] : SimplexData where
  data := by
    eff [Leaf.Good.eff_functional, Eqns.eff_class]

end OAI.NumberTheory.Transcendence.Rect
