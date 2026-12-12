module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.RSpec
public import OAI.NumberTheory.Transcendence.Groups.RSys.WeightDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import OAI.NumberTheory.Transcendence.Shared.Rank

/-! Client API for `RealizationTheory`. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix Groups AlgebraicGeometry

variable {n n' : Type} [DecidableEq n] [Fintype n] [DecidableEq n'] [Fintype n'] {X : HSys n} {X' : HSys n'}

omit [DecidableEq n'] in
private lemma change_bijective (e : (n → ℚ) ≃ₗ[ℚ] (n' → ℚ)) :
    Function.Bijective ((LinearMap.toMatrix' e.toLinearMap).map (Rat.castHom ℂ)).mulVec := by
  rw [Function.Bijective, injective_mulVec_map_iff, surjective_mulVec_map_iff, ← Function.Bijective]
  convert e.bijective
  ext v i
  rw [LinearMap.toMatrix'_mulVec]
  rfl

namespace OneMotive

variable (M : OneMotive qbar)

variable {M} in
omit [DecidableEq n'] in
lemma Frame.change_bijective (f : M.Frame n) (f' : M.Frame n') :
    Function.Bijective (f.change f').mulVec :=
  OAI.NumberTheory.Transcendence.change_bijective _

variable [RealizationTheory]

lemma realizationGood : M.RealizationGood := RealizationTheory.oneMotive M

omit [DecidableEq n] in
lemma exists_frame (hn : Fintype.card n = Module.finrank ℚ M.Betti) :
    Nonempty (M.Frame n) :=
  M.realizationGood.exists_frame n hn

variable {M}

lemma Frame.exists_model (f : M.Frame n) : ∃! X, f.Model X :=
  M.realizationGood.model f

variable {f : M.Frame n} {f' : M.Frame n'}

lemma Frame.Model.unique (h : f.Model X) {Y : HSys n} (h' : f.Model Y) : X = Y :=
  f.exists_model.unique h h'

lemma Frame.Model.isMHS (h : f.Model X) : X.IsMHS id :=
  (M.realizationGood.mhs h).1

lemma Frame.Model.W (h : f.Model X) : X.W id = f.W :=
  (M.realizationGood.mhs h).2.1

lemma Frame.Model.F (h : f.Model X) : X.F id = f.F :=
  (M.realizationGood.mhs h).2.2

lemma Frame.Model.isHom_change (h : f.Model X) (h' : f'.Model X') : X.IsHom X' (f.change f') :=
  M.realizationGood.iso h h'

lemma Realizes.isMHS (h : M.Realizes X) : X.IsMHS id :=
  h.choose_spec.isMHS

lemma Realizes.isomorphic (h : M.Realizes X) (h' : M.Realizes X') : X.Isomorphic X' :=
  (h.choose_spec.isHom_change h'.choose_spec).isomorphic (Frame.change_bijective ..)

variable (M) in
lemma exists_realizes (hn : Fintype.card n = Module.finrank ℚ M.Betti) :
    ∃ X : HSys n, M.Realizes X := by
  obtain ⟨f⟩ := M.exists_frame hn
  obtain ⟨X,h⟩ := f.exists_model.exists
  exact ⟨X,h.realizes⟩

variable (M) in
omit [DecidableEq n] in
lemma exists_frame_B (B : M.Betti ≃ₗ[ℚ] (n → ℚ)) :
    ∃ f : M.Frame n, f.B = B := by
  have hn := B.finrank_eq
  rw [Module.finrank_pi] at hn
  obtain ⟨f⟩ := M.exists_frame hn.symm
  exact ⟨{f with B}, rfl⟩

end OneMotive

namespace AGp

variable {A : AGp (Sp qbar)}

omit [DecidableEq n'] in
lemma Frame.change_bijective (f : A.Frame n) (f' : A.Frame n') :
    Function.Bijective (f.change f').mulVec :=
  OAI.NumberTheory.Transcendence.change_bijective _

variable [RealizationTheory]

lemma AbVar.realizationGood (h : A.AbVar) : A.RealizationGood := RealizationTheory.abelian h

omit [DecidableEq n] in
lemma AbVar.exists_frame (h : A.AbVar) (hn : Fintype.card n = 2 * A.dim) :
    Nonempty (A.Frame n) :=
  h.realizationGood.exists_frame n hn

lemma Frame.exists_model (f : A.Frame n) : ∃! X, f.Model X :=
  f.av.realizationGood.model f

variable {f : A.Frame n} {f' : A.Frame n'}

lemma Frame.Model.unique (h : f.Model X) {Y : HSys n} (h' : f.Model Y) : X = Y :=
  f.exists_model.unique h h'

lemma Frame.Model.isMHS (h : f.Model X) : X.IsMHS id :=
  (f.av.realizationGood.mhs h).1

lemma Frame.Model.W (h : f.Model X) : X.W id = f.W :=
  (f.av.realizationGood.mhs h).2.1

lemma Frame.Model.F (h : f.Model X) : X.F id = f.F :=
  (f.av.realizationGood.mhs h).2.2

lemma Frame.Model.isHom_change (h : f.Model X) (h' : f'.Model X') : X.IsHom X' (f.change f') :=
  f.av.realizationGood.iso h h'

lemma Realizes.isMHS (h : A.Realizes X) : X.IsMHS id :=
  h.choose_spec.isMHS

lemma Realizes.isomorphic (h : A.Realizes X) (h' : A.Realizes X') : X.Isomorphic X' :=
  (h.choose_spec.isHom_change h'.choose_spec).isomorphic (Frame.change_bijective ..)

lemma AbVar.exists_realizes (h : A.AbVar) (hn : Fintype.card n = 2 * A.dim) :
    ∃ X : HSys n, A.Realizes X := by
  obtain ⟨f⟩ := h.exists_frame hn
  obtain ⟨X,h⟩ := f.exists_model.exists
  exact ⟨X,h.realizes⟩

lemma Frame.Model.rotation (h : f.Model X) (t : HT) :
    (X.T t).val =
      (((t.1 : ℂ)⁻¹ + (t.2 : ℂ)⁻¹) / 2) • 1 +
      (((t.1 : ℂ)⁻¹ - (t.2 : ℂ)⁻¹) / (2 * Complex.I)) • f.mark.J.map Complex.ofReal :=
  f.av.realizationGood.rotation h t

lemma Realizes.isOneMotivic (h : A.Realizes X) : MixedTate.IsOneMotivic X :=
  h.av.realizationGood.one h

lemma Realizes.pureWeight (h : A.Realizes X) : X.PureWeight id (-1) := by
  apply RSys.pureWeight_of_W <;> rw [h.choose_spec.W] <;> norm_num [Frame.W]

omit [DecidableEq n] in
lemma AbVar.exists_frame_mark (h : A.AbVar) (m : A.Mark qbarPt n) :
    ∃ f : A.Frame n, f.mark = m := by
  obtain ⟨f⟩ := h.exists_frame (n := Fin (2 * A.dim)) (Fintype.card_fin _)
  obtain ⟨D⟩ := h.realizationGood.complete m f.univ
  exact ⟨⟨h,_,f.univ,m,D⟩,rfl⟩

end AGp

end OAI.NumberTheory.Transcendence
