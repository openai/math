module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCDefs
public import OAI.NumberTheory.Langlands.LocalChar.LocalCharFinite
public import OAI.NumberTheory.Langlands.ParamInd
public import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.AddCharacter.Scale

/-! Trace characters; lines under induction. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Line

open Langlands

open Langlands.LocalWeil

variable {K L M : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NontriviallyNormedField M]

def Trace (ψ : AddCharacter K) (φ : AddCharacter L) (f : ClosureHom K L) : Prop :=
  ∀ x, φ x = ψ (f.base.algebraTrace x)

variable [LocalFld K] [LocalFld L] [LocalFld M]
  {ψ : AddCharacter K} {φ : AddCharacter L} {f : ClosureHom K L}

lemma trace_scale (hf : Continuous f.base) (a : K) :
    Trace ((stdCharacter K).scale a) ((stdCharacter L).scale (f.base a)) f := by
  intro x
  rw [AddCharacter.scale_apply, AddCharacter.scale_apply, ← stdCharacter_trace hf]
  let := f.base.toAlgebra
  change stdCharacter K (Algebra.trace K L (a • x)) = _
  rw [map_smul]; rfl

lemma trace_std (hf : Continuous f.base) :
    Trace (stdCharacter K) (stdCharacter L) f :=
  fun _ => (stdCharacter_trace hf _).symm

omit [LocalFld K] [LocalFld L] in
lemma Trace.unique (h : Trace ψ φ f) {φ' : AddCharacter L} (h' : Trace ψ φ' f) :
    φ = φ' :=
  AddCharacter.ext (fun x => (h x).trans (h' x).symm)

lemma exists_trace (ψ : AddCharacter K) (f : ClosureHom K L) (hf : Continuous f.base) :
    ∃ φ, Trace ψ φ f := by
  obtain ⟨a,rfl⟩ := AddCharacter.scale_surjective (stdCharacter_ne_one K) ψ
  exact ⟨_,trace_scale hf a⟩

lemma Trace.ne_one (h : Trace ψ φ f) (hf : Continuous f.base) (hψ : ψ ≠ 1) : φ ≠ 1 := by
  obtain ⟨a,rfl⟩ := AddCharacter.scale_surjective (stdCharacter_ne_one K) ψ
  rw [h.unique (trace_scale hf a),Ne, AddCharacter.scale_eq_one_iff (stdCharacter_ne_one L),
    map_eq_zero]
  exact (AddCharacter.scale_eq_one_iff (stdCharacter_ne_one K) a).not.mp hψ

lemma Trace.comp (h : Trace ψ φ f) {g : ClosureHom L M} {χ}
    (h' : Trace φ χ g) (hf : Continuous f.base) (hg : Continuous g.base) :
    Trace ψ χ (g.comp f) := by
  obtain ⟨a,rfl⟩ := AddCharacter.scale_surjective (stdCharacter_ne_one K) ψ
  rw [h.unique (trace_scale hf a)] at h'
  rw [h'.unique (trace_scale hg (f.base a))]
  exact trace_scale (f := g.comp f) (hg.comp hf) a

lemma trace_iso (hf : Continuous f.base) (hs : Function.Surjective f.base) :
    Trace ψ φ f ↔ ∀ x, φ (f.base x) = ψ x := by
  obtain ⟨a,rfl⟩ := AddCharacter.scale_surjective (stdCharacter_ne_one K) ψ
  have g x : (stdCharacter L).scale (f.base a) (f.base x) =
      (stdCharacter K).scale a x := by
    rw [AddCharacter.scale_apply,AddCharacter.scale_apply,← map_mul,stdCharacter_of_surjective hf hs]
  exact ⟨fun h => by rw [h.unique (trace_scale hf a)]; exact g,fun h => by
    intro y
    obtain ⟨x,rfl⟩ := hs y
    rw [h,← g]
    exact trace_scale hf a _⟩

variable (f) (hf : Continuous f.base)

lemma good : Param.GoodInd (LocalWeil.map f hf) :=
  ⟨isOpenEmbedding_map ..,inferInstance⟩

lemma ind_trans (g : ClosureHom L M) (hg : Continuous g.base) (P : Param (LocalWeil M)) :
    (P.ind (LocalWeil.map g hg)).ind (LocalWeil.map f hf) =
      P.ind (LocalWeil.map (g.comp f) (hg.comp hf)) := by
  rw [Param.ind_trans P (good ..) (good ..)]
  congr 1
  ext w : 1
  exact (map_comp_apply ..).symm

variable [IsUltrametricDist K] [IsUltrametricDist L]

lemma time_map (x : LocalWeil L) :
    HasTime.time (LocalWeil.map f hf x) = HasTime.time x := by
  rw [WeilDegree.time_eq,WeilDegree.time_eq]
  exact (ntime_apply_na _).symm.trans ((congrArg Multiplicative.toAdd (ntime_map f hf x)).trans (ntime_apply_na x))

lemma twist_ind_line [LocalReciprocity] (χ : LocalChar L) (z : ℂ) :
    (χ.toParam.ind (LocalWeil.map f hf)).twist z =
      (χ * LocalChar.normPow L z).toParam.ind (LocalWeil.map f hf) := by
  rw [Param.twist_ind _ _ (time_map f hf),LocalChar.twist_toParam]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Line
