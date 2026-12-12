module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffSearch
public import OAI.NumberTheory.Transcendence.MumfordTate.MEff.WeakEnum

/-!
# Searching for certificates of target
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm

open AlgebraicGeometry CategoryTheory Matrix
open Effective Deep Groups Measurement Cell Trellis
local notation "cc" => algebraMap ℚ ℂ

open scoped StageEff GeoSpace KZScope
attribute [local effect] embeds_rat GeneratorInput.rat

variable (pp : PP)

lemma represents_geo {S : Setup} {X : Sys ⊥ S.T} (h : S.Represents pp X) :
    Geometric pp ⊥ X := by
  obtain ⟨r,_,Y,h,g⟩ := h
  have hy := GeoSpace.closed.epi (GeoSpace.cell pp ⊥ r).geo h msurj_matSnd
  exact GeoSpace.closed.dual_iff.mp (GeoSpace.closed.mono hy g minj_matInr)

lemma eff_eq_basis :
    Can (ALL (ι M : Type) [AddCommGroup M] [Module ℚ M] [ERep ι] [ERep M],
      finData ι ⟶ₑ INPUT b c : Module.Basis ι ℚ M, semi (b = c)) := by
  eff_intro' ι M b c
  eff_semi_via ∀ i, b.repr (b i) = b.repr (c i)
  · eff
  · exact ⟨fun h => DFunLike.ext _ _ (fun i => b.repr.injective (h i)), by rintro rfl; simp⟩

attribute [local effect] eff_eq_basis

@[effect] lemma semi_represents [GeoSpaceTools] [SysKit pp] [StageEff] :
    Can (ESETUP S, INPUT x : GeoSpace pp ⊥ S.T, semi (S.Represents pp x.val)) := by
  eff_intro' S x
  eff_semi_via ∃ (r : (S.atPt S.a).Frames cc S.r S.indices),
    r.b = S.b ∧
    ∃ y : GeoSpace pp ⊥ (S.F ⊕ S.T),
      (GeoSpace.cell pp ⊥ r).val.IsHom y.val ((matSnd _ _ _).map cc) ∧
      x.dual.val.IsHom y.val ((matInr _ _ _).map cc)
  · unfold matSnd matInr
    eff
  · simp only [map_matSnd, map_matInr]
    exact ⟨fun ⟨r,b,y,h⟩ => ⟨r,b,y.val,h⟩,
      fun ⟨r,b,Y,h⟩ => ⟨r,b,⟨Y,GeoSpace.closed.epi (GeoSpace.cell pp ⊥ r).geo
        h.1 msurj_matSnd⟩,h⟩⟩

variable [Betti.StiffGeometry] [StageEff] [WeakEnum]

abbrev DStrong := {d : DSetup // d.obj.Strong}

omit [StageEff] in
@[effect] lemma enum_strong : Can (enumerate DStrong) := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  have hp : Eff p := by
    change Eff (2 : ℕ)
    eff
  eff_enum (fun d : {d : DSetup // d.obj.Weak p} =>
    (⟨d.val, inferInstance, d.property⟩ : DStrong))
  · rintro ⟨d,_,h⟩
    exact ⟨⟨d,h⟩,rfl⟩
  · eff_apply WeakEnum.enum
    eff
  · eff

variable [GeoSpaceTools] [SysKit pp]

/-- Candidate witnesses from searchable data. -/
abbrev Witness (n : Type) :=
  Σ (k : ℕ) (S : Fin k → DStrong),
    (∀ i, GeoSpace pp ⊥ (S i).val.obj.T) × Matrix (Σ i, (S i).val.obj.T) n ℚ

section

variable {pp} {n : Type} [DecidableEq n] [Fintype n]

def Witness.Good (w : Witness pp n) (v : GeoSpace pp ⊥ n) : Prop :=
  MeasurementData pp v.val (fun i => (w.2.1 i).val.obj) (fun i => (w.2.2.1 i).val)
    w.2.2.2

omit [Betti.StiffGeometry] [GeoSpaceTools] [SysKit pp] [WeakEnum] in
lemma witness_iff (v : GeoSpace pp ⊥ n) :
    (∃ w : Witness pp n, w.Good v) ↔ MeasurementTarget pp v.val := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨_,_,_,_,h⟩

  · rintro ⟨k,S,X,b,h⟩
    let : ∀ i, StageRep (S i).toStage := fun i => (StageEff.display _).some
    exact ⟨⟨k, fun i => ⟨DSetup.mk (S i), h.1 i⟩,
      fun i => ⟨X i, represents_geo pp (h.2.1 i)⟩, b⟩, h⟩

end

omit [Betti.StiffGeometry] [WeakEnum] in
@[effect] lemma semi_good :
    Can (SINDEX n, INPUT (v : GeoSpace pp ⊥ n) (w : Witness pp n), semi (w.Good v)) := by
  eff_intro' n v w
  unfold Witness.Good MeasurementData
  rw [and_iff_right (fun i => (w.2.1 i).property)]
  eff_change semi ((∀ i, (w.2.1 i).val.obj.Represents pp (w.2.2.1 i).val) ∧
    v.val.IsHom (GeoSpace.sum w.2.2.1).val (w.2.2.2.map cc) ∧ _)
  eff

lemma semi_target :
    Can (SINDEX n, INPUT x : GeoSpace pp ⊥ n, semi (MeasurementTarget pp x.val)) := by
  eff_intro' n x
  rw [← witness_iff]
  eff

lemma find_witness :
    Can (SINDEX n, INPUT x : GeoSpace pp ⊥ n,
      ALL _ : MeasurementTarget pp x.val,
      FIND w : Witness pp n, w.Good x) := by
  eff_intro' n x h
  eff_search
  · exact (witness_iff x).mpr h
  · eff
  · eff

end OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm
