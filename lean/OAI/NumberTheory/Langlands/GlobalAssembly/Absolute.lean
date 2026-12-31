module

public import OAI.NumberTheory.Langlands.GlobalAssembly.WeilBase
public import OAI.NumberTheory.Langlands.GlobalAssembly.Split

/-!
# Recovery of the relative fundamental classes
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open Langlands

open Langlands.CFT Langlands.WeilAtlas

variable {F E : GObj} {K L : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [Group L] [TopologicalSpace L] [GalCompact L] {X : ClassFamily K} {Y : ClassFamily L}

variable [GlobalFormation] {T : Root} (S : Split T K)

theorem Split.absolute (f : High F) :
    ((target S.base).rel f).cls = globalFund f.base := by
  obtain ⟨R,c,e,-⟩ := (S.root_strict f.toClosureHom).relative (g := f)
  have h := ((target S.base).rel f).cls_map R (.id _) S.incl.toMonoidHom (.id _)
    (by intro _ _; rfl) (fun x => congrArg f.q (S.gamma x)) (by
      intro x hx
      obtain ⟨y,rfl⟩ := (over_iff ..).mp (((ledger S.family).one_iff ..).mp hx)
      exact (mark S.family _ y).trans (e y).symm)
  rw [H2.map_id] at h
  exact h.trans c

/-- Each relative extension has class the arithmetic fundamental class.
Here as usual we describe the extension by relative data:
the extension of the finite Galois group by the idèle class group
given by pushing out the kernel along the indicated map. -/
@[expose] def RelativeLaws (X : ClassFamily K) : Prop :=
  ∀ {M N : Type} [Field M] [NumberField M] [Field N] [NumberField N]
    {i : ClosureHom ℚ M} {j : ClosureHom ℚ N}
    (a : MotionArc K i j) (g : a.f.base.IsGalois),
  ∃ R : Relative ((a.f.res a.f.finite g).comp (ZF.gal K i).toMonoidHom)
    (classAct a.f.base),
    R.cls = globalFund a.f.base ∧
    (∀ x, R.ψ (a.map x) = X.cl j x) ∧
    (∀ x, R.trace x = IdeleClass.map a.f.base (X.cl i x))

theorem Split.relative : RelativeLaws S.family := by
  intro M N _ _ _ _ i j a g
  let f : GArrow (pack M) (pack N) := ⟨arrow a.f,g⟩
  let w := S.incl (1,a.k)
  have sq : (f.comp (arrow i)).toClosureHom.comp (.auto (T.gal w)) = j := by
    rw [S.gamma]
    exact a.eq
  obtain ⟨q,hq⟩ := (S.pin j).exists_turn _ _ sq
  have st : (S.pin i).Strict q f.toArrow a.map.toMonoidHom := ⟨rfl,fun x => by
    rw [hq]
    change S.incl (ZF.subtype K i (a.map x)) = _
    rw [a.subtype_map,map_mul,map_mul,map_inv,div_eq_mul_inv]
    rfl⟩
  obtain ⟨R,c,e,h⟩ := st.relative
  rw [(S.pin j).turn_cl _ _ sq q hq] at e
  exact ⟨R,c,e,h⟩

end OAI.NumberTheory.Langlands.GlobalAssembly
