module

public import OAI.NumberTheory.Langlands.WireSys.Screen.ScreenDetect
import OAI.NumberTheory.Langlands.WireSquare.ModelTI

/-!
# Endomorphisms fixing subsystem extend on interval wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac


universe u

variable {C : Ac.{u}} [Tensor C] {R S : WireSys C} {X : C}

namespace Screen

variable {e : R.Emb S} (N : Screen e) {A : N.base.cat}

private theorem beam_push (x : S.pred X) :
    (N.square.iso.app X).hom.push (N.beam x) = N.ambient.cut x :=
  N.square.iso.relabel_symm_app _

theorem extend [HasWireExtensions.{u}] {f : S.Emb S} (h : f.comp e = e) :
    ∃ g : N.fieldSys.Emb N.fieldSys,
      ∀ {X} (x : S.pred X), N.beam (f x) = g (N.beam x) := by
  obtain ⟨s,hs⟩ := N.ambient.liftModel N.ambient f
  have he : (N.square.seq s).cut = N.square.cut := by
    have hc : (N.square.seq s).cut.comp N.base.cut = N.square.cut.comp N.base.cut := by
      rw [WireSquare.seq_cut, Emb.comp_assoc, N.eqn, ← Emb.comp_assoc, hs, Emb.comp_assoc, h]
    refine Emb.ext fun x => ?_
    obtain ⟨y,rfl⟩ := N.base.surjective x
    exact congrArg (fun j => j y) hc
  obtain ⟨i,hi⟩ := WireSquare.exists_ti N.base.dense he
  let t : WireSquare N.square.emb N.square.emb := ⟨s.emb,i,s.scales⟩
  refine ⟨t.cut, fun {X} x => ?_⟩
  apply N.square.iso.relabel.injective
  change (N.square.iso.app X).hom.push (N.beam (f x)) =
    (N.square.iso.app X).hom.push ((i.app _).hom.push (s.emb.sub (N.beam x)))
  rw [beam_push, ← Mor.seq_push, hi X, WireSquare.seq_iso_app]

  change _ = (s.emb.map (N.square.iso.app X).hom ≫ₐ (s.iso.app X).hom).push _
  rw [Mor.seq_push, ← s.scales.exact.sub_push, beam_push]
  exact congrArg (fun j => j x) hs.symm

end Screen
end OAI.NumberTheory.Langlands.WireSys
