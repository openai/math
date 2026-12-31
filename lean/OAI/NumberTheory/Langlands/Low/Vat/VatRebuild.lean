module

public import OAI.NumberTheory.Langlands.Low.Vat.VatHub
public import OAI.NumberTheory.Langlands.Wires.RunPort
import OAI.NumberTheory.Langlands.Wires.Lattice
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorPP.PPActive
import OAI.NumberTheory.Langlands.MapWire

/-!
Recover the full amplifier in terms of the port reconstructed by the
through system. Through columns probe every window cut.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Low.Vat

open CategoryTheory.Langlands

open scoped Ac
noncomputable section

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {F : TFun N (FB C)} {S : Store.{0}} {B : ChartBook S}
    {K : PackOn B N} (M : Vat F K) {c d : ℝ} {X Y : N}

variable [DirectedStore S] [Wires.ExtensionKit.{0,0}] (hd : 0 < d)

lemma port_eq : M.run.port hd = M.tap hd := by
  have ext {A A' : Porthole (M.W.eval d)} (e : A.W = A'.W)
      (h : A.ten = A'.ten) : A = A' := by
    cases A; cases A'; cases e; cases h; rfl
  refine ext rfl (TensorPP.ext fun Y X p => ?_)
  change M.run.cyl Y p = (M.tap hd).ten.cylSb Y p
  obtain ⟨f,hp⟩ := M.W.column p
  rw [← hp,M.run.cyl_range]
  let a := M.W.coeff f d
  change ((M.ops d).1.wr a Y).range = (M.tap hd).ten.cylSb Y a.range
  rw [← Mor.push_top, ← Mor.push_top, TensorPP.cyl_push, M.ops_eq hd]
  have h : (M.tap hd).ten.cylSb Y (X := X) ⊤ = ⊤ := TensorPP.cyl_top ..
  rw [h]

lemma move_eq (p : Sb (M.W.eval d X)) (m : S.Move) :
    M.run.moveSb m p = ((M.ctrl hd).run m).wireSb p := by
  obtain ⟨f,rfl⟩ := M.W.column p
  rw [M.run.moveSb_range]
  let a := M.W.coeff f d
  change ((M.ops d).2.move m a).range = ((M.ctrl hd).run m).wireSb a.range
  rw [← Mor.push_top, ← Mor.push_top, RawPP.Hom.wireSb_push, M.ops_eq hd,
    RawPP.Hom.wireSb_top]
  rfl

structure Reload where
  A : (port F hd).sys.Amplifier K (M.run.port hd).sys
  full : A.Full
  close {X : N} (i) (p : Sb (eval F d (K.bat i ⊗ₒ X))) :
    A.close i p = M.close hd i p
  base {X : N} (p : Sb (eval F d X)) :
    A.base p = (M.hub hd).sb p

instance : Nonempty (M.Reload hd) := by
  have h : ∃ A : (port F hd).sys.Amplifier K (M.run.port hd).sys,
      A.Full ∧ (∀ {X : N} (i) (p : Sb (eval F d (K.bat i ⊗ₒ X))), A.close i p = M.close hd i p) ∧
        (∀ {X : N} (p : Sb (eval F d X)), A.base p = (M.hub hd).sb p) := by
    rw [M.port_eq hd]
    exact ⟨M.amp hd, M.full hd, fun _ _ => rfl, fun _ => rfl⟩
  obtain ⟨a,b,c,d⟩ := h
  exact ⟨⟨a,b,c,d⟩⟩

def load := Classical.choice (inferInstance : Nonempty (M.Reload hd))

theorem reload_dances :
    (M.load hd).A.Dances (.id S) (M.run.controller d).storage where
  support i p := by
    intro m n h
    change M.run.moveSb m _ = M.run.moveSb n _
    rw [M.move_eq hd, M.move_eq hd, (M.load hd).close]
    exact (M.dance hd).support i p h
  equiv h _ p := by
    change M.run.moveSb _ _ = _
    rw [M.move_eq hd, (M.load hd).close, (M.load hd).close]
    exact (M.dance hd).equiv h p

abbrev bridge : (port F hd).Emb (M.run.port hd) :=
  (M.load hd).A.base

theorem bridge_sb (p : Sb (eval F d X)) :
    (M.bridge hd).sb p = (M.hub hd).sb p := (M.load hd).base p

end
end OAI.NumberTheory.Langlands.Low.Vat
