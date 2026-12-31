module

public import OAI.NumberTheory.Langlands.Low.Vat.VatDock
public import OAI.NumberTheory.Langlands.Low.Dock.Burst
public import OAI.NumberTheory.Langlands.StorageTransport
import OAI.NumberTheory.Langlands.Low.Vat.VatDecoder
import OAI.NumberTheory.Langlands.WireSys.Amplifier.ReampPull

/-!
Labeling the vat by any transported pack.
-/

namespace OAI.NumberTheory.Langlands.Low.Vat

open CategoryTheory.Langlands

open scoped Ac
noncomputable section

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {F : TFun N (FB C)} {S : Store.{0}} {B : ChartBook S}
    {K : PackOn B N} (M : Vat F K) {c d : ℝ} {X Y : N}
variable [DirectedStore S] [Wires.ExtensionKit.{0,0}]
    (att : ∀ d (hd : 0 < d), (port F hd).sys.Attained)

    (full : F.Full) (faith : F.Faithful)
    {N' : Ac.{0}} [Tensor N'] {G : TFun N' N} {T : Store.{0}} {ρ : T.Hom S}
    {D : ChartBook T} {P : PackOn D N'} {π : D.Morphism B ρ}

open WireSys.Amplifier

private def burst (h : K.Cofinal (rank F)) :
    (M.dock att full faith).Burst where
  D := B
  K := K
  cofinal := h
  amp hd := (M.load hd).A
  full hd := (M.load hd).full
  dances hd := M.reload_dances hd
  base _ _ _ := rfl
  down_push hc le i U := by
    erw [Reload.close,Reload.close]
    exact M.close_push hc le i U
  down_pull hc le i U := by
    erw [Reload.close,Reload.close]
    exact M.close_pull hc le i U
  decoder i X := by
    obtain ⟨v,eq⟩ := M.decoder i X
    refine ⟨v.hom,v.hom_isIso,fun d hd U => ?_⟩
    erw [Reload.close, eq, ← M.bridge_sb]
    rfl

public theorem label (h : K.Cofinal (rank F)) (t : P.Transport K π G)
    (trace : ∀ {B : ChartBook S} {R : PackOn B N} {ρ : T.Hom S} {π : D.Morphism B ρ},
      P.Transport R π G → Prop)
    (ht : trace t) :
    ∃ L : (M.dock att full faith).Label G P, L.ρ = ρ ∧
      ∃ (v : (M.dock att full faith).Burst) (π : D.Morphism v.D L.ρ) (t : P.Transport v.K π G),
        (∀ (d) (hd : 0 < d), (v.amp hd).IsPull t (L.amp hd)) ∧ trace t := by
  choose A s using fun d hd => exists_pull t (M.load (d := d) hd).A
  have close d hd i X p : (A d hd).close i (X := X) p = M.close hd (π i)
      (((win d).map (F.map (adapter t i X).inv)).push p) := by
    rw [(s d hd).close,(M.load hd).close]; rfl
  refine ⟨{
    ρ := ρ
    amp := A _
    dances := fun hd => (s _ hd).dances (M.reload_dances hd)
    base := fun hd _ p => (s _ hd).base p
    down_push := ?_
    down_pull := ?_
    decoder := ?_
  }, rfl, M.burst att full faith h, π, t, s, ht⟩
  · intro c d X hc le i U
    erw [close, close, ← M.close_push hc]
    rw [← Mor.seq_push, ← Mor.seq_push, down_nat]
  · intro c d X hc le i U
    erw [close, close, ← M.close_pull hc]
    let e := adapter t i X
    have push a p : ((win a).map (F.map e.inv)).push p = ((win a).map (F.map e.hom)).pull p :=
      ((eval F a).iso e.symm).push_eq_pull _
    rw [push,push,← Mor.seq_pull, ← Mor.seq_pull, down_nat]
  · intro i X
    obtain ⟨v,h⟩ := M.decoder (π i) (G X)
    let e := adapter t i X
    let a := (M.W.wire.iso e.symm).trans v
    refine ⟨a.hom,a.hom_isIso,fun d hd U => ?_⟩
    erw [close,h]
    change _ = (M.W.coeff (M.W.wire.map e.inv ≫ₐ v.hom) d).push ((M.bridge hd).sb U)
    rw [M.W.coeff_seq,M.W.coeff_wire, Mor.seq_push, ← (M.bridge hd).map_map,
      ← (M.bridge hd).push, M.bridge_sb]
    rfl

end
end OAI.NumberTheory.Langlands.Low.Vat
