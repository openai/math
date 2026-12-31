module

public import OAI.NumberTheory.Langlands.Low.Dock.Burst
public import OAI.NumberTheory.Langlands.Low.Plus.PlusTransport
public import OAI.NumberTheory.Langlands.StorageFinite
public import OAI.NumberTheory.Langlands.Low.Covers
public import OAI.NumberTheory.Langlands.WireSys.Attained
public import OAI.CategoryTheory.Langlands.WindowTensor
public import OAI.NumberTheory.Langlands.SpoolLength

/-!
# Road theorem: assembling actual low actors

Input to the construction is a local realization of sequences of
wires (spool), respecting almost everywhere equality. It should
be complete, scalar, satisfy battery covering, and have attainment
in each positive window. Slot packs for amplification may be prescribed
at input on the original single wires.

Interface.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable {K C N : Ac.{0}} [Tensor K] [Tensor N]
    [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {I : Type} (U : UFrame I) (s : SpoolData K)
    (G : TFun (U.spool fun _ => s) (FB C))
    {S : Store.{0}} {D : ChartBook S}
    (P : PackOn D N) (J : TFun N K)

/-- Readiness properties of a spooled realization. -/
structure Ready : Prop where
  sizes (r : ℝ) : 0 ≤ r → ∃ X, s.mass X = r
  ranks (X) : rank G X = (U.spoolMass (fun _ => s)).mass X
  covers : Covers G.toAF (U.spoolMass fun _ => s).mass
  ae {X Y : U.spool fun _ => s} {f g : Mor X Y} :
    (∀ᶠ i in U.f, (U.spoolEval (fun _ => s) i).map f = (U.spoolEval (fun _ => s) i).map g) →
      G.map f = G.map g
  attained {d} (hd : 0 < d) : (port G hd).sys.Attained

/-- Landing witnessing the road theorem. -/
structure Deployment [Wires.ExtensionKit.{0,0}] where
  L : Landing C P J
  adapter : TFun (U.spool fun _ => s) L.B.N
  surj : Function.Surjective adapter.obj
  along : adapter.seq L.F = G
  diagonal : (U.spoolDiagonal s).seq adapter = L.enter
  cast : L.enter.seq L.F = (U.spoolDiagonal s).seq G
  routes (r : S.Routes) : ∃ t, L.label.ρ.Serves r t
  pulls : L.B.S.Pulls
  complete : LengthComplete L.B.C
  /-- Full amplification credential. The wider family is the
  repetition of a padded pack; `P` is marked on the diagonal. -/
  ballast : ∃ (v : L.dock.Burst) (π : D.Morphism v.D L.label.ρ)
      (t : P.Transport v.K π (J.seq L.enter)),
    (∀ (d) (hd : 0 < d), (v.amp hd).IsPull t (L.label.amp hd)) ∧
    Plus.Slotwise G P J L.F adapter L.enter t

theorem Deployment.exhibits [Wires.ExtensionKit.{0,0}] {U s G P J}
    (d : Deployment (K := K) (N := N) (C := C) (I := I) (D := D) U s G P J) :
    d.L.label.Exhibits :=
  let ⟨_, _, _, h, _⟩ := d.ballast
  ⟨_, _, _, h⟩

theorem Deployment.wide [Wires.ExtensionKit.{0,0}] {U s G P J}
    (d : Deployment (K := K) (N := N) (C := C) (I := I) (D := D) U s G P J)
    {w} (hw : 0 < w) :
    ∃ (S : Store.{0}) (D : ChartBook S) (M : PackOn D d.L.B.N)
      (v : (port d.L.F hw).sys.Amplifier M (d.L.B.R.port hw).sys), v.Full := by
  obtain ⟨x,_⟩ := d.exhibits
  exact ⟨_,_,_,_,x.full hw⟩

class Road : Prop where
  land {K C N : Ac.{0}} [Tensor K] [Tensor N] [QLinear K]
      [Abel C] [Measured C] [TauDepth C] [LocalCore C]
      [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
      [StarTensor C] [WindowTensor C] [LengthComplete C]
      {I : Type} (U : UFrame I) [U.CI] (s : SpoolData K)
      (G : TFun (U.spool fun _ => s) (FB C)) (h : Ready U s G)
      {S : Store.{0}} [S.Pulls] {D : ChartBook S}
      (P : PackOn D N) (J : TFun N K) (p : P.Small (fun X => s.mass (J X)))
      [Wires.ExtensionKit.{0,0}] :
    Nonempty (Deployment U s G P J)

end OAI.NumberTheory.Langlands.Low
