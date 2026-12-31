module

public import OAI.NumberTheory.Langlands.Low.Plus
public import OAI.NumberTheory.Langlands.Low.Vat.VatLabel
public import OAI.NumberTheory.Langlands.Low.Feed
public import OAI.NumberTheory.Langlands.Low.Road
import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.FunctorExt

/-! Deploy using transverse properties of Plus. -/

public section

namespace OAI.NumberTheory.Langlands.Low.Plus

open CategoryTheory.Langlands

open scoped Ac
open Transverse

variable {K C : Ac.{0}} [Tensor K]
    [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {I : Type} {U : UFrame I} {s : SpoolData K}
    {G : TFun (U.spool fun _ => s) (FB C)}

theorem isLocal (h : Ready U s G) : Local G := fun _ _ _ _ e => h.ae e

local notation "K₀" => U.spool (fun _ => s)

private lemma replica (d) (hd : 0 < d) (X Y : K₀) (p : (port G hd).sys.pred (X ⊗ₒ Y)) :
    (port (full G) hd).sys.replicaDist (X := (show Plus G from X))
      (Y := (show Plus G from Y)) (Z := (show Plus G from Y)) p p =
      (port G hd).sys.replicaDist p p := by
  let x : Plus G := X
  let y : Plus G := Y
  have b : (full G).map (x ◁ₐ (tBraid y y).hom) = G.map (X ◁ₐ (tBraid Y Y).hom) := by
    have h := G.tm_map (aid X) (tBraid Y Y).hom
    rw [AF.map_aid] at h
    exact h
  let p' := (port G hd).sys.ten.cyl12 Y p
  change dist p' (((win d).map ((full G).map (x ◁ₐ (tBraid y y).hom))).push p') = _
  rw [b]
  rfl

theorem att (h : Ready U s G) (d) (hd : 0 < d) :
    (port (full G) hd).sys.Attained where
  toComplete := ⟨(h.attained hd).completeSpace⟩
  descend {X Y} hy p := by
    erw [replica]
    exact (h.attained hd).descend (X := (show K₀ from X)) (Y := (show K₀ from Y)) hy p

theorem covers (h : Ready U s G) : Covers (full G).toAF (rank (full G)) := by
  have h' : Covers G.toAF (rank G) := by rw [funext h.ranks]; exact h.covers
  exact h'

omit [Subsingleton (Eval C)] in
theorem along : (adapter G).seq (full G) = G := by
  refine TFun.hext (fun _ => rfl) (fun _ => HEq.rfl) ?_ ?_
  · intro X Y
    apply heq_of_eq
    apply IsoA.ext
    change (G.mul X Y).hom ≫ₐ aid _ = _
    rw [Mor.seq_aid]
  · apply heq_of_eq
    apply IsoA.ext
    change G.unit.hom ≫ₐ aid _ = _
    rw [Mor.seq_aid]

variable [LengthComplete C] [StarTensor C] [WindowTensor C] [Abel C.op]
  [VatAPI] [Wires.ExtensionKit.{0,0}]
  {S T : Store.{0}} [DirectedStore T] [T.Pulls] {D : ChartBook S} {B : ChartBook T}
  {N : Ac.{0}} [Tensor N] {P : PackOn D N} {J : TFun N K}
  {ρ : S.Hom T} {π : D.Morphism B ρ}

theorem deploy
    (h : Ready U s G)
    (strong : Strong (rank (full G)))
    (op : Strong (fun X : (Plus G).op => rank (full G) X.unop))
    (R : PackOn B (Plus G))
    (small : R.Small (rank (full G)))
    (cofinal : R.Cofinal (rank (full G)))
    (transport : P.Transport R π (J.seq ((U.spoolDiagonal s).seq (adapter G))))
    (trace : Slotwise G P J (full G) (adapter G) (enter G) transport)
    (serves : ∀ r : S.Routes, ∃ t, ρ.Serves r t) :
    Nonempty (Deployment U s G P J) := by
  have f : (full G).Full := fun _ _ g => ⟨g,rfl⟩
  have g : (full G).Faithful := fun _ _ _ _ h => h
  obtain ⟨M⟩ := VatAPI.vat (feed _ _ small cofinal (covers h) f strong op)
  obtain ⟨l,rfl',ex⟩ := M.label (att h) f g cofinal transport
    (fun t => Slotwise G P J (full G) (adapter G) (enter G) t) trace
  have e : ((U.spoolDiagonal s).seq (adapter G)).seq (full G) = (U.spoolDiagonal s).seq G := by
    rw [TFun.seq_assoc,along]
  have routes : ∀ r : S.Routes, ∃ t, l.ρ.Serves r t := by
    rw [rfl']; exact serves
  exact ⟨{
    L := {
      B := M.cloud
      F := full G
      dock := M.dock (att h) f g
      enter := (U.spoolDiagonal s).seq (adapter G)
      label := l
    }
    adapter := adapter G
    surj := fun X => ⟨X,rfl⟩
    along := along
    diagonal := rfl
    cast := e
    routes := routes
    pulls := inferInstanceAs T.Pulls
    complete := M.complete
    ballast := ex
  }⟩

end OAI.NumberTheory.Langlands.Low.Plus
