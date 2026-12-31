module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Access
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Roof.Spark
import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint.PaintCost
import OAI.NumberTheory.Langlands.ArrowBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Faithful
import OAI.NumberTheory.Langlands.AF.AFGraph

/-!
# det:axis(3)

Strictness in the vertical category, preserved in extended unary arithmetic.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith FundamentalCurve Tower Vertical
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {D : Family T}
  {n : ℕ} {M : Mosaic T n} {C : Fan.Chart T n} {i : Fin n}
  {L L' : T.Level} {X Y : B.R.N} {f : M.S.A X Y}

/-- g displays f in a vertical category. -/
def Displays (D : Family T) (i : Fin n) (L' : T.Level) (f : M.S.A X Y)
    (g : Mor ((V D i L').bundle X).gen ((V D i L').bundle Y).gen) : Prop :=
  (V D i L').see ((V D i L').F.genGraph g) = M.graph f

theorem via_exit (e : T.Active i) [e.Valid]
    {v : BasedMap (V D i L').F (e.neutral.seq (H (L'.map e.base e.m)).F)}
    (k : Exit e v) (g) :
    Displays D i L' f g ↔ (out e v).arrow g = (M.paint e).arr f := by
  rw [Displays, ← e.emb.app_inj]
  change e.onWire _ = (M.paint e).chip (M.S.graph f) ↔ _
  rw [← k, ← out_cut, (out e v).cut_genGraph, (M.paint e).graph]
  exact (e.F.toAF.seq e.R.gen).graphSb_inj

variable [B.Valid] [T.Valid] [ActiveAPI]
  {t : Pose L n → B.R.view.A X Y}

theorem Runs.displays [T.product.Valid] (h : Runs M C L t f)
    (d : D.Good) (a : Access D) (i : Fin n) (l : L ≤ L') :
    ∃ g, Displays D i L' f g := by
  have k := (T.mem_stages (L := fun _ => L')).mpr
    (fun j => T.stage_mono _ l (T.mem_stages.mp h.atLevel j))
  obtain ⟨p,hp⟩ := ((d.scene i L' .bare).good.shows _).mpr k
  obtain ⟨e,he⟩ := T.exists_active i
  obtain ⟨v,w⟩ := ((a i L').target e).exit
  let m := out e v
  have b : m.cut p = e.F.genGraph ((M.paint e).arr f) := by
    rw [← (M.paint e).graph, out_cut, w _, hp]; rfl
  obtain ⟨g,hg⟩ := (m.mem_range_arrow_iff m.faithfulG _).mpr ⟨p,b⟩
  exact ⟨g,(via_exit e w _).mpr hg⟩

variable [SecondCountableTopology T.K] [InsertionAPI] [GoodModelAPI] [HavePointCore]

theorem Morning.bright (s : Morning L) (d : D.Good) (a : Access D)
    (ht : Born L t) (h : Runs M C L t f) {b} (k : Growth t b)
    {g} (p : Displays D i L' f g) :
    Bright ((V D i L').bundle X) ((V D i L').bundle Y) g b := by
  obtain ⟨m⟩ := Fan.Mirror.exists_mirror (T := T) i
  obtain ⟨v,w⟩ := ((a i L').target m.e).exit
  let j := out m.e v
  let S := V D i L'
  have z : (S.bundle X).deg = 0 :=
    (j.deg_eq _).symm.trans ((m.e.R.deg_iso (j.ciso X)).trans (M.gray m.e X))
  have r := s.bound ht h k i
  rw [← p, ← (d.scene i L' .bare).good.degree] at r
  obtain ⟨rg,hb⟩ := bounded z r
  refine ⟨rg,hb,(square_iff j rg).mp ?_⟩
  rw [(via_exit _ w g).mp p]
  exact s.square m ht h k

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
