module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Mast
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Expand

/-!
# Seat changes and tacking
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Travel Emission _root_.CategoryTheory Filter Lab
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {T' : J → Terrain l y'} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}


variable {δ : TempoBand frame} {t : Terrain l y} {t' : Terrain l y'} {w : ℝ}


variable [Serre.Available.{0}] {D : Depot K}

abbrev Hue.atPad (v : q.Hue D c w) (F) (t : Terrain l y) :=
  v {(q.pad F t).card} (q.pad F t).data

/-- Enough for posed comparisons at canonical seats.
The fee ratio may differ from the fare ratio. -/
structure Luff (q : Film l K S) (D : Depot K) (c F : Face) (t : Terrain l y)
    (t' : Terrain l y') (w : ℝ) (v v' : q.Hue D c w) (fare fee : ℝ) : Prop where
  left : q.Mast D c F t w v
  right : q.Mast D c F t' w v'
  incl {i j} : q.Tack c F t t' i j fare → i.pal = F →
    (D.incl frame (q.years fun _ => w) c i.data j.data).pull (v' {j.card} j.data) =
      fee • v {i.card} i.data

variable [Theme.GrowLaw]
variable {fare fee : ℝ} {v v' : q.Hue D c w} {δ' : TempoBand frame}

theorem Luff.swings (h : q.Luff D c F t t' w v v' fare fee)
    (e : q.Site δ d s F t w) (e' : q.Site δ' d s F t' w) (ne : c.Nonempty)
    (l : D.BasicLaw) {f} (a : q.Swings D c F t t' w fare f) :
    f.pull (Hue.atPad v' F t') = fee • Hue.atPad v F t := by
  obtain ⟨i,j,full,b,rfl⟩ := a
  have p := e.seat b.left.sub
  have q := e'.seat b.left.sub
  have z := h.right.wage (q.top ne e')
  unfold tack Hue.atPad
  erw [z.pull_comp, z.pull_comp, h.right.walk e' ne l b.right q,
    h.incl b full, ← h.left.walk e ne l p b.left]
  rfl

theorem Mast.reseat (h : q.Mast D c F t w v)
    (e : q.Site δ d s F t w) (ne : c.Nonempty)
    (l : D.BasicLaw) {G} (sub : c ⊆ G) (le : G ⊆ F)
    (g : q.Site δ' d s G t w) :
    (q.reseat D c G F t t w).pull (Hue.atPad v F t) = Hue.atPad v G t :=
  let a := g.seat sub
  h.walk e ne l ⟨a.pace,⟨a.pal.1,a.pal.2.trans le⟩,a.ok⟩ (e.seat (sub.trans le))

end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
