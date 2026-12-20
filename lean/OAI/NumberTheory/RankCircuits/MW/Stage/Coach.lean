/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Stage.Equivariant
public import OAI.NumberTheory.RankCircuits.Flags.Envelope
public import OAI.NumberTheory.RankCircuits.Flags.ViewCompact

public import OAI.NumberTheory.RankCircuits.Rich.Epi

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.MW.Stage

open NSA Growth HX HX.Obj Square
open scoped Square.CastFees Bounds

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [PlaceAPI] [SQ.Passage]
  {z : Station} (S : Stage z)

variable {S} {g : Scale}

/-- Raw prox step. -/
theorem Lens.walk (h : S.Lens g) {c : ℝˢ} (m : g.Mod c) (n : 0 ≤ c)
    {t : z.G.R} (k : g.Mod t.val) (p : 0 ≤ t)
    {X : S.V.Flag} (b : X.box c) :
    ∃ Y : S.V.Flag, Y.box c ∧
      (∀ Z : S.V.Flag, Z.Fits g →
        t*S.height Y + sqDist Y X / 2 ≤ₐ[z.G.res g.v] t*S.height Z + sqDist Z X / 2) ∧
      ∀ i, S.Free g i → (i.move Y).d₁ Y / S.V.dim ≤ₐ[z.G.res g.v] (i.move X).d₁ X / S.V.dim := by
  let : Fact (g < z.G) := ⟨h.below⟩
  let s := g.res t
  have a : Shade t s := .read h.below.le k
  have sn : 0 ≤ s := by rtrop only [p,a]
  let L := s • h.loss
  have x := b.fits m
  obtain ⟨Y,y,d,e⟩ := h.view.exists_project_box m n
    (L.envelope.box (h.view.box_project (hx:=x) m b))
  refine ⟨Y,d,fun Z z' => ?_,fun i free => ?_⟩
  · apply ((((a.mul (h.shade y)).add (h.dist y x).half)).le
      ((a.mul (h.shade z')).add (h.dist z' x).half)).mp
    rw [e]
    simpa only [Arena.Loss.envelope_eq,L,Arena.Loss.smul_apply,max_eq_left sn]
      using L.envelope_le (h.view.project X x) (h.view.project Z z')
  · have iso (w) : L (h.view.act i w) = L w := by
      simp only [L,Arena.Loss.smul_apply,h.invariant free]
    have j {F : S.V.Flag} (f : F.Fits g) :
        Shade ((i.move F).d₁ F / S.V.dim)
          ((h.view.act i (h.view.project F f)).d₁ (h.view.project F f)) := by
      rw [Arena.Obj.act_eq,Arena.Obj.move_project]
      exact h.d₁ (f.map i.cutMap) f
    apply ((j y).le (j x)).mp
    rw [e,← L.envelope_P_map _ _ _ iso]
    exact L.envelope.d₁ ..

/-- Max-loss test for epigraph closure. -/
theorem Lens.select (h : S.Lens g) {c : ℝˢ} (m : g.Mod c) (n : 0 ≤ c)
    {r : z.G.R} (k : g.Mod r.val) {X : S.V.Flag} (x : X.Fits g) :
    ∃ Y : S.V.Flag, Y.box c ∧ ∀ Z : S.V.Flag, Z.box c →
      max (S.height Y - r) (sqDist Y X) ≤ₐ[z.G.res g.v] max (S.height Z - r) (sqDist Z X) := by
  let : Fact (g < z.G) := ⟨h.below⟩
  have s := Shade.read h.below.le k
  obtain ⟨q,b,a⟩ := h.loss.epi_min (h.view.project X x) (g.res r) (g.res c) (by rtrop only [m,n])
  obtain ⟨Y,y,p,rfl⟩ := h.view.exists_project_box m n b
  have sh {F : S.V.Flag} (f : F.Fits g) := ((h.shade f).sub s).max (h.dist f x)
  exact ⟨Y,p,fun _ w => ((sh y).le (sh (w.fits m))).mp (a _ (h.view.box_project m w))⟩
