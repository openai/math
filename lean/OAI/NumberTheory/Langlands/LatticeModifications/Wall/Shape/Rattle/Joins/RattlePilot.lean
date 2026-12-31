module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Audible
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.JointsFramed
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square.Wrap

/-!
# Piloting across a rattle

A full joined pair promotes to a tied pair with known wrapping squares.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle

open Profile Exchange

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {F : FieldOver R.toGround} {q : S.inputs F.ring}
  {C : Scene S F} {D : Scene r.dst F}
  {x : C.Framed} {v : r.dst.atlas ⊤ F.ring}

theorem Joins.pilot (J : r.Joins q x.pilot.data v)
    (hc : C.At (Scene.qVal q)) (a : r.Agrees C D) :
    ∃ y : D.Framed, y.pilot.data = v ∧ (∀ i, (x i).close = (y i).close) ∧
      r.Tied x.strings y.strings ∧
      ∀ i b (h : (r.tip i).info = some b),
        ((r.square h x.pilot.data v).map (R.unjet F.ring)).Wraps b.x b.y
          (C.tag (r.left h)) (C.tag (r.right h))
          ((x i).string.lat ((r.tip i).fst h).castSucc)
          ((x i).string.lat ((r.tip i).fst h).succ)
          ((x i).string.lat ((r.tip i).snd h).succ)
          ((y i).string.lat ((r.tip i).vertex ((r.tip i).fst h).succ)) := by
  have j (i) : (r.tip i).Joins (C.tags i).tag (x i).data (r.dst.full v i) := by
    change (r.tip i).Joins _ (x.data i) _
    rw [← x.pilot_full]
    exact (J i).map _ ((C.clutch hc).unjet i)
  have e (i k) : (C.tags i).z k = (D.tags i).z ((r.tip i).panel k) :=
    congrArg Tag.z (a ⟨i,k⟩)

  obtain ⟨y,dy,close⟩ : ∃ y : D.Framed, y.data = r.dst.full v ∧
      ∀ i, (x i).close = (y i).close := by
    choose y d c using fun i => (j i).framed (e i) rfl
    exact ⟨y,funext d,c⟩
  have j' (i) : (r.tip i).Joins (C.tags i).tag (x i).data (y i).data := by
    change (r.tip i).Joins _ _ (y.data i)
    rw [dy]
    exact j i
  refine ⟨y,r.dst.full_bijective.1 (y.pilot_full.trans dy),close,
    fun i => (j' i).tied (e i) rfl (close i),?_⟩
  intro i b h
  have sq : (r.tip i).square h (x.data i) (y.data i) =
      (r.square h x.pilot.data v).map (R.unjet F.ring) := by
    rw [dy,← x.pilot_full]
    exact Tip.square_map ..
  rw [← sq]
  exact ⟨(j' i).valid h, (j' i).positions (e i) rfl (close i) h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
