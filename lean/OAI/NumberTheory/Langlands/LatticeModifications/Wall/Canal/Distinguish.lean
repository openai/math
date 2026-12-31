module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Eyelet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Entry

/-!
# # Kernel on a screen fiber determined by probe tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S S' : Shape R} {D : Setting R}
  {Z : Screen D S'}

abbrev Twin (Z : Screen D S') := pb Z.spBase Z.spBase

lemma twin_test {l : Reed S'} (v : l.Valid) (m : Z.toLayer.reed.Map l) :
    Window (X := Twin Z)
      (fun _ w => m.f.app w.1.1 = m.f.app w.1.2) := by
  refine Window.eq (diagonal v) (pb.fst _ _ ≫ m.f) (pb.snd _ _ ≫ m.f) (hom_ext ?_)
  intro B w
  change l.base.app (m.f.app _) = l.base.app (m.f.app _)
  rw [m.base,m.base]
  exact congrArg _ w.2

namespace Curtain

variable {A : Space R.k} {G : GD A} {n : ℕ} {r : Reed S}
  {ι : Type} {P : ι → Probe S' D} {p : Scan D r}
  {C : Channel G r S' n} {dot : Bows S S'}
  (c : Curtain C dot p P Z)
lemma distinguishes [Finite ι] [ChartedAPI R.k] [Clamber S'] [ClearSky R]
    (base : Charted (S'.atlas Z.level)) (v : Z.toLayer.reed.Valid)
    {l : Reed S'} {q : Scan D l} (low : l.Valid) (s : Probe.Separates P q)
    {m : Z.toLayer.reed.Map l} (reads : m.Reads Z.reading.scan q) :
    c.Distinguishes m := by
  intro B x y e
  let w : Twin Z B := ⟨(x,y),e⟩
  have room : Charted (Twin Z) := v.chart.pb v.chart base _ _
  refine Window.le room (Window.all (fun i => twin_test (P i).valid (c.test i)))
    (twin_test low m) ?_ (x := w)
  rintro ⟨⟨x',y'⟩,e'⟩
  obtain ⟨t,hit⟩ := Clamber.up (Z.spBase.app x')
  obtain ⟨u,rfl⟩ := visible t
  obtain ⟨d,rfl⟩ := Z.reading.surj u x' hit.symm
  obtain ⟨d',rfl⟩ := Z.reading.surj u y' (hit.trans e').symm
  intro same
  exact (reads u d).trans ((s u d d' (fun i =>
    (c.reads i u d).symm.trans ((same i).trans (c.reads i u d')))).trans
      (reads u d').symm)

end Curtain
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
