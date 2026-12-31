module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Dock.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.MusicAct

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Mosaic Polygon Profile
variable {A B : R.Alg} {d : Dock R.p A} {i : R.I} {k : ℕ}
    {a : Mosaic (S.profile i).word}

namespace Dock

lemma key_pulse (d : Dock R.p A) (g) :
    Gauge.map d.key (Shape.twist R ⊤ A g) =
      d.pulse R.σ (Gauge.map d.key g) := by
  have h (x) : d.key (R.twist ⊤ A x) = d.F (d.key x) := by
    simp only [key, RingHom.comp_apply, Ground.unjet_twist, F_pay]
  exact funext fun _ => Units.ext (Matrix.ext fun _ _ => h _)

variable {q : S.inputs A} {m : S.Actor ⊤ A}

abbrev bat (d : Dock R.p A) (i : R.I) (h : m.Fits q) :
    (S.profile i).Actors (fun j => d.key (S.tags ⊤ q ⟨i,j⟩)) :=
  Actors.map d.key (fun _ => rfl) (Changes.Fit.actor h i)

lemma part_act (h : m.Fits q) (x : S.atlas ⊤ A) :
    d.part i (h.act x) = (d.bat i h).act (d.pulse R.σ) (d.part i x) :=
  Actors.map_act (Shape.twist ..) _ _ _ d.key_pulse _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Dock
