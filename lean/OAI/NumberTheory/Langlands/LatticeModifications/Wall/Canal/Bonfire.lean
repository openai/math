module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.RunWall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bonfire

/-!
# Arc-lifting supply from a bonfire
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open AG Shape Filter

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S} {B : Ordnance r.dst}

variable [ChartedAPI R.k] [ClearSky R] {o : r.Spark A}

theorem bonfire_runs (b : r.Bonfire o) (ab : r.Match A B)
    {m n : ℕ} (pos : 1 ≤ n) (e : n+3 ≤ m) :
    Runs (wall r A.T).current (b.roll ab pos e).arch :=
  wall_runs (b.toBeacon.flies ab pos e)

theorem bonfire_tide (b : r.Bonfire o) (ab : r.Match A B) :
    Tide b.f B := by
  intro n hn
  filter_upwards [eventually_ge_atTop (n+3), eventually_ge_atTop (R.n+3)] with m e k
  exact ⟨_, b.fair ab hn e k, bonfire_runs b ab hn e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
