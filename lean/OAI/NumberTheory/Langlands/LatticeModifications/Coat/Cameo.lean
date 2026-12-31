module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Chart
public import OAI.NumberTheory.Langlands.LatticeModifications.Socket.Spectator
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# Cameo: a coefficient chart before adding a spectator
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open scoped Ac

variable {C : Ac.{0}} [Abel C]

lemma pull_cospan {X Y Z : C} (f : Mor X Z) (i : Mor Y Z)
    (e : f.Epic) (m : i.Monic) (p : Sb Y) :
    (cospan f i e m).pull p = f.pull (i.push p) := by
  ext
  simp only [Sq.mem_pull, cospan_has, Mor.mem_pull, Mor.mem_push]

variable {G : Type} [AddCommGroup G]

section
variable {N : Ac.{0}} [Tensor N] {R : Graded N G}
variable (c : Coat R) (F : AF N C)

lemma cameo_epi (g) : (F.map (c.π.app g)).Epic := by
  intro y
  exact ⟨(F.map (c.σ g)) y, by rw [← Mor.seq_apply, ← F.map_seq, c.σπ, F.map_aid, Mor.aid_apply]⟩

lemma cameo_mono (g) : (F.map (c.i.app g)).Monic := by
  intro x y h
  have h := congrArg (F.map (c.ρ g)) h
  simpa only [← Mor.seq_apply, ← F.map_seq, c.iρ, F.map_aid, Mor.aid_apply] using h

def cameo (g) : Sq (F (c.B.v g)) (F (R.v g)) :=
  cospan _ _ (c.cameo_epi F g) (c.cameo_mono F g)

lemma cameo_pull (g) (p : Sb (F (R.v g))) :
    (c.cameo F g).pull p = (F.map (c.π.app g)).pull ((F.map (c.i.app g)).push p) :=
  pull_cospan ..

lemma cameo_lo (g) : (c.cameo F g).lo = (F.map (c.π.app g)).ker := by
  rw [Sq.lo, cameo_pull, Mor.push_bot, Mor.pull_bot]

lemma cameo_hi (g) :
    (c.cameo F g).hi = (F.map (c.π.app g)).pull (F.map (c.i.app g)).range := by
  rw [Sq.hi, cameo_pull, Mor.push_top]

lemma chart_pull (X) (g) (p : Sb (F (X ⊗ₒ R.v g))) :
    (c.chart F X g).pull p =
      (F.map (X ◁ₐ c.π.app g)).pull ((F.map (X ◁ₐ c.i.app g)).push p) :=
  pull_cospan ..

lemma chart_lo (X) (g) :
    (c.chart F X g).lo = (F.map (X ◁ₐ c.π.app g)).ker := by
  rw [Sq.lo, chart_pull, Mor.push_bot, Mor.pull_bot]

lemma chart_hi (X) (g) :
    (c.chart F X g).hi =
      (F.map (X ◁ₐ c.π.app g)).pull (F.map (X ◁ₐ c.i.app g)).range := by
  rw [Sq.hi, chart_pull, Mor.push_top]
end

variable {B : Bench} {R : Graded B.N G}
variable (c : Coat R) (s : Socket B) (X : B.N) (g : G)

lemma chart_cameo (p : Sb (s.eye.eval (R.v g))) :
    (c.chart s.eye.eval X g).pull (s.lcyl X p) =
      s.lcyl X ((c.cameo s.eye.eval g).pull p) := by
  erw [chart_pull, cameo_pull, s.lcyl_pull, s.lcyl_push,
    s.eye.active.wl_passive, s.eye.active.wl_passive]

lemma chart_lo_lcyl :
    (c.chart s.eye.eval X g).lo = s.lcyl X (c.cameo s.eye.eval g).lo := by
  rw [Sq.lo, Sq.lo, ← chart_cameo, s.lcyl_bot]

lemma chart_hi_lcyl :
    (c.chart s.eye.eval X g).hi = s.lcyl X (c.cameo s.eye.eval g).hi := by
  rw [Sq.hi, Sq.hi, ← chart_cameo, s.lcyl_top]

end OAI.NumberTheory.Langlands.LatticeModifications.Coat
