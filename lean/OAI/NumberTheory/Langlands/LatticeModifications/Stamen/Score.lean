module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Yard
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Beam
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.ShadeDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShadeTools.Tools
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.Bench
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Reading the coupon test

Identify the wide lamp beam score with transmitted slit length
in the narrow observation, using comparison of matched cuts.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Supply Iris
open scoped Ac

section

variable {B : Bench} {p q : Lamp B} {S : Lamp.Shade p q}
    {X Y Z D E : B.N}

private lemma scaled (h : S.Sound) {A C : p.Cut X} {a c : q.Cut X}
    (u : S.Reduces A a) (v : S.Matches C c) :
    p.factor * gap A C = q.factor * gap a c := by
  obtain rfl := show C = _ from v
  unfold Lamp.Shade.lift
  unfold Lamp.Shade.Reduces at u
  rw [← Mor.gap_gc, u, gap, ← h.exact.sub_inf, mul_sub,
    Sb.rk_eq, Sb.rk_eq, h.sb_sub, h.sb_sub, ← mul_sub]
  rfl

lemma slit_test (t : Source p.H) (K : p.Cut X) :
    len _ ((t.app _).pull K).quot = gap (slit p.eye t X) K := by
  rw [slit, ← Mor.push_top, Mor.gap_gc, gap, top_inf_eq, Sb.rk_top]
  exact (sub_eq_of_eq_add' ((len _).sb_add_quot _).symm).symm

variable [ShadeTools] (h : S.Sound) (w : q.eye.Power)

lemma wr_eq (hq : q.Good) (K : q.Cut X) (Y : B.N) :
    q.wr K Y = w.cyl Y K := by
  obtain ⟨f,rfl⟩ := ShadeTools.cover hq K
  rw [ShadeTools.wr_range hq, q.eye.map_wr, ← Mor.push_top,
    ← Mor.push_top (q.eye.map f), w.cyl_push, w.cyl_top]

include h

private lemma cones {C : Type} (U : C → p.Cut Z) (u : C → q.Cut Z)
    (f : Mor (X ⊗ₒ Y) Z) (g : Mor D (Y ⊗ₒ E))
    (cs : Finset C) (H : ∀ c ∈ cs, S.Reduces (U c) (u c)) :
    S.Matches
      (cs.inf fun c => (p.eval.map (Insert.one f g)).pull
        (p.wr (U c ⊔ p.deep _) E))
      ((q.eval.map (arc X g)).pull (w.cyl E ((q.eval.map f).pull (cs.inf u)))) := by
  rw [cyl_pull, ← Mor.seq_pull, ← AF.map_seq, arc, Mor.seq_assoc, ← Insert.one]
  classical
  induction cs using Finset.induction_on with
  | empty =>
      rw [Finset.inf_empty, Finset.inf_empty, w.cyl_top, Mor.pull_top]
      exact h.matches_top _
  | @insert c cs _ ih =>
      rw [Finset.inf_insert, Finset.inf_insert, w.cyl_inf, Mor.pull_inf]
      refine Lamp.Shade.Matches.inf h ?_ (ih (fun c hc => H _ (Finset.mem_insert_of_mem hc)))
      rw [← wr_eq _ h.narrow]
      have k := (H c (by simp)).sup h ((h.matches_deep _).reduces h)
      rw [sup_bot_eq] at k
      exact ((k.matches_of_deep_le h le_sup_right).wr h E).pull_p h _

end

variable {I C : Type} {M : Machine I} {p : Lamps M} {Y : I → Tokens} [ShadeTools]

lemma score (k : BeamTest p C) (g : Beam M Y)
    (i : I) (A : Tokens) (cs : Finset C) (N b : ℝ)
    {q : Lamp (M.bench i)} {S : Lamp.Shade (p i) q} (h : S.Sound) (w : q.eye.Power)
    (r : Source q.H)
    (hr : ∀ X, S.Reduces (slit (p i).eye (k.τ i (k.W-b)) X) (slit q.eye r X))
    (u : C → q.Cut (M.V i (A ∪ Y i)))
    (hu : ∀ c ∈ cs, S.Reduces ((k.plate c N).cut i _) (u c)) :
    g.score k i A cs N b =
      q.factor * yard w r (g.val i)
        ((q.eval.map ((M.book i).mul A (Y i) _)).pull (cs.inf u)) := by
  rw [Beam.score, Beam.bad, slit_test]
  exact scaled h (hr _) (cones h w _ u _ (g.val i) cs hu)

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
