module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SurfaceDrum
public import OAI.NumberTheory.Langlands.ScoreRealize
public import Mathlib.MeasureTheory.Measure.Prod
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Bare and static scores: beams and product grids
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {S : Static} {X Y : Screen S} {A B : Alphabet} {r : X.Flag A}

namespace Screen

theorem Bare.scale (h : X.Bare r) (t : ℝ) : X.Bare (r.scale t) := by
  rcases h with ⟨s, rfl⟩
  exact ⟨_, X.run_scale _ s t⟩

theorem Bare.addConst (h : X.Bare r) (t : ℝ) : X.Bare (r.addConst t) := by
  rcases h with ⟨s, rfl⟩
  exact ⟨_, X.run_addConst _ s t⟩

theorem Bare.add (h : X.Bare r) {s : X.Flag A} (hs : X.Bare s) : X.Bare (r+s) := by
  rcases h with ⟨r, rfl⟩
  rcases hs with ⟨s, rfl⟩
  exact ⟨_, X.run_add _ r s⟩

theorem bare_unit (r : X.Flag finiteKit.unit) : X.Bare r :=
  ⟨r, by rw [Port.bare_unit, Rack.run_refl]⟩

theorem Bare.flag (h : X.Bare r) (b : Beam X Y) : Y.Bare (b.flag r) := by
  rcases h with ⟨s, rfl⟩
  exact ⟨_, (b.flag_run _ s).symm⟩

theorem Bare.run (h : X.Bare r) (p : Port A B) : X.Bare (X.run p r) := by
  rcases h with ⟨s, rfl⟩
  rw [← Rack.run_trans, Port.bare_trans]
  exact ⟨_, rfl⟩

theorem IsAge.run (h : X.IsAge r) (p : Port A B) : X.IsAge (X.run p r) where
  bare := h.bare.run p
  rk_ge t := by rw [Rack.ge_run, Rack.rk_push, h.rk_ge]

theorem Bare.run_self (h : X.Bare r) (p : Port A A) : X.run p r = r := by
  rcases h with ⟨s, rfl⟩
  rw [← Rack.run_trans, Port.bare_trans]

theorem push_depth (p : Port A B) (r : X.Flag A) (d : S.Flag A) :
    X.push p (X.depth r d) = X.depth (X.run p r) (S.run p d) := by
  rw [depth, depth, play_run, ← Rack.run_add, Rack.ge_run]

/-- Transmission of a bare + static score is exact; in particular
layer cuts on bare flags transmit unchanged (except that of course
the bare flag's law changes in general). -/
theorem Bare.flag_add_play (h : X.Bare r) (b : Beam X Y) (d : S.Flag A) :
    b.flag (r + X.play d) = b.flag r + Y.play d := by
  rcases h with ⟨s, rfl⟩
  simpa using b.flag_add_play (Port.apart_bare (.refl A)).symm s d

theorem Bare.cut_depth (h : X.Bare r) (b : Beam X Y) (d : S.Flag A) :
    b.cut (X.depth r d) = Y.depth (b.flag r) d := by
  rw [depth, depth, ← h.flag_add_play, Beam.ge_flag]

end Screen

end OAI.NumberTheory.Langlands.GaloisReciprocity

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Screen

open MeasureTheory

variable {S : Static} {X : Screen S} {A : Alphabet} {r s : X.Flag A}

private def regs (X : Screen S) (A : Alphabet) :
    IndepPair (X.Cut finiteKit.unit) (S.Cut A) (X.Cut A) where
  left := (X.pushHom (.bare A)).toBoundedLatticeHom
  right := (X.stHom A).toBoundedLatticeHom
  rk_inf x d := by
    change rk (X.push _ x ⊓ X.st d) = _
    simpa only [Rack.push_refl] using X.indep (Port.apart_bare (.refl A)).symm x d

theorem Bare.add_play_add (hr : X.Bare r) (hs : X.Bare s) (d e : S.Flag A) :
    (r + X.play d) + (s + X.play e) = (r+s) + X.play (d+e) := by
  rcases hr with ⟨r, rfl⟩
  rcases hs with ⟨s, rfl⟩
  rw [← Rack.run_add]
  exact Score2.toScore_injective ((regs X A).tensor_add r d s e).symm

theorem Bare.pairLaw_add_play (hr : X.Bare r) (hs : X.Bare s) (d e : S.Flag A) :
    (r + X.play d).pairLaw (s + X.play e).toScore =
      ((r.pairLaw s).prod (d.pairLaw e)).map (fun p => p.1 + p.2) := by
  rcases hr with ⟨r, rfl⟩
  rcases hs with ⟨s, rfl⟩
  rw [Rack.pairLaw_run]
  exact (regs X A).pairLaw_tensor r d s e

theorem Bare.law_add_play (hr : X.Bare r) (d : S.Flag A) :
    (r + X.play d).law = (r.law.prod d.law).map (fun p => p.1 + p.2) := by
  rcases hr with ⟨r, rfl⟩
  rw [Rack.law_run]
  exact (regs X A).law_tensor r d

theorem Bare.grid11 (hr : X.Bare r) (d : S.Flag A) :
    ∃ G : Grid (ℝ × ℝ) (X.Cut A),
      G.law = r.law.prod d.law ∧
      G.Realizes r (fun p => p.1) ∧
      G.Realizes (X.play d) (fun p => p.2) := by
  rcases hr with ⟨r, rfl⟩
  have h := (regs X A).joint_tensorGrid r.grid d.grid
  refine ⟨(regs X A).tensorGrid r.grid d.grid, ?_, ?_, ?_⟩
  · simp
  · exact (r.realizes.mapGrid (regs X A).leftHom).fst h
  · exact (d.realizes.mapGrid (regs X A).rightHom).snd h

theorem Bare.grid12 (hr : X.Bare r) (d e : S.Flag A) :
    ∃ G : Grid (ℝ × (ℝ × ℝ)) (X.Cut A),
      G.law = r.law.prod (d.pairLaw e) ∧
      G.Realizes r (fun p => p.1) ∧
      G.Realizes (X.play d) (fun p => p.2.1) ∧
      G.Realizes (X.play e) (fun p => p.2.2) := by
  rcases hr with ⟨r, rfl⟩
  have h := (regs X A).joint_tensorGrid r.grid (d.pairGrid e)
  refine ⟨(regs X A).tensorGrid r.grid (d.pairGrid e), ?_, ?_, ?_, ?_⟩
  · simp
  · exact (r.realizes.mapGrid (regs X A).leftHom).fst h
  · exact ((d.realizes_fst e).mapGrid (regs X A).rightHom).snd h
  · exact ((d.realizes_snd e).mapGrid (regs X A).rightHom).snd h

theorem Bare.grid22 (hr : X.Bare r) (hs : X.Bare s) (d e : S.Flag A) :
    ∃ G : Grid ((ℝ × ℝ) × (ℝ × ℝ)) (X.Cut A),
      G.law = (r.pairLaw s).prod (d.pairLaw e) ∧
      G.Realizes r (fun p => p.1.1) ∧
      G.Realizes s (fun p => p.1.2) ∧
      G.Realizes (X.play d) (fun p => p.2.1) ∧
      G.Realizes (X.play e) (fun p => p.2.2) := by
  rcases hr with ⟨r, rfl⟩
  rcases hs with ⟨s, rfl⟩
  have h := (regs X A).joint_tensorGrid (r.pairGrid s) (d.pairGrid e)
  refine ⟨(regs X A).tensorGrid (r.pairGrid s) (d.pairGrid e), ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · exact ((r.realizes_fst s).mapGrid (regs X A).leftHom).fst h
  · exact ((r.realizes_snd s).mapGrid (regs X A).leftHom).fst h
  · exact ((d.realizes_fst e).mapGrid (regs X A).rightHom).snd h
  · exact ((d.realizes_snd e).mapGrid (regs X A).rightHom).snd h

theorem Bare.pairLaw_play (hr : X.Bare r) (d : S.Flag A) :
    r.pairLaw (X.play d) = r.law.prod d.law := by
  obtain ⟨G, hg, u, v⟩ := hr.grid11 d
  rw [u.pairLaw v, hg]
  exact Measure.map_id

theorem Bare.depth_sup (hr : X.Bare r) (d e : S.Flag A) :
    X.depth r (d ⊔ e) = X.depth r d ⊔ X.depth r e := by
  rcases hr with ⟨r, rfl⟩
  exact congrArg (fun x => Score.ge x 0) ((regs X A).tensor_sup_right r d e)

theorem Bare.depth_inf (hr : X.Bare r) (d e : S.Flag A) :
    X.depth r (d ⊓ e) = X.depth r d ⊓ X.depth r e := by
  rcases hr with ⟨r, rfl⟩
  exact congrArg (fun x => Score.ge x 0) ((regs X A).tensor_inf_right r d e)

theorem Bare.depth_mono (hr : X.Bare r) : Monotone (X.depth r) :=
  fun d e h => sup_eq_right.mp ((hr.depth_sup d e).symm.trans (by rw [sup_eq_right.mpr h]))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Screen
