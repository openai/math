module

public import OAI.NumberTheory.ShaFiniteness.Cross.Path

/-!
# Slot and digit images of sections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Cross.Run
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function

variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    {S : FS D} {p q : Nat.Primes} {R : S.Dose p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)

def piece (Z : S.tape.Cut) (j) :=
  (r.includeMap j).comap (S.tape.sec R.hist Z (r.time j))

theorem map_piece (Z j) :
    (r.includeMap j).map (r.piece Z j) = S.tape.sec R.hist Z (r.time j) := by
  rw [piece, Hom.map_comap, r.range, inf_eq_right.mpr]
  exact S.tape.sec_le_sol ..

theorem len_piece (Z j) : len (r.piece Z j) = len (S.tape.sec R.hist Z (r.time j)) := by
  rw [← r.map_piece, Hom.len_map_of_injective]
  exact (r.X _).incl_injective

theorem ev_piece (Z j) :
    (r.path.ev j).map (r.piece Z j) = (S.ev s _).map (S.tape.sec R.hist Z (r.time j)) := by
  rw [← r.map_piece, ← Hom.comp_map]
  rfl

theorem ev_piece_le {Z} (h : S.Fine Z) (j) :
    (r.path.ev j).map (r.piece Z j) ≤ S.view s Z := by
  rw [r.ev_piece]
  exact ((S.ev s _).map_mono (S.tape.sec_le_sat ..)).trans (r.facts.ev_le h _)

theorem digit_piece (Z) (i : Fin r.grid.n) :
    (r.path.digit i).map (r.piece Z i.castSucc) =
      (S.tape.digit q d _).map (S.tape.sec R.hist Z (r.time i.castSucc)) := by
  rw [← r.map_piece, ← Hom.comp_map]
  rfl

theorem digit_piece_le {Z} (h : S.tape.Small Z) (i : Fin r.grid.n) :
    (r.path.digit i).map (r.piece Z i.castSucc) ≤ S.tape.read q d Z := by
  rw [r.digit_piece]
  exact ((S.tape.digit _ _ _).map_mono (S.tape.sec_le_sat ..)).trans
    (S.tape.digit_sat_le_read q d _ h)

theorem comap_piece (Z) (i : Fin r.grid.n) :
    (r.path.insert i).comap (r.piece Z i.castSucc) = r.piece Z i.succ := by
  change (r.insertMap i).comap _ = _
  rw [piece, piece, ← Hom.comp_comap, r.incl_insert, Hom.comp_comap, block,
    S.tape.comap_sec_block r.away r.pos.le (r.step_eq i).le]

theorem piece_hn (j) :
    r.piece (S.tape.hn R.hist (r.time j)) j = ⊤ := by
  rw [piece, (S.tape.opt_hn _ _).sec_eq le_rfl]
  apply top_unique
  rw [← Hom.gc, Hom.map_top, r.range]

end OAI.NumberTheory.ShaFiniteness.Cross.Run
