module

public import OAI.NumberTheory.ShaFiniteness.Cross.Run
public import OAI.NumberTheory.ShaFiniteness.Cross.Sweep

/-!
# A sweep through the mesh of times
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Cross.Run
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function

variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    {S : FS D} {p q : Nat.Primes} {R : S.Dose p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)

variable (i : Fin r.grid.n)

abbrev block : (S.V (r.time i.succ)).obj ⟶ₒ (S.V (r.time i.castSucc)).obj :=
  S.send (D.pow q d) _ _

def insertMap : (r.B i.succ).obj ⟶ₒ (r.B i.castSucc).obj :=
  (r.block i).subMap _ _ ((S.tape.module_sol R.hist).pow q r.pos.le (r.step_eq i).le)

def digit : (r.B i.castSucc).obj ⟶ₒ (S.V d).obj :=
  (S.tape.digit q d _).comp (r.includeMap i.castSucc)

theorem incl_insert :
    (r.includeMap i.castSucc).comp (r.insertMap i) =
      (r.block i).comp (r.includeMap i.succ) := rfl

theorem inj_insert : Injective (r.insertMap i) :=
  fun _ _ h => (r.X _).incl_injective
    (S.send_pow_inj q r.pos.le (r.step_eq i).le (congrArg (r.includeMap i.castSucc) h))

theorem range (j) : (r.includeMap j).range = r.X j := (r.X j).range_incl

theorem ker_digit : (r.digit i).ker = (r.insertMap i).range := by
  have inj : Injective (r.includeMap i.castSucc) := (r.X _).incl_injective
  apply Hom.map_injective inj
  change (r.includeMap i.castSucc).map
    ((r.includeMap i.castSucc).comap (S.tape.digit q d (r.time i.castSucc)).ker) = _
  rw [Hom.map_comap, r.range, ← Hom.map_top (r.insertMap i), ← Hom.comp_map,
    r.incl_insert, Hom.comp_map, Hom.map_top, r.range]
  exact S.tape.ker_digit_sol r.away r.pos.le (r.step_eq i)

def path : Sweep (R.can s s.val.width).face (S.V d) r.B where
  ev := r.ev
  digit := r.digit
  insert := r.insertMap
  inj := r.inj_insert
  ker := r.ker_digit
  start := r.vol_last
  coat j := (R.can s (r.time j)).coat
  neutral j := (S.neutral _).sub (S.tape.neutral_sol R.hist _)
  neutral_target := S.neutral d
  integral_ev j := r.facts.eval _
  integral_insert i := by
    have h : (S.V _).Integral (S.V _) (r.block i) :=
      S.send_integral (D.good_pow q r.pos.le) (D.wc_pow _ r.pos.le (r.step_eq i).le)
    exact h.subMap _ _ _ _ _
  integral_digit i := by
    have h : (S.V _).Integral (S.V d) (S.tape.digit q d (r.time i.castSucc)) :=
      S.tape.digit_integral ..
    exact h.comp ((S.V _).integral_incl ..)

end OAI.NumberTheory.ShaFiniteness.Cross.Run
