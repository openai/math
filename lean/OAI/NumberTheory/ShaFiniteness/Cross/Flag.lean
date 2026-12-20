module

public import OAI.NumberTheory.ShaFiniteness.Cross.Section

/-!
# The propagated flag

For the time gap `t → t+d` we enlarge the mask by the reference price cut
at **score** `μ-t` and project sections satisfying this mask, at time
`t+d`, to the digit. This gives the propagated cut at **score** `-t`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Cross.Run
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits Stage Stage.Obj Function

variable {D : Script} [TapeTheory] [FlagTheory.{1}]
    {S : FS D} {p q : Nat.Primes} {R : S.Dose p} {s : S.menu} {d : ℝ}
    (r : Run R s q d)

def slide (M : (S.slot s).obj.Cut) : r.Time → (S.slot s).obj.Cut :=
  r.mask s.val.width (R.quoteOn s) M

abbrev output (M : (S.slot s).obj.Cut) (i : Fin r.grid.n) : (S.V d).obj.Cut :=
  r.path.output (r.slide M) i

/-- Propagated flag. -/
def flag (M : (S.slot s).obj.Cut) : F (S.V d).obj.Cut :=
  r.grid.flag (r.output M)

variable (M : (S.slot s).obj.Cut)

theorem anti_slide : Antitone (r.slide M) :=
  r.mask_anti _ _ _

theorem le_slide (j) : M ≤ r.slide M j := le_sup_left

theorem out (i : Fin r.grid.n) :
    r.path.out i M =
      (S.tape.digit q d _).map (r.X i.castSucc ⊓ (S.ev s _).comap M) := by
  change ((S.tape.digit _ _ _).comp (r.includeMap i.castSucc)).map
    (((S.ev s _).comp (r.includeMap i.castSucc)).comap M) = _
  rw [Hom.comp_map, Hom.comp_comap, Hom.map_comap, r.range]

theorem anti_out : Antitone (fun i => r.path.out i M) := by
  intro i j hij
  have h : r.time j.castSucc ≤ r.time i.castSucc := r.anti hij
  dsimp only
  rw [r.out, r.out, ← S.tape.digit_prefix q d h, Hom.comp_map]
  apply Hom.map_mono
  rw [Hom.gc, Hom.comap_inf, ← Hom.comp_comap, S.ev_send_one _ h, X, X, FS.Dose.cutSec,
    FS.Dose.cutSec, S.tape.prefixClosed_sol R.hist h]

theorem anti_output : Antitone (r.output M) :=
  fun _ j hij => (r.path.out_mono j
    (r.anti_slide M (Fin.succ_le_succ_iff.mpr hij))).trans (r.anti_out _ hij)

theorem data : r.Data (r.flag M) (r.output M) :=
  r.data_flag (r.anti_output M)

theorem simple : Simple (r.flag M) := (r.data M).supports.simple

abbrev Ok : Prop := r.path.Schedule M (r.slide M)

theorem good (h : r.Ok M) (t) : (S.V d).Good (cut (r.flag M) t) := by
  cases t using r.grid.cases with
  | lo k => rw [(r.data M).supports.lo k]; exact (S.V d).good_top
  | hi k => rw [(r.data M).supports.hi k]; exact (S.V d).good_bot
  | gap i a b =>
    rw [(r.data M).supports.gap i a b, (r.data M).cut_eq]
    exact h.good_output i

include r in
theorem tape_rate : rate (F (S.V d).obj.Cut) = d :=
  (rate_F _).trans ((S.V_vol _).trans (max_eq_left r.pos.le))

theorem mean [BasicPriceTheory] (h : r.Ok M) :
    len (r.flag M) = d * (len R.price - (s.val.width - len M)) := by
  rw [(r.data M).len_eq, r.tape_rate]
  have he : ∑ i, len (r.output M i) = (r.B 0).obj.vol - ((S.slot s).obj.vol - len M) :=
    h.sum_len_output
  rw [he, r.vol_zero, S.slot_vol]
  ring

end OAI.NumberTheory.ShaFiniteness.Cross.Run
