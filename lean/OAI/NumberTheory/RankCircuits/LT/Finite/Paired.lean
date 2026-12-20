module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Brass
public import OAI.NumberTheory.RankCircuits.LT.Finite.OrbMatch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Flight
open GL2 Amp

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L) {p : Nat.Primes} (good : Good L p)
    {v : Spot K (some p)} {w : Spot L (some p)}
    (h : w.under t.i = v) (hs : ¬ t.Split v)

lemma inert_ratchet : w.Ratchet (t.localJob h hs) t.d :=
  ⟨t.prime.pos,fun _ => Spot.map_norm ..,t.localJob_d h hs⟩

include good h hs

lemma match_dye : w.dye (t.localJob h hs) t.d =
    (v.dye (RingHom.id _) 1).push (Spot.map t.i h) := by
  have z := congrArg (Amp.push Prod.snd) (t.orb good h hs)
  rw [push_push _ (by fun_prop) continuous_snd,
    push_push _ (by fun_prop) continuous_snd] at z
  simp only [Spot.dye, stamp_one]
  rw [z, push_push _ (by fun_prop) (by fun_prop)]
  simp only [traceDet_map, Prod.map_snd]

lemma match_sprint (m k : ℕ) (hm : 0 < m) :
    t.Matches (w.liftSprint m k) (v.liftSprint (t.d*m) (t.d*k)) := by
  apply t.matches_nonsplit h hs
  let f := Spot.map t.i h
  have c : Continuous f := by unfold f; fun_prop
  simp only [traceDet_map]
  rw [(t.inert_ratchet h hs).sprint_stamp m k hm, t.match_dye good h hs,
      prod_push _ _ c c, push_push _ (by fun_prop) (by fun_prop),
      ← push_push _ continuous_traceDet (c.prodMap c),
      v.sprint_plain _ _ (Nat.mul_pos t.prime.pos hm), push_push _ (by fun_prop) (c.prodMap c)]
  congr 1
  ext <;> simp [Spot.brass]

lemma match_CI (n : ℕ) (hn : 0 < n) : t.Matches (w.CI 1 n) (v.CI t.d n) := by
  have e : w.size = v.size ^ t.d := by
    rw [Spot.size, Spot.size, t.deg h, stretch, ite_eq_right hs, pow_mul]
  have r : w.rootQ = v.rootQ ^ t.d := by
    rw [Spot.rootQ, Spot.rootQ, e, Nat.cast_pow, ← Complex.ofReal_pow]
    congr 1
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), pow_right_comm, Real.sq_sqrt (by positivity)]
  rw [Spot.CI_lift, Spot.CI_lift, one_mul, one_mul, pow_one, r, e, Nat.cast_pow,
    ← inv_pow, ← pow_mul, ← pow_mul]
  exact Matches.sub
    (Matches.smul _ (by simpa using t.match_sprint good h hs (n+2) 0 (by omega)))
    (Matches.smul _ (by simpa using t.match_sprint good h hs n 1 hn))

end Flight

end OAI.NumberTheory.RankCircuits.LT
