module

public import OAI.NumberTheory.RankCircuits.LT.Base.Rift

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
namespace Flight

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable (t : Flight K L) {p : Nat.Primes} {v : Spot K (some p)} {w : Spot L (some p)}

lemma map_P_nonsplit (h : w.under t.i = v) (ns : ¬ t.Split v) :
    Ade.mapU t.i v.P = w.P := by
  refine Units.ext (Ade.ext fun r => ?_)
  change Ade.map t.i (Ade.post _ (v.post v.pi)) r = Ade.post _ (w.post w.pi) r
  simp only [Spot.coe_pi]
  rw [Ade.map_apply]
  by_cases e : r = some p
  · subst r; simpa using t.nonsplit_map_post h ns p.val
  simp [Ade.post_apply_of_ne e]

lemma pair_under {r : Row} (two : t.d = 2) {w w' : Spot L r}
    (e : w.under t.i = w'.under t.i) :
    w' = w ∨ w' = w.under t.job := by
  obtain ⟨j,hj,rfl⟩ := t.under_trans e
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl <;> simp

lemma map_P_split (two : t.d = 2) (h : w.under t.i = v) (s : t.Split v) :
    Ade.mapU t.i v.P = w.P * (w.under t.job).P := by
  refine Units.ext (Ade.ext fun r => ?_)
  change Ade.map t.i (Ade.post _ (v.post v.pi)) r =
    (Ade.post _ (w.post w.pi) * Ade.post _ ((w.under t.job).post (w.under t.job).pi)) r
  simp only [Spot.coe_pi]
  rw [Ade.map_apply, Ade.mul_apply]
  by_cases e : r = some p
  swap; · simp [Ade.post_apply_of_ne e]
  subst r; simp only [Ade.post_apply]
  refine B.ext_spot fun w' => ?_
  rw [map_mul]
  have ne := (t.split_iff h).mp s
  by_cases h' : w'.under t.i = v
  · rw [← Spot.map_read _ h', Spot.read_post,map_natCast]
    rcases t.pair_under two (h.trans h'.symm) with eq|eq
    · rw [eq,Spot.read_post, Spot.read_post_of_ne ne.symm,mul_one]
    · rw [eq,Spot.read_post, Spot.read_post_of_ne ne,one_mul]
  rw [← Spot.map_read _ rfl,Spot.read_post_of_ne h',map_one]
  rw [Spot.read_post_of_ne (show w' ≠ w from by rintro rfl; contradiction)]
  rw [Spot.read_post_of_ne (show w' ≠ w.under t.job by
    rintro rfl; exact h' ((t.under_job_i _).trans h)),one_mul]

end Flight
end OAI.NumberTheory.RankCircuits.LT
