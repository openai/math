module
public import OAI.NumberTheory.RankCircuits.Lantern.Rays
public import OAI.NumberTheory.RankCircuits.Lantern.Dub
public import OAI.NumberTheory.EllipticRank.XTR.Lookup.H

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Playbill
open NSA XTR.Lookup Growth ScaleSeq Ramp

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {I : Obj.{0}} (X : Packet E ⟶ᵢ I)

/-- Key stabilizer constraint. -/
@[internal] def Preserves (strong : Hy Bool) (p : HPerm (Packet E)) :=
  Sends p X X ∧ (strong = std true → ∀ x, X (p x) = X x)

/-- A payload permutation with dirty scratch coordinates. -/
abbrev Spool (E : EC.Env) := HPerm (Radio.Dirt ×ᵢ Ear E)

abbrev Program (E : EC.Env) := HPerm (Packet E) ⟶ᵢ Spool E

@[internal] def control (q : Radio.Dirt ⟶ᵢ HPerm (Packet E)) : Spool E :=
  hask (opack fun d => hitEar (q d))

@[internal] def blind (g : Spool E) :=
  ∀ d w, isnd (g (ipair d w)) = w

/-- On the catalog one gate is either blind (addresses can vary freely), or applies
a fixed key-preserving controlled recoding independently of the address. -/
@[internal] def Clip (strong : Hy Bool) (cat : IPred (HPerm (Packet E))) (g : Program E) :=
  (∀ p, p ∈ cat → blind (g p)) ∨
  ∃ q : Radio.Dirt ⟶ᵢ HPerm (Packet E),
    (∀ d, Preserves X strong (q d)) ∧ ∀ p, p ∈ cat → g p = control q

@[internal] def Script (strong : Hy Bool) (cat : IPred (HPerm (Packet E)))
    {n : ℕˢ} (g : HFin n ⟶ᵢ Program E) :=
  (∀ i, Clip X strong cat (g i)) ∧
  ∀ p, p ∈ cat → Preserves X strong p → hproduct g p = hpayload (hitEar p)

theorem compile (strong : Hy Bool) (cat : IPred (HPerm (Packet E)))
    {m n : ℕˢ}
    (a : hcard (ISub cat) ≤ 2^m)
    (s : 2^(m*(m+1)) ∣ hcard Radio.Dirt)
    (x : hcard (Packet E) ≤ 2^n) :
    ∃ g : HFin (hlength m n) ⟶ᵢ Program E, Script X strong cat g := by
  standardize with a s x
  classical
  let p (z : Subtype cat) := if Pres X strong z.1 then z.1 else 1
  obtain ⟨g,h,e⟩ := SceneDub.captioned Rack.hitEar
    (lookup X a s x strong p (by
      intro z; unfold p; split
      · assumption
      · exact ⟨fun _ _ => Iff.rfl,fun _ _ => rfl⟩))
  refine ⟨fun i z => if hz : cat z then g i ⟨z,hz⟩ else 1, fun i => ?_, ?_⟩
  · rcases h i with d | ⟨q,r,t⟩
    · exact Or.inl fun z hz => by simp only [dite_eq_left hz]; exact d _
    · exact Or.inr ⟨q,r,fun z hz => by simp only [dite_eq_left hz]; exact t _⟩
  · rintro z hz r
    have ep : p ⟨z,hz⟩ = z := ite_eq_left r
    simp only [dite_eq_left hz]
    have w := e ⟨z,hz⟩
    rw [ep] at w; exact w

abbrev bits := QN 41000
abbrev duration := hlength bits bits

private lemma card_bound (A : Obj) (h : info A ≤ Q 40000) :
    hcard A ≤ 2^bits := by
  have l : info A ≤ bits * hlog 2 := h.trans (by unfold bits; trop [hlog_two])
  standardize with l
  norm_num at l ⊢
  rw [← Real.log_pow] at l
  rcases Nat.eq_zero_or_pos (Nat.card A) with e|e
  · simp [e]
  exact_mod_cast (Real.log_le_log_iff (by positivity) (by positivity)).mp l

theorem duration_small : (duration : ℝˢ) ≤ Q 50000 := by
  unfold duration hlength bits
  simp only [hnatCast_mul,hnatCast_add]; norm_num; trop

/-- Script for a catalog with small enough information bound. -/
theorem booking (strong : Hy Bool) (cat : IPred (HPerm (Packet E)))
    (size : info (ISub cat) ≤ Q 40000) :
    ∃ g : HFin duration ⟶ᵢ Program E, Script X strong cat g := by
  apply compile _ _ _ (card_bound _ size)
  · have h : (bits : ℝˢ) * (bits + 1) ≤ Radio.dirty := by unfold bits; trop
    rw [Radio.Dirt, fin_card]
    have h' : bits * (bits + 1) ≤ Radio.dirty := by
      standardize with h; exact_mod_cast h
    standardize with h'
    exact pow_dvd_pow _ h'
  exact card_bound _ (by trop [info_packet_bound E])

end OAI.NumberTheory.RankCircuits.Igneous.Playbill
