module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma.Pulse

/-!
# Tracking the diagonal at literally constant tags
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma

open Tori LatticeModifications.Escape Bands _root_.OAI.NumberTheory.Langlands.Witt Tags.String
open Gauge (Congr)
open Finset

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : l.Rig} (c : a.Chroma)

def strike (p : Nat.Primes) {n : ℕ} {E : Type} (m : Cochar n E) :
    (WR p)ˣ →* Gauge n E (WR p) where
  toFun u := dg (powv u m)
  map_one' := by
    have e : powv (1 : (WR p)ˣ) m = 1 := funext₂ fun _ _ => one_zpow _
    rw [e,map_one]
  map_mul' u v := by
    have e : powv (u*v) m = powv u m * powv v m :=
      funext₂ fun _ _ => mul_zpow ..
    rw [e,map_mul]

lemma strike_neg {n E} (m : Cochar n E) (u) :
    strike p (-m) u = strike p m u⁻¹ := by
  rw [map_inv]
  change dg (powv u (-m)) = (dg (powv u m))⁻¹
  rw [powv_neg,map_inv]

abbrev drum : Tags a.profile (WI p) (WR p) := a.tags c.z

def hammerhead (d : Bool) : WI p := if d then p.val else c.β.α
def beat (d : Bool) : (WR p)ˣ := if d then pu else c.β.z

lemma beat_val (d) : (c.beat d).val = embed p (c.hammerhead d) := by
  cases d
  · exact c.β.z_val
  · exact pu_val.trans (map_natCast (embed p) p.val).symm

lemma base_main (d) (r : Cog S d) :
    c.base (.inl ⟨d,r⟩) = c.hammerhead d := rfl

lemma tags_beat (d r) (e : a.block r = d) :
    c.drum.z (.inl r) = c.beat d := by
  apply Units.ext
  rw [Tags.z_val,beat_val]
  change embed p ((a.cue c.z).tag (.inl (a.arr.legEquiv r))).α = _
  unfold block at e
  rw [c.lit.leg,e]
  cases d <;> rfl

lemma prefix_eq (d v) :
    a.pr c.drum.z d v = strike p (a.weight d v) (c.beat d) :=
  a.pr_const _ (c.tags_beat d) _

lemma final_eq (d) :
    a.pr c.drum.z d (a.hi d) = strike p (a.mu d) (c.beat d) :=
  a.bd_const _ (c.tags_beat d)

lemma strikeF (d u) :
    c.drum.F (strike p (a.mu d) u) = strike p (a.mu d) (FF u) := by
  change Gauge.shiftMap l.perm Frame.frob.toRingHom (dg (powv u (a.mu d))) = _
  rw [vfrob_dg,vfrob_powv,mu_shift]
  rfl

lemma beta_near :
    c.β.α - p.val ∈ iDep p (interval p) := by
  rw [c.βeq, sub_right_comm, sub_self, zero_sub]
  exact neg_mem c.tone_mem

lemma z_near :
    TagSynch (interval p) c.z (fun _ => Tag.residual ..) := by
  intro i
  change ((a.cue c.z).tag i).α - p.val ∈ iDep p (interval p)
  rcases i with r|j
  · rw [c.lit.leg]
    split
    · simp
    · exact c.beta_near
  · rw [c.lit.aux]; exact c.beta_near


abbrev station := a.cmEnd c.z

lemma station_end (d) :
    c.station d = a.enter c.drum c.station d * strike p (a.mu d) (c.beat d) := by
  have e := (a.cm_plays c.z 1).eqn d
  rw [Dress.line,run_zero] at e
  simpa only [c.final_eq,Pi.one_apply,map_one,mul_one] using e

lemma station_last :
    c.station false =
      c.drum.F (c.station false) * strike p (a.mu true) (c.β.z / pu)⁻¹ := by
  calc
    _ = c.station true * strike p (a.mu false) c.β.z := c.station_end false
    _ = _ := by
      have hm : a.mu false = -a.mu true := a.mu_not true
      rw [hm,strike_neg,c.station_end true, mul_assoc, ← map_mul,
        inv_div, div_eq_mul_inv]; rfl

lemma loud : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt

lemma station_pulse (k : ℕ) :
    Congr (dep p ((p.val : ℝ) ^ (k+1) * interval p))
      (c.drum.F (c.station false))
      (strike p (a.mu true) (c.pulse k)⁻¹) := by
  induction k with
  | zero =>
    rw [pulse_zero,inv_one,map_one,pow_one]
    have e := (a.depthOK c.z).F_congr (interval_pos p) (a.cmEnd_congr c.z c.z_near)
    rwa [map_one] at e
  | succ k ih =>
    rw [pow_succ',mul_assoc,pulse_succ, ← map_mul,
      ← map_inv, ← c.strikeF]
    apply (a.depthOK c.z).F_congr
      (mul_pos (pow_pos (zero_lt_one.trans loud) _) (interval_pos p))
    rw [c.station_last,mul_inv, map_mul]
    exact ih.mul (.refl ..)


def keyFrame (k : ℕ) (d : Bool) := strike p (a.mu d) (c.keyUnit k d)⁻¹

lemma key_low (k) :
    c.keyFrame k false = c.keyFrame k true * strike p (a.mu true) pu := by
  have hm : a.mu false = -a.mu true := a.mu_not true
  unfold keyFrame
  rw [hm,strike_neg, inv_inv, ← map_mul,mul_comm]
  change strike p _ (pu / c.pulse k) = _
  rw [div_eq_mul_inv]; rfl

lemma key_entry {t : ℝ} (ht : 0 < t) {k : ℕ} (hk : ready p t k)
    (N) (w) (d : Bool) (h : ∀ i, w i ∈ safe p t)
    (he : (a.run N w).P (!d) = 1) :
    Congr (dep p t) (a.enter c.drum (a.tip c.z N w) d) (c.keyFrame k d) := by
  have hs := safe_pos p ht
  have hsft : a.Soft w := ⟨_,hs,h⟩
  have hw : a.KeysAgree (fun _ => t / p.val) w 0 := by
    intro i; simpa using h i
  have hy := hw.tip (a.rhythm_const hs) (z:=c.z) (.refl ..) hsft N false
  rw [tip_zero] at hy
  have hp : (0:ℝ) < p.val := zero_lt_one.trans loud
  have e : Congr (dep p t)
      (a.enter c.drum (a.tip c.z N w) true) (c.keyFrame k true) := by
    have f := (a.depthOK c.z).F_congr hs hy
    rw [mul_div_cancel₀ _ hp.ne'] at f
    exact f.trans ((c.station_pulse k).mono (Tags.depth_antitone hk))
  cases d
  · rw [c.key_low]
    change (a.run N w).P true = 1 at he
    change Congr _ (a.tip c.z N w true) _
    rw [(hsft.isSeed c.z N).eqn true,run_Q,map_one,mul_one,Dress.line,
      he,map_one,mul_one,c.final_eq]
    exact e.mul (.refl ..)
  · exact e

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Chroma
