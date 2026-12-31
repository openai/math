module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Flight
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll
import OAI.NumberTheory.Langlands.LatticeModifications.Mist

/-! Deploying reachability; braid continuity. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake

open Tags.String

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {q r : l.Quake} {s t : Bool} {c : ℝ}

lemma Complete.braided (hc : q.Complete) (h : q.Toll c) (s t) :
    Strand c (hc.through s t) := by
  rcases h.2 with g|x
  · have : hc.through s t = (same_of g s t).equiv := Equiv.ext fun x => by
      obtain ⟨y,rfl,r⟩ := hc.pairing s t x
      rw [← r]
      exact (ordinary_pair g y s t).unique ((same_of g s t).ident_equiv _)
    rw [this]
    exact .same _
  · exact .cross x hc s t

lemma Open.flight (h : q.Open) (s t) : Flight q s q t := by
  obtain ⟨c,d,_,_,tol⟩ := h.local_toll
  refine ⟨0,(turned_zero _).symm,c,1,d,fun z ez => ?_⟩
  rw [turned_zero]
  have u := tol (q.retune z) rfl ez
  exact ⟨_, (u.complete.braided u s t).braid, u.complete.shuttle ..⟩

lemma Reaches.flight (h : Reaches q s r t) : Flight q s r t := by
  induction h with
  | same h => exact h.flight
  | switch h => exact h.flight ..
  | rotate h => exact h.flight
  | symm _ i => exact i.symm
  | trans _ _ i j => exact i.trans j

/-- Required depth of agreement to ensure target depth d. -/
def air (p : Nat.Primes) (c : ℝ) : ℕ → ℝ → ℝ
  | 0, d => d
  | n+1, d => max (p * air p c n d) (air p c n d + max 0 c)

lemma air_nonneg (p : Nat.Primes) (c : ℝ) (n : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ air p c n d := by
  induction n with
  | zero => simpa only [air]
  | succ n ih => rw [air]; exact (add_nonneg ih (le_max_left 0 c)).trans (le_max_right ..)

variable {e : q.String s ≃ r.String t} {d : ℝ} {a b : q.String s} {n : ℕ}

lemma air_le (hd : max 0 c ≤ d) : air p c n d ≤ p^n*d := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast p.2.two_le
  have nd := (le_max_left ..).trans hd
  induction n with
  | zero => simp [air]
  | succ n ih =>
    have h := le_mul_of_one_le_left nd (one_le_pow₀ (n:=n) (one_le_two.trans hp))
    rw [air,pow_succ',mul_assoc]
    exact max_le (mul_le_mul_of_nonneg_left ih (by positivity))
      ((add_le_add ih (hd.trans h)).trans ((two_mul _).symm.le.trans
        (mul_le_mul_of_nonneg_right hp (nd.trans h))))

lemma Strand.synch (h : Strand c e) (hd : 0 ≤ d)
    (x : Synch (max (p*d) (d+max 0 c)) a b) :
    Synch d (e a) (e b) := by
  have u : Synch d a b := x.mono
    ((le_add_of_nonneg_right (le_max_left 0 c)).trans (le_max_right ..))
  cases h with
  | same h => exact h.synch u
  | forward h => exact h.synch hd u
  | backward h => exact h.synch_symm hd (x.mono (le_max_left ..))
  | cross h hc =>
    have tol : q.Toll (max 0 c) := ⟨le_max_left ..,.inr (h.mono (le_max_right ..))⟩
    obtain ⟨i,rfl,eq⟩ := hc.pairing s t a
    obtain ⟨j,rfl,eq'⟩ := hc.pairing s t b
    rw [← eq,← eq']
    exact tol.synch_same i j s t (x.mono (le_max_right ..))

lemma Braid.synch (h : Braid c n e) (hd : 0 ≤ d)
    (x : Synch (air p c n d) a b) : Synch d (e a) (e b) := by
  induction h with
  | nil => rw [air] at x; exact x
  | cons h _ ih => rw [air] at x; exact ih (h.synch (air_nonneg _ _ _ hd) x)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake
