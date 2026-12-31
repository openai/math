module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Above

/-!
# Serial orbit coordinates; two-block stations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Function

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p)

def lap (e : S.Emb) : ℕ := minimalPeriod l.perm e

lemma lap_pos (e) : 0 < l.lap e := by
  rw [lap, l.perm_period, ← l.above_card]
  have : Nonempty {d // l.above d = l.above e} := ⟨⟨e, rfl⟩⟩
  exact Nat.card_pos

lemma lap_le (e) : l.lap e ≤ Nat.card S.Emb := by
  let := Fintype.ofFinite S.Emb
  rw [Nat.card_eq_fintype_card]
  exact minimalPeriod_le_card

lemma lap_iter (e) : l.perm^[l.lap e] e = e := iterate_minimalPeriod

lemma lap_eq {e d} (h : l.above e = l.above d) : l.lap e = l.lap d := by
  simp only [lap, l.perm_period, h]

-- Distinctive name as the basic lemma might occur elsewhere.
lemma above_perm_lap (e) : l.above (l.perm e) = l.above e :=
  (l.above_eq_iff.mpr ⟨1, by simp⟩).symm

lemma bearing_ex (e d : S.Emb) :
    ∃ i, i < l.lap e ∧ (l.above e = l.above d → l.perm^[i] e = d) := by
  by_cases h : l.above e = l.above d
  · have hm : l.perm.SameCycle e d := l.above_eq_iff.mp h
    obtain ⟨i, hi⟩ := hm.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow] at hi
    exact ⟨_, Nat.mod_lt i (l.lap_pos e), fun _ => iterate_mod_minimalPeriod_eq.trans hi⟩
  · exact ⟨0, l.lap_pos e, fun w => (h w).elim⟩

/-- σ^{bearing e d} e = d in one orbit. -/
def bearing (e d : S.Emb) : ℕ := (bearing_ex l e d).choose

lemma bearing_lt (e d) : l.bearing e d < l.lap e := (bearing_ex l e d).choose_spec.1

lemma bearing_iter {e d} (h : l.above e = l.above d) :
    l.perm^[l.bearing e d] e = d :=
  (bearing_ex l e d).choose_spec.2 h

lemma bearing_eq {e d} (h : l.above e = l.above d) {j}
    (lt : j < l.lap e) (it : l.perm^[j] e = d) : l.bearing e d = j :=
  (iterate_eq_iterate_iff_of_lt_minimalPeriod (l.bearing_lt _ _) lt).mp
    ((l.bearing_iter h).trans it.symm)

lemma bearing_self (e) : l.bearing e e = 0 := l.bearing_eq rfl (l.lap_pos _) rfl

lemma bearing_inj {e d c} (h : l.above e = l.above d) (k : l.above e = l.above c)
    (eq : l.bearing e d = l.bearing e c) : d = c :=
  (l.bearing_iter h).symm.trans (eq ▸ l.bearing_iter k)

lemma bearing_succ {e d} (h : l.above e = l.above d) (ne : l.perm d ≠ e) :
    l.bearing e (l.perm d) = l.bearing e d + 1 := by
  have hit : l.perm^[l.bearing e d + 1] e = l.perm d := by
    rw [iterate_succ_apply', l.bearing_iter h]
  apply l.bearing_eq (h.trans (l.above_perm_lap _).symm) _ hit
  refine lt_of_le_of_ne (l.bearing_lt e d) fun he => ne ?_
  rw [← hit, he]
  exact l.lap_iter e

lemma bearing_lap (e) :
    l.bearing e (l.perm.symm e) + 1 = l.lap e := by
  have h : l.above e = l.above (l.perm.symm e) := by simpa using l.above_perm_lap (l.perm.symm e)
  by_contra ne
  have lt : l.bearing e (l.perm.symm e) + 1 < l.lap e :=
    lt_of_le_of_ne (l.bearing_lt ..) ne
  have eq := l.bearing_eq rfl lt (by rw [iterate_succ_apply', l.bearing_iter h]; simp)
  rw [l.bearing_self] at eq
  omega

@[ext] structure Tack (l : S.Scope p) where
  e : S.Emb
  i : Bool

namespace Tack

variable {l}

def aft (r : l.Tack) : l.Tack :=
  if r.i then ⟨l.perm.symm r.e, false⟩ else ⟨r.e, true⟩

lemma aft_i (r : l.Tack) : r.aft.i = !r.i := by
  rcases r with ⟨_, _|_⟩ <;> rfl

lemma aft_ne (r : l.Tack) : r.aft ≠ r := by
  intro eq
  have := r.aft_i
  simp [eq] at this

lemma aft_above (r : l.Tack) : l.above r.aft.e = l.above r.e := by
  rcases r with ⟨e, _|_⟩
  · rfl
  · simpa [aft] using (l.above_perm_lap (l.perm.symm e)).symm

def twist (r : l.Tack) : ℕ := if r.i then 1 else 0

open Classical in
/-- Number of twists from k to r, not counting twist entering k (same orbit). -/
def hops (k r : l.Tack) : ℕ :=
  if k.i = false ∧ r = k.aft then l.lap k.e else l.bearing k.e r.e

lemma hops_self (k : l.Tack) : k.hops k = 0 := by
  simp [hops, k.aft_ne.symm, l.bearing_self]

lemma hops_lap (k : l.Tack) : k.hops k.aft + k.twist = l.lap k.e := by
  rcases k with ⟨e, _|_⟩
  · simp [hops, twist]
  · simp [hops, twist, aft, l.bearing_lap]

lemma hops_lt (k r : l.Tack) (h : k.i = false → r ≠ k.aft) :
    k.hops r < l.lap k.e := by
  rw [hops, ite_eq_right (fun e => h e.1 e.2)]
  exact l.bearing_lt ..

lemma hops_add {k r : l.Tack} (he : l.above k.e = l.above r.e) (ne : r ≠ k) :
    k.hops r.aft + r.twist = k.hops r := by
  have h₀ : k.hops r.aft = l.bearing k.e r.aft.e := by
    rw [hops, ite_eq_right]
    rintro ⟨_, e⟩
    exact ne (by
      rcases k with ⟨_, _|_⟩ <;> rcases r with ⟨_, _|_⟩ <;> simp_all [aft])
  rw [h₀, hops]
  split
  · rename_i h
    rcases h with ⟨i, rfl⟩
    simp [aft, i, twist, l.bearing_lap]
  · rename_i h
    rcases r with ⟨d, _|_⟩
    · rfl
    have hn : d ≠ k.e := by
      intro e; subst d
      rcases k with ⟨_, _|_⟩
      · exact h ⟨rfl, rfl⟩
      · exact ne rfl
    have eq : l.above d = l.above (l.perm.symm d) := by
      simpa using l.above_perm_lap (l.perm.symm d)
    simpa [twist, aft] using (l.bearing_succ (he.trans eq) (by simpa)).symm

end Tack

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
