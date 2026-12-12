module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packet
public import OAI.NumberTheory.Transcendence.Modularity.Residual

/-!
# Testing residual packet occurrences

* `Probe`: one local test, either observing multiplicity of a fixed test-vector
  type (`Test`), or testing for special with a specified mod p sign.
* `Panel`: a family of probes, one per prime; we use families spherical almost
  everywhere.
* `Good` panels are tidy at p. `Hits` tests a packet. `Occurs` asks for a hit in
  weight 2 with given residual system.
* The tame versions ignoring p are called `Tame`, `Tests`, `Fires`.

Applications to local types use automorphic and Galois theory. Here, even the
signed Steinberg probe is *defined* by looking for vectors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity

/-- A local test. -/
inductive Probe (q : Primes)
  | basic (t : Test ℂ (GLq q))
  | st (s : ℤ)

namespace Probe

variable {q : Primes}

/-- Spherical. -/
def sph : Probe q := .basic (.triv ℂ (GLq.co_K q))

/-- Iwahori. -/
def iw : Probe q := .basic (.triv ℂ (GLq.co_I q))

/-- Iwahori character test. -/
def dia (χ ψ : GLq.XT q) : Probe q :=
  .basic (.ofChar (GLq.co_I q) (GLq.dia q χ ψ) (GLq.dia_lc q χ ψ))

/-- Principal congruence level. -/
def prin (m : ℕ) : Probe q := .basic (.triv ℂ (GLq.co_Kp q m))

def Good : Probe q → Prop
  | .basic t => t.H ≤ GLq.K q
  | .st s => s ^ 2 = 1

def Tidy : Probe q → Prop
  | .basic t => t.H ≤ GLq.Kp q 2
  | .st _ => False

def Basic (b : Probe q) : Prop := ∃ t, b = .basic t

/-- Agreement: equal, or rank-one character tests congruent mod p. -/
inductive Agree (p : Primes) : Probe q → Probe q → Prop
  | refl (b) : Agree p b b
  | char {H : Subgroup (GLq q)} {hH : H.IsCO}
      {χ ψ : H →* ℂ} {hc : IsLocallyConstant χ} {hd : IsLocallyConstant ψ}
      (h : ∀ g, Close p (χ g) (ψ g)) :
      Agree p (.basic (.ofChar hH χ hc)) (.basic (.ofChar hH ψ hd))

/-- No spherical vectors, and an Iwahori-fixed eigenvector of W with
eigenvalue reducing to −s. -/
def Special (p : Primes) (π : Rep.{0} ℂ (GLq q)) (s : ℤ) : Prop :=
  π.Fixed (GLq.K q) = ⊥ ∧
    ∃ z : ℂ, Close p z s ∧
      ∃ v ∈ π.Fixed (GLq.I q), v ≠ 0 ∧ π.ρ (GLq.W q) v = -z • v

open Classical in
def mult (b : Probe q) (p : Primes) (π : Rep.{0} ℂ (GLq q)) : ℕ :=
  match b with
  | .basic t => t.mult π
  | .st s => if Special p π s then 1 else 0

def Hits (b : Probe q) (p : Primes) (e : Entry) : Prop :=
  0 < b.mult p (e.loc q)

end Probe

/-- Family of probes, one per prime. -/
def Panel := (q : Primes) → Probe q

namespace Panel

variable (P : Panel)

def set (q : Primes) (b : Probe q) : Panel :=
  Function.update P q b

@[simp] theorem set_self (q : Primes) (b : Probe q) :
    P.set q b q = b :=
  Function.update_self _ _ _

theorem set_ne {q r : Primes} (h : r ≠ q) (b : Probe q) :
    P.set q b r = P r :=
  Function.update_of_ne h _ _

@[ext] theorem ext {P P' : Panel} (h : ∀ q, P q = P' q) : P = P' :=
  funext h

def Basic : Prop := ∀ q, (P q).Basic

def Supported (S : Set Primes) : Prop := ∀ q, q ∉ S → P q = .sph

/-- Conditions at tame places only (no restriction at p). -/
structure Tame (p : Primes) : Prop where
  ae : ∀ᶠ q in cofinite, P q = .sph
  good (q) : q ≠ p → (P q).Good

structure Good (p : Primes) : Prop where
  ae : ∀ᶠ q in cofinite, P q = .sph
  probe (q) : (P q).Good
  tidy : (P p).Tidy

/-- Agreement at all places. -/
def Agree (p : Primes) (P' : Panel) : Prop :=
  ∀ q, Probe.Agree p (P q) (P' q)

def mult (p : Primes) (e : Entry) : ℕ :=
  ∏ᶠ q, (P q).mult p (e.loc q)

def Hits (p : Primes) (e : Entry) : Prop :=
  ∀ q, (P q).Hits p e

def Tests (p : Primes) (e : Entry) : Prop :=
  ∀ q, q ≠ p → (P q).Hits p e

variable {p : Primes} (ρ : Res p)

/-- Residual occurrence in weight 2 (twist 0). -/
def Occurs : Prop :=
  ∃ f : NF 0, Entry.Residual ⟨0,0,f⟩ ρ ∧ P.Hits p ⟨0,0,f⟩

/-- Like Occurs, but ignoring the test at p. -/
def Fires : Prop :=
  ∃ f : NF 0, Entry.Residual ⟨0,0,f⟩ ρ ∧ P.Tests p ⟨0,0,f⟩

/-- Packet set for weights (m,i) ∈ w. -/
def systems (w : Finset (ℕ × ℕ)) : Set Entry :=
  {e | (e.m, e.i) ∈ w ∧ e.Residual ρ ∧ P.Hits p e}

@[simp] theorem mem_systems {e : Entry} {w : Finset (ℕ × ℕ)} :
    e ∈ P.systems ρ w ↔ (e.m, e.i) ∈ w ∧ e.Residual ρ ∧ P.Hits p e :=
  Iff.rfl

end Panel

namespace Probe

variable {p q : Primes}

theorem Tidy.good {b : Probe q} (h : b.Tidy) : b.Good := by
  cases b
  · exact le_trans h (GLq.Kp_le q 2)
  · exact False.elim h

theorem Tidy.basic {b : Probe q} (h : b.Tidy) : b.Basic := by
  cases b
  · exact ⟨_, rfl⟩
  · exact False.elim h

@[simp] theorem basic_good (t : Test ℂ (GLq q)) :
    (basic t).Good ↔ t.H ≤ GLq.K q := Iff.rfl

@[simp] theorem st_good (s : ℤ) :
    (st (q := q) s).Good ↔ s ^ 2 = 1 := Iff.rfl

@[simp] theorem basic_basic (t : Test ℂ (GLq q)) : (basic t).Basic :=
  ⟨_, rfl⟩

@[simp] theorem sph_good : (sph (q := q)).Good :=
  le_rfl

@[simp] theorem iw_good : (iw (q := q)).Good :=
  GLq.K0_le q 1

@[simp] theorem dia_good (χ ψ : GLq.XT q) : (dia χ ψ).Good :=
  GLq.K0_le q 1

@[simp] theorem prin_good (m : ℕ) : (prin (q := q) m).Good :=
  GLq.Kp_le q m

theorem prin_tidy {m : ℕ} (hm : 2 ≤ m) : (prin (q := q) m).Tidy :=
  GLq.Kp_anti q hm

@[simp] theorem sph_basic : (sph (q := q)).Basic := ⟨_, rfl⟩

@[simp] theorem iw_basic : (iw (q := q)).Basic := ⟨_, rfl⟩

@[simp] theorem dia_basic (χ ψ : GLq.XT q) : (dia χ ψ).Basic := ⟨_, rfl⟩

@[simp] theorem prin_basic (m : ℕ) : (prin (q := q) m).Basic := ⟨_, rfl⟩

theorem basic_mult (t : Test ℂ (GLq q)) (π : Rep.{0} ℂ (GLq q)) :
    (basic t).mult p π = t.mult π := rfl

theorem basic_hits (t : Test ℂ (GLq q)) (e : Entry) :
    (basic t).Hits p e ↔ 0 < t.mult (e.loc q) := Iff.rfl

theorem st_hits (s : ℤ) (e : Entry) :
    (st (q := q) s).Hits p e ↔ Special p (e.loc q) s := by
  classical
  by_cases h : Special p (e.loc q) s <;> simp [Hits, mult, h]

@[simp] theorem dia_one_one : dia (q := q) 1 1 = iw := by
  unfold dia iw Test.triv
  have e : GLq.dia q (1 : GLq.XT q) 1 = 1 := by
    ext
    simp [GLq.dia_apply]
  congr

theorem Agree.good_iff {b c : Probe q} (h : Agree p b c) :
    b.Good ↔ c.Good := by
  cases h <;> exact Iff.rfl

theorem Agree.tidy_iff {b c : Probe q} (h : Agree p b c) :
    b.Tidy ↔ c.Tidy := by
  cases h <;> exact Iff.rfl

end Probe

namespace Panel

variable {p q : Primes} {ρ : Res p} {P : Panel} {e : Entry}

@[simp] theorem set_same (P : Panel) (q : Primes) : P.set q (P q) = P :=
  Function.update_eq_self _ _

@[simp] theorem set_set (b c : Probe q) : (P.set q b).set q c = P.set q c :=
  Function.update_idem ..

theorem set_comm {r : Primes} (h : q ≠ r) (b : Probe q) (c : Probe r) :
    (P.set q b).set r c = (P.set r c).set q b :=
  Function.update_comm h ..

theorem Basic.set (h : P.Basic) {b : Probe q} (hb : b.Basic) :
    (P.set q b).Basic := by
  intro r
  obtain rfl|hr := eq_or_ne r q
  · simpa
  · rw [set_ne _ hr]
    exact h r

theorem Supported.ae {S : Set Primes} (h : P.Supported S) (hf : S.Finite) :
    ∀ᶠ q in cofinite, P q = .sph :=
  (show ∀ᶠ q in cofinite, q ∉ S from by simpa [Filter.eventually_cofinite] using hf).mono h

theorem Supported.set {S : Set Primes} (h : P.Supported S) (hq : q ∈ S) (b : Probe q) :
    (P.set q b).Supported S := by
  intro r hr
  rw [set_ne _ (ne_of_mem_of_not_mem hq hr).symm]
  exact h r hr

theorem Tame.of_away (h : P.Tame p) {P' : Panel} (he : ∀ q, q ≠ p → P q = P' q) :
    P'.Tame p :=
  ⟨by
    filter_upwards [h.ae, eventually_cofinite_ne p] with q hq hne
    exact (he q hne).symm.trans hq,
  fun q hq => he q hq ▸ h.good q hq⟩

theorem Tame.set_self (h : P.Tame p) (b : Probe p) :
    (P.set p b).Tame p :=
  h.of_away fun _ h => (set_ne _ h b).symm

theorem Tame.set (h : P.Tame p) {b : Probe q} (hb : b.Good) :
    (P.set q b).Tame p := by
  constructor
  · filter_upwards [h.ae, eventually_cofinite_ne q] with r hr hne
    rwa [set_ne _ hne]
  intro r hr
  obtain rfl|hne := eq_or_ne r q
  · simpa
  · rw [set_ne _ hne]
    exact h.good r hr

theorem Good.tame (h : P.Good p) : P.Tame p :=
  ⟨h.ae, fun q _ => h.probe q⟩

theorem Tame.full (h : P.Tame p) (ht : (P p).Tidy) : P.Good p := by
  refine ⟨h.ae, fun q => ?_, ht⟩
  obtain rfl|hne := eq_or_ne q p
  · exact ht.good
  · exact h.good q hne

theorem Tame.set_tidy (h : P.Tame p) {b : Probe p} (hb : b.Tidy) :
    (P.set p b).Good p :=
  (h.set_self b).full (by simpa)

theorem Good.set (h : P.Good p) (hq : q ≠ p) {b : Probe q} (hb : b.Good) :
    (P.set q b).Good p :=
  (h.tame.set hb).full (by rw [set_ne _ hq.symm]; exact h.tidy)

theorem Hits.set (h : P.Hits p e) {b : Probe q} (hb : b.Hits p e) :
    (P.set q b).Hits p e := by
  intro r
  obtain rfl|hr := eq_or_ne r q
  · simpa
  · rw [set_ne _ hr]
    exact h r

theorem Tests.set (h : P.Tests p e) {b : Probe q} (hb : b.Hits p e) :
    (P.set q b).Tests p e := by
  intro r hr
  obtain rfl|hne := eq_or_ne r q
  · simpa
  · rw [set_ne _ hne]
    exact h r hr

theorem Hits.tests (h : P.Hits p e) : P.Tests p e :=
  fun q _ => h q

theorem Tests.of_away (h : P.Tests p e) {P' : Panel} (he : ∀ q, q ≠ p → P q = P' q) :
    P'.Tests p e :=
  fun q hq => he q hq ▸ h q hq

@[simp] theorem tests_set_self (b : Probe p) :
    (P.set p b).Tests p e ↔ P.Tests p e :=
  ⟨fun h => h.of_away fun _ h => set_ne _ h b,
    fun h => h.of_away fun _ h => (set_ne _ h b).symm⟩

theorem Tests.full (h : P.Tests p e) (hp : (P p).Hits p e) : P.Hits p e := by
  intro q
  obtain rfl|hne := eq_or_ne q p
  · exact hp
  · exact h q hne

theorem Tests.set_hits (h : P.Tests p e) {b : Probe p} (hb : b.Hits p e) :
    (P.set p b).Hits p e :=
  (h.set hb).full (by simpa)

theorem Occurs.fires (h : P.Occurs ρ) : P.Fires ρ :=
  let ⟨f,hf,hh⟩ := h
  ⟨f,hf,hh.tests⟩

@[simp] theorem fires_set_self (b : Probe p) :
    (P.set p b).Fires ρ ↔ P.Fires ρ := by simp [Fires]

end Panel
end OAI.NumberTheory.Transcendence.Modularity
