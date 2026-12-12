module

public import OAI.NumberTheory.Transcendence.Modularity.Galois


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def

open Arith Local Matrix Filter

variable {p : Nat.Primes} (ρ : Res p)

structure Test (g : GQ) : Prop where
  nonscalar : ¬ ∃ c : ZMod p, (ρ g).val = c • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))
  ord : p.val ≠ 2 → ¬ p.val ∣ orderOf (ρ g)
  disc : p.val ≠ 2 → (ρ.tr g)^2 ≠ 4 * (ρ.det g).val

structure Demand (u : Set GQ) : Prop where
  isOpen : IsOpen u
  reach : ∃ g ∈ u, Test ρ g ∧ cycQ p g = 1

def Hit (u : Set GQ) (q : Nat.Primes) : Prop :=
  ∃ g : GQ, g * FrobQ q * g⁻¹ ∈ u

structure Meets (d B : ℕ) (U : Finset (Set GQ)) (Q : Finset Nat.Primes) : Prop where
  large (q) : q ∈ Q → B < q.val
  congr (q) : q ∈ Q → q.val ≡ 1 [MOD p.val^d]
  test (q) : q ∈ Q → Test ρ (FrobQ q)
  hit (u) : u ∈ U → ∃ q ∈ Q, Hit u q

lemma Meets.mono {d B d' B' U U' Q} (h : Meets ρ d B U Q) (hd : d' ≤ d) (hb : B' ≤ B)
    (hu : U' ⊆ U) : Meets ρ d' B' U' Q where
  large q hq := lt_of_le_of_lt hb (h.large q hq)
  congr q hq := (h.congr q hq).of_dvd (pow_dvd_pow _ hd)
  test := h.test
  hit u h' := h.hit u (hu h')

/-- Filter for selecting auxiliary prime sets. -/
def Enforce : Filter (Finset Nat.Primes) where
  sets := {P | ∃ d B U, (∀ u ∈ U, Demand ρ u) ∧ ∀ Q, Meets ρ d B U Q → Q ∈ P}
  univ_sets := ⟨0,0,∅,by simp, fun _ _ => trivial⟩
  sets_of_superset := by
    rintro s t ⟨d,B,U,h,h'⟩ hst
    exact ⟨d,B,U,h,fun Q hQ => hst (h' Q hQ)⟩
  inter_sets := by
    classical
    rintro s t ⟨d,B,U,h,h'⟩ ⟨e,C,V,k,k'⟩
    exact ⟨d⊔e,B⊔C,U ∪ V,
      fun u hu => (Finset.mem_union.mp hu).elim (h u) (k u),
      fun Q hQ => ⟨h' Q (hQ.mono _ le_sup_left le_sup_left Finset.subset_union_left),
                    k' Q (hQ.mono _ le_sup_right le_sup_right Finset.subset_union_right)⟩⟩

lemma eventually_enforce {P : Finset Nat.Primes → Prop} :
    (∀ᶠ Q in Enforce ρ, P Q) ↔
    ∃ d B U, (∀ u ∈ U, Demand ρ u) ∧ ∀ Q, Meets ρ d B U Q → P Q := Iff.rfl

lemma enforce_deep (d : ℕ) :
    ∀ᶠ Q in Enforce ρ, ∀ q ∈ Q, q.val ≡ 1 [MOD p.val^d] :=
  ⟨d,0,∅,by simp, fun _ h => h.congr⟩

lemma enforce_large (B : ℕ) : ∀ᶠ Q in Enforce ρ, ∀ q ∈ Q, B < q.val :=
  ⟨0,B,∅,by simp, fun _ h => h.large⟩

lemma enforce_test : ∀ᶠ Q in Enforce ρ, ∀ q ∈ Q, Test ρ (FrobQ q) :=
  ⟨0,0,∅,by simp, fun _ h => h.test⟩

lemma enforce_of_cofinite {P : Nat.Primes → Prop} (h : ∀ᶠ q in cofinite, P q) :
    ∀ᶠ Q in Enforce ρ, ∀ q ∈ Q, P q := by
  have hf : {q | ¬ P q}.Finite := h
  obtain ⟨B,hB⟩ := (hf.image (·.val)).bddAbove
  exact (enforce_large ρ B).mono fun _ hQ q hq => by_contra fun hp =>
    not_le.mpr (hQ q hq) (hB ⟨q,hp,rfl⟩)

lemma Demand.enforce {ρ : Res p} {u} (hu : Demand ρ u) :
    ∀ᶠ Q in Enforce ρ, ∃ q ∈ Q, Hit u q :=
  ⟨0,0,{u},by simpa, fun _ h => h.hit u (by simp)⟩

namespace Selmer

variable (p) (S Q : Finset Nat.Primes)

abbrev M := Matrix (Fin 2) (Fin 2) (ZMod p)
abbrev Raw := (GQ → M p) × (S → M p)
variable {p} {S Q}

def obs (root : ∀ q : Q, ℚ_[q.val]ˣ) (z : GQ → M p) : ZMod p :=
  ∑ q : Q, (z (loc q.val (art q.val (root q)))).trace

/-- The framed deformation tangent condition. At tame primes we test just on
inertia and Frobenius (likewise at p). Cocycle convention: (1 + ε z)ρ. -/
structure Tangent (root : ∀ q : Q, ℚ_[q.val]ˣ) (x : Raw p S) : Prop where
  continuous : Continuous x.1
  mul (g h) : x.1 (g * h) = x.1 g + (ρ g).val * x.1 h * (ρ g)⁻¹.val
  away (s) : s ∉ S → s ∉ Q → ∀ g ∈ inertia s, x.1 (loc s g) = 0
  inert (s : S) (g) : g ∈ inertia s.val →
    x.1 (loc s.val g) = (ρ (loc s.val g)).val * x.2 s * (ρ (loc s.val g))⁻¹.val - x.2 s
  frob (s : S) : ∃ c : ZMod p, (p.val = 2 → c = if s.val = p then obs root x.1 else 0) ∧
    x.1 (FrobQ s.val) = (ρ (FrobQ s.val)).val * x.2 s * (ρ (FrobQ s.val))⁻¹.val - x.2 s + c • 1

variable (p S) in
def bound (m : ℕ) : ℕ :=
  if p.val = 2 then 2*m + 3 else 2*m + 2 + S.card

end Selmer

open Selmer in
/-- There are finitely many Frobenius conditions ensuring the
global relative tangent bound. -/
def SelmerBound : Prop :=
  ∀ (p : Nat.Primes) (ρ : Res p), ρ.Good →
    (∃ g, Test ρ g ∧ cycQ p g = 1) ∧
    ∀ S : Finset Nat.Primes, p ∈ S → (∀ s ∉ S, (ρ.loc s).Unram) →
    ∀ᶠ Q in Enforce ρ, ∃ root : ∀ q : ↥(Q : Finset Nat.Primes), ℚ_[q.val]ˣ,
      (p.val = 2 → ∀ q, (root q).val ^ 2 = 2) ∧
      Finite {x : Raw p S | Tangent ρ root x} ∧
      Nat.card {x : Raw p S | Tangent ρ root x} ≤ p.val ^ bound p S Q.card

end OAI.NumberTheory.Transcendence.Modularity.Def
