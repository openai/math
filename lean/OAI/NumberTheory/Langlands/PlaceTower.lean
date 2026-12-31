module

public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.AbovePrime
public import OAI.NumberTheory.Langlands.PlacesRestrict
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues
public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.QpBar

/-!
# A tower of located fields with consistent local embeddings

We only require consistency along the tower. At each level and prime we allow
all choices of sector (place above the prime). A coherent sector sequence
defines an embedding of the algebraic closure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

structure PlaceTower where
  K : ℕ → GField
  mono : Monotone K
  cofinal : ∀ F, ∃ n, F ≤ K n
  cover : ∀ x : AlgClosure ℚ, ∃ n, ∃ y, (K n).emb y = x
  cast (E : GField) {p : Nat.Primes} (v : AbovePrime E p) : E →ₐ[ℚ] QpBar p
  norm_cast (E : GField) {p} (v : AbovePrime E p) (x : E) :
    ‖cast E v x‖ = v.val.toPlace.abv x
  compat {p} {m n} (h : m ≤ n) {v : AbovePrime (K m) p} {w : AbovePrime (K n) p} :
    w.val.restrict (GField.incl (mono h)) = v.val →
    ∀ x, cast (K n) w (GField.incl (mono h) x) = cast (K m) v x

namespace PlaceTower

variable (T : PlaceTower) (p : Nat.Primes)

/-- Choices of a finite level and place. -/
abbrev Sector := Σ n : ℕ, AbovePrime (T.K n) p

/-- Embedding at the given level and place. -/
abbrev emb (n : ℕ) (v : AbovePrime (T.K n) p) := T.cast (T.K n) v

/-- A consistent sequence of sector choices. -/
@[ext]
structure Path where
  place (n : ℕ) : AbovePrime (T.K n) p
  restrict {m n} (h : m ≤ n) :
    (place n).val.restrict (GField.incl (T.mono h)) = (place m).val

variable {T p}

/-- Inclusion in the tower. -/
abbrev incl (T : PlaceTower) {m n : ℕ} (h : m ≤ n) : T.K m →+* T.K n :=
  GField.incl (T.mono h)

lemma incl_emb {m n} (h : m ≤ n) (x : T.K m) :
    (T.K n).emb (T.incl h x) = (T.K m).emb x :=
  GField.emb_incl _ _

lemma cover₂ (T : PlaceTower) (x y : AlgClosure ℚ) :
    ∃ n, ∃ a b, (T.K n).emb a = x ∧ (T.K n).emb b = y := by
  obtain ⟨m, a, rfl⟩ := T.cover x
  obtain ⟨n, b, rfl⟩ := T.cover y
  exact ⟨max m n, _, _, incl_emb (le_max_left _ _) a, incl_emb (le_max_right _ _) b⟩

namespace Path

variable (q : T.Path p)

/-- Embedding at a finite level on the path. -/
abbrev level (n : ℕ) : T.K n →ₐ[ℚ] QpBar p :=
  T.emb p n (q.place n)

lemma level_incl {m n} (h : m ≤ n) (x : T.K m) :
    q.level n (T.incl h x) = q.level m x :=
  T.compat h (q.restrict h) x

lemma level_eq (m n : ℕ) (x : T.K m) (y : T.K n)
    (e : (T.K m).emb x = (T.K n).emb y) : q.level m x = q.level n y := by
  rw [← q.level_incl (le_max_left m n) x, ← q.level_incl (le_max_right m n) y]
  apply congrArg
  exact (T.K _).emb.injective (by rw [incl_emb, incl_emb, e])

lemma exists_emb :
    ∃ f : AlgClosure ℚ →ₐ[ℚ] QpBar p, ∀ n x, f ((T.K n).emb x) = q.level n x := by
  choose n x hx using T.cover
  let f (z) := q.level (n z) (x z)
  have hf (m : ℕ) (a : T.K m) : f ((T.K m).emb a) = q.level m a :=
    q.level_eq _ _ _ _ (hx _)
  let g : AlgClosure ℚ →+* QpBar p := {
    toFun := f
    map_zero' := by simpa only [map_zero] using hf 0 0
    map_one' := by simpa only [map_one] using hf 0 1
    map_add' := by
      intro y z
      obtain ⟨m, a, b, rfl, rfl⟩ := T.cover₂ y z
      rw [← map_add, hf, hf, hf, map_add]
    map_mul' := by
      intro y z
      obtain ⟨m, a, b, rfl, rfl⟩ := T.cover₂ y z
      rw [← map_mul, hf, hf, hf, map_mul] }
  exact ⟨g.toRatAlgHom, hf⟩

/-- Embedding induced on the algebraic closure. -/
def emb : AlgClosure ℚ →ₐ[ℚ] QpBar p :=
  q.exists_emb.choose

@[simp] lemma emb_emb (n : ℕ) (x : T.K n) :
    q.emb ((T.K n).emb x) = q.level n x :=
  q.exists_emb.choose_spec _ _

lemma norm_emb (n : ℕ) (x : T.K n) :
    ‖q.emb ((T.K n).emb x)‖ = (q.place n).val.toPlace.abv x := by
  rw [emb_emb]
  exact T.norm_cast _ _ _

lemma emb_finite (T : PlaceTower) (p : Nat.Primes) (x : AlgClosure ℚ) :
    ∃ n, ∃ f : AbovePrime (T.K n) p → QpBar p, ∀ q : T.Path p, q.emb x = f (q.place n) := by
  obtain ⟨n, y, rfl⟩ := T.cover x
  exact ⟨n, (fun v => T.emb p n v y), fun q => q.emb_emb _ _⟩

end Path
end PlaceTower
end OAI.NumberTheory.Langlands
