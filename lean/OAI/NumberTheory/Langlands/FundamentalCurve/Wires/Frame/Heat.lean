module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.GoodHeat.Heat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Price
public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Scores
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Split
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.SplitRank
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Groves from kernel splitting

Interface for local comparison from metered wires.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame

open Shadow Measured

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
  {P : Pool W.Live} {d : Model k P}

variable (F : W.Frame d) (s : Scores A d.R)
variable {R H : Type} [CommRing R] [Algebra k R]

/-- Split kernel and quotient, trivial in case one of them has rank zero. -/
def Forks (ρ : R →ₐ[k] d.R) (b : R) (σ τ : R →ₐ[k] d.R) : Prop :=
  F.Splits ρ b σ τ ∨
    ((s.rank (ρ b) = 0 ∨ s.rank (ρ b) = 1) ∧ σ = ρ ∧ τ = ρ)

/-- Heat interface: stable prices satisfy splitting decrease and local comparison. -/
def Heats : Prop :=
  ∀ {R H : Type} [CommRing R] [Algebra k R] (S : Grove R H) (ρ : H → R →ₐ[k] d.R),
    (∀ g x, s.rat (ρ g x)) → (∀ g x, S.size g x = s.rank (ρ g x)) →
    (∀ g x, x ∈ S.ann g → ρ g x = 0) →
    (∀ g b, F.Forks s (ρ g) b (ρ (S.ker g b)) (ρ (S.quot g b))) →
    GoodHeat S (fun g => (Reading.fixed (ρ g)).price (s.meter k))

variable {F s} {ρ σ τ : R →ₐ[k] d.R} {b : R}

theorem Forks.rat [W.Laws] (h : F.Forks s ρ b σ τ) (hF : F.Good s)
    {x} (hx : s.rat (ρ x)) : s.rat (σ x) ∧ s.rat (τ x) := by
  rcases h with h | ⟨_,rfl,rfl⟩
  · exact h.rat hF hx
  · exact ⟨hx,hx⟩

theorem Forks.full [W.Laws] (h : F.Forks s ρ b σ τ) (hF : F.Good s)
    {x} (hx : s.rank (ρ x) = 1) : s.rank (σ x) = 1 ∧ s.rank (τ x) = 1 := by
  rcases h with h | ⟨_,rfl,rfl⟩
  · exact h.full hF ((Commute.all b x).map ρ) hx
  · exact ⟨hx,hx⟩

theorem Forks.sparse (h : F.Forks s ρ b σ τ) :
    ∃ J : Set P.I, J.Countable ∧
      ∀ (I : Finset P.I), Disjoint ↑I J →
        ∀ x, ρ x ∈ d.onWord I → σ x = ρ x ∧ τ x = ρ x := by
  rcases h with h | ⟨_,rfl,rfl⟩
  · exact h.sparse
  · exact ⟨∅, Set.countable_empty, fun _ _ _ _ => ⟨rfl,rfl⟩⟩

variable [s.Play d]

theorem Forks.ker (h : F.Forks s ρ b σ τ) (hF : F.Sound) (h₁ : s.rank (ρ b) < 1) :
    σ b = 0 := by
  rcases h with h | ⟨h,rfl,rfl⟩
  · exact h.ker hF
  · exact s.rank_eq_zero.mp (h.resolve_right h₁.ne)

theorem Forks.quot (h : F.Forks s ρ b σ τ) (hF : F.Sound) (h₀ : 0 < s.rank (ρ b))
    {x} (hx : ρ b * ρ x = 0) : τ x = 0 := by
  rcases h with h | ⟨h,rfl,rfl⟩
  · exact h.quot hF hx
  · exact (s.rank_eq_one.mp (h.resolve_left h₀.ne')).mul_right_eq_zero.mp hx

omit [s.Play d] in
theorem Forks.zero (h : F.Forks s ρ b σ τ) (hF : F.Sound) {x} (hx : ρ x = 0) :
    σ x = 0 ∧ τ x = 0 := by
  rcases h with h | ⟨_,rfl,rfl⟩
  · exact h.zero hF hx
  · exact ⟨hx,hx⟩

omit [s.Play d] in
theorem Forks.rank_le [W.Laws] (h : F.Forks s ρ b σ τ) (hF : F.Good s) (split : W.KerSplit)
    {x} (hx : s.rat (ρ x)) :
    (1 - s.rank (ρ b)) * s.rank (σ x) + s.rank (ρ b) * s.rank (τ x) ≤ s.rank (ρ x) := by
  rcases h with h | ⟨_,rfl,rfl⟩
  · exact h.rank_le hF split hx ((Commute.all b x).map ρ)
  · simp [← add_mul]

theorem Splittable.exists_forks (h : F.Splittable s) (hb : s.rat (ρ b)) :
    ∃ σ τ, F.Forks s ρ b σ τ := by
  rcases (s.rank_nonneg (ρ b)).eq_or_lt with h₀|h₀
  · exact ⟨ρ, ρ, .inr ⟨.inl h₀.symm, rfl, rfl⟩⟩
  rcases (s.rank_le_one (ρ b)).eq_or_lt with h₁|h₁
  · exact ⟨ρ, ρ, .inr ⟨.inr h₁, rfl, rfl⟩⟩
  obtain ⟨σ, τ, h'⟩ := h ρ b hb h₀ h₁
  exact ⟨σ, τ, .inl h'⟩

variable [W.Laws]

theorem exists_grove_with (hF : F.Good s) (split : W.KerSplit) (ρ : H → R →ₐ[k] d.R)
    (hr : ∀ g x, s.rat (ρ g x))
    (p : H → R → H → H → Prop)
    (hk : ∀ g b, ∃ h i, F.Forks s (ρ g) b (ρ h) (ρ i) ∧ p g b h i) :
    ∃ S : Grove R H,
      (∀ g x, S.size g x = s.rank (ρ g x)) ∧
      (∀ g x, x ∈ S.ann g ↔ ρ g x = 0) ∧
      (∀ g b, F.Forks s (ρ g) b (ρ (S.ker g b)) (ρ (S.quot g b))) ∧
      (∀ g b, p g b (S.ker g b) (S.quot g b)) := by
  choose ker quot h hp using hk
  exact ⟨{
    ker := ker
    quot := quot
    size g x := s.rank (ρ g x)
    ann g := RingHom.ker (ρ g)
    size_nonneg _ _ := s.rank_nonneg _
    size_le_one _ _ := s.rank_le_one _
    proper g := by let := s.nontrivial; simp
    ker_ann {g b} _ _ hx := ((h g b).zero hF.toSound hx).1
    ker_mem {g b} := (h g b).ker hF.toSound
    quot_mem {g b x} h₀ hx := (h g b).quot hF.toSound h₀ (by rw [← map_mul]; exact hx)
    size_split g b x := (h g b).rank_le hF split (hr g x) },
    fun _ _ => rfl, fun _ _ => .rfl, h, hp⟩

theorem exists_grove (hF : F.Good s) (split : W.KerSplit) (ρ : H → R →ₐ[k] d.R)
    (hr : ∀ g x, s.rat (ρ g x))
    (hk : ∀ g b, ∃ h i, F.Forks s (ρ g) b (ρ h) (ρ i)) :
    ∃ S : Grove R H,
      (∀ g x, S.size g x = s.rank (ρ g x)) ∧
      (∀ g x, x ∈ S.ann g ↔ ρ g x = 0) ∧
      (∀ g b, F.Forks s (ρ g) b (ρ (S.ker g b)) (ρ (S.quot g b))) := by
  simpa using exists_grove_with hF split ρ hr (fun _ _ _ _ => True) (by simpa)
