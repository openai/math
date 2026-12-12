module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Balance
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ScaledPrimitives
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Address

/-!
# Choosing coherently

Compatibility of the primitive from Balance with relabeling coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Filter Topology
open scoped unitInterval

open TruncationCosts MeshCosts

namespace StateSpace
variable [Digit] [Full] {A : Arena} [A.Spry] [A.FlagInterpolation] [A.Fold]
  {t : Therm} {ι κ : Type} [Finite ι] [Finite κ]

variable {B : Form (StateSpace A t κ)}

omit [Full] [A.Spry] [A.FlagInterpolation] [A.Fold] in
private lemma pull_maps (e : ι ≃ κ) :
    (drawn B (reindex e) 1).MapsTo B (reindex e) := by
  intro _ _ _ _
  simp [drawn]

lemma IsTariff.pull [DilationBounds.{1,1}] (h : IsTariff B) (e : ι ≃ κ) :
    IsTariff (drawn B (reindex e) 1) := by
  have m := DilationBounds.melt (wMap_reindex e) one_pos
    (fun _ _ => by rw [one_mul, (isometry_reindex e).dist_eq]) h.valid
  refine ⟨m.valid,?_,?_⟩
  · classical
    cases nonempty_fintype κ
    intro _ _ g hg
    exact m.keeps (isometry_act hg)
      (h.symmetry (Matrix.reindex e e g) (by simpa using hg))
      (fun x => (act_reindex hg e x).symm)
  · intro _ _ _ _ _ Ω _ f hf
    rw [← Expo.Regular.same hf.span (isometry_reindex e) (pull_maps e)]
    exact (quote_redirect hf e).mp (h.tendsto Ω (hf.redirect e))

omit [A.Spry] in
lemma IsTariff.permutation (h : IsTariff B) (τ : Equiv.Perm κ) :
    B.MapsTo B (reindex τ) := by
  classical
  cases nonempty_fintype κ
  rw [← funext (act_perm τ)]
  exact h.symmetry _ (by simp [Matrix.det_permute])

omit [A.Spry] in
private lemma pairPull {M : (n : ℕ) → Form (StateSpace A t (Fin n))}
    (h : ∀ n, IsTariff (M n)) {m n} (hmn : m = n)
    (a : ι ≃ Fin m) (b : κ ≃ Fin n) (e : ι ≃ κ) :
    (drawn (M m) (reindex a) 1).MapsTo (drawn (M n) (reindex b) 1) (reindex e) := by
  subst n
  let τ := a.symm.trans (e.trans b)
  have maps := MeshCosts.compose (isometry_reindex a).lipschitzWith
    (pull_maps a) ((h m).permutation τ)
  intro s f hs hf
  filter_upwards [maps hs hf] with z hz
  rw [← hz]
  have q : reindex b ∘ (reindex e ∘ f) = (reindex τ ∘ reindex a) ∘ f := by
    funext x
    simp [τ, reindex_reindex, ← Equiv.trans_assoc]
  simp [drawn, q]

variable [DilationBounds.{1,1}]

lemma tariffs : GoodTariffs (tariff A t) := by
  choose M h using fun (n : ℕ) => tariff_exists (A := A) (t := t) (ι := Fin n)
  let fam (i : Type) [Finite i] := drawn (M _) (reindex (Finite.equivFin i)) 1
  let : Nonempty ((i : Type) → [Finite i] → Form (StateSpace A t i)) := ⟨fam⟩
  refine Classical.epsilon_spec (p := GoodTariffs)
    ⟨fam, fun _ => (h _).pull _, ?_⟩
  intro i j _ _ e
  exact pairPull h (Nat.card_congr e) _ _ _

lemma charge : IsTariff (tariff A t ι) :=
  tariffs.tariff _

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S} {Ω : Expo p}
variable {ρ : deck p → Matrix ι ι ℤ}

lemma Hosts.quote {f : T → StateSpace A t ι} (hf : Hosts Ω ρ f) :
    Quote Ω f (total Ω f) := charge.tendsto _ hf

lemma monodromy_preserves {Γ : Type} [Group Γ] {τ : Γ → Matrix ι ι ℤ}
    (h : IsIntegralRep τ) (γ : Γ) :
    (tariff A t ι).MapsTo (tariff A t ι) (monodromy A t τ γ) := by
  classical
  cases nonempty_fintype ι
  -- As in Adapters (there as a consumer of StateCosts).
  rw [monodromy_coe h]
  exact charge.symmetry _ (h.det_cast_ne γ)

lemma total_const (Ω : Expo p) (x : StateSpace A t ι) :
    total Ω (fun _ => x) = 0 := by
  classical
  cases nonempty_fintype ι
  exact tendsto_nhds_unique (hosts_const Ω x).quote (quote_const Ω x)

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
