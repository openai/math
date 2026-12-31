module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Writ
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Twist
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Sleeve

/-!
# Prorating earnings

Composition test in an episode for horizontal earnings of an `n`-fold
twist. Offer leaf moves that can be authorized at fee `b/n`, on words
of width equal to `z/n`. The twist earns at fee `b`; it can also
participate at higher prices `c` when the nominal width `z` affords
these prices.

Works at any positive integer `n` frozen in the episode.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Wallet
open Filter Mirror Epic
open scoped Ac Topology
open Pillar (addC Cash Orchard)

variable {I : Type} {U : UFrame I} {g : I → Gear}
  {M : Books g} {σ : Type}

/-- Nominal width `z` and fee `b` supported in the episode by receipt test. -/
structure Billed (O : Orchard σ) (p : Wallet U g O.S M) (L : Shelves g)
    (x : Badges → σ → ℝ) (ok : Badges → Prop)
    (A : Badges) (z : σ → ℝ) (b : O.Fee) (w : Move (M.v A)) : Prop where
  eligible : ok A
  ink : x A = z
  receipt :
    (p A).Authorized O L (x A) b w

variable {O : Orchard σ} {p : Wallet U g O.S M}
    {L : Shelves g} {d : ℝ → ℝ}
    {x : Badges → σ → ℝ} {ok : Badges → Prop} {lag : Badges → Badges → Prop}
    {ρ : Better g}
    {z : σ → ℝ} {b c : O.Fee}
    {A : Badges} {w : Move (M.v A)}

lemma prorate
    {m : Menu M} {n : ℕ} (ht : ∀ᶠ i in U.f, (M i).Twisted (m i) n A (w i))
    (bill : ∀ B ⊆ A, ∀ v, (∀ᶠ i in U.f, m i B (v i)) →
      p.Billed O L x ok B ((n : ℝ)⁻¹ • z) ((n : ℝ)⁻¹ • b) v) :
    p.Spell O L x ok z b A w := by
  have hn : 0 < n := by obtain ⟨_, hi⟩ := ht.exists; exact hi.pos
  refine ⟨n, hn, fold_menu _ ht ?_ Braid.mul⟩
  intro B sub v charged
  obtain ⟨ok, ink, auth⟩ := bill B sub v charged
  exact .leaf ok ink auth

lemma Braid.hero [EpisodeKit] (h : p.Trusted O L d x ok lag) (hp : Playground U M ok lag)
    (live : O.Live z b)
    {n} (r : p.Braid O L x ok z b n A w) :
    p.Hero O x ok lag A (n • b) w := by
  induction r with
  | leaf ok ink auth =>
    rw [one_smul]
    exact h.hero ok (ink.symm ▸ live) auth
  | mul cat e _ _ hu hv =>
    rw [add_smul]
    exact (hu.twine h hp hv cat).congr (e.mono fun _ => Eq.symm)

lemma Spell.hero [EpisodeKit] (h : p.Trusted O L d x ok lag) (hp : Playground U M ok lag)
    (live : O.Live z b)
    (r : p.Spell O L x ok z b A w) :
    p.Hero O x ok lag A b w := by
  obtain ⟨n, pos, r⟩ := r
  have cancel : n • ((n : ℝ)⁻¹ • b) = b := by
    ext i
    simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, mul_inv_cancel_left₀
      (show (n : ℝ) ≠ 0 by positivity)]
  rw [← cancel]
  exact r.hero h hp (live.smul h.weather.sound (by positivity))

lemma Braid.raise [RaiseKit] (h : p.Trusted O L d x ok lag)
    (stable : Stable ρ)
    (safe : ∀ᶠ i in U.f, ∀ Y u v, Command (g := g i) (L i) u v → ρ i Y u v)
    (e : b ≤ c) (room : ∀ A, ok A → (p A).crate.Room c)
    {n} (r : p.Braid O L x ok z b n A w) :
    ∃ v, (∀ᶠ i in U.f, ρ i _ (w i) (v i)) ∧ p.Braid O L x ok z c n A v := by
  induction r with
  | leaf ok ink auth =>
    obtain ⟨v, cmd, receipt⟩ := RaiseKit.raise h.weather (h.promising ok) auth e (room _ ok)
    refine ⟨v, ?_, .leaf ok ink receipt⟩
    filter_upwards [safe, cmd] with i s g using s _ _ _ g
  | mul cat eq _ _ ih jh =>
    obtain ⟨u, ug, r⟩ := ih
    obtain ⟨v, vg, s⟩ := jh
    refine ⟨twineMove (M.mul _ _ _) u v, ?_, .mul cat (.of_forall fun _ => rfl) r s⟩
    filter_upwards [eq, ug, vg] with i e₁ e₂ e₃
    rw [e₁]
    exact stable _ _ _ _ _ _ _ _ _ e₂ e₃

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Wallet
