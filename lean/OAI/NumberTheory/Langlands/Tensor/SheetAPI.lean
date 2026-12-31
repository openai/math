module

public import OAI.NumberTheory.Langlands.Tensor.Ops
public import OAI.NumberTheory.Langlands.Tensor.Blend
public import OAI.NumberTheory.Langlands.Tensor.Price.FlatGap
public import OAI.NumberTheory.Langlands.Tensor.Price.Eval
public import OAI.NumberTheory.Langlands.Tensor.ESoft

/-!
# Rules for countable sheets

Available for `hp : p.Law τ` via `hp.sheet` under the `[SheetAPI]` assumption.
-/

public section
namespace OAI.NumberTheory.Langlands.Tensor
namespace Price

open Analysis.Langlands

variable {X K : Type} [Field K]

structure SheetLaw (p : Price X K) (τ : Tariff K) : Prop where
  /- ## Basic prices -/
  cost_mk : ∀ {α} [Countable α] (s : SFormat X α) (v : α → K),
    p.cost (.mk s v) = p.total s v
  finite : ∀ {α} [Finite α] (s : SFormat X α) (v : α → K),
    p.total s v = wExtend (p.score s.fmt v s.score)
  raw : ∀ {α} [Finite α] (a : Format X α) (v : α → K),
    p.total (.zero a) v = wExtend (p.eval a v)
  bot_iff : ∀ {α} (s : SFormat X α) (v : α → K),
    p.total s v = ⊥ ↔ v = 0
  pad : ∀ {α β} {s : SFormat X α} {v : α → K} {t : SFormat X β} {w}
    (f : α → β), Pads s.fmt v t.fmt w f →
    (∀ i, v i ≠ 0 → s.score i = t.score (f i)) →
    p.total s v = p.total t w
  entry_le : ∀ {α} (s : SFormat X α) (v : α → K) (i : α),
    wExtend (τ.charge (v i)) + s.score i ≤ p.total s v
  mono : ∀ {α} {s t : SFormat X α}, s.fmt = t.fmt →
    ∀ (v : α → K) (c : ℝ), (∀ i, v i ≠ 0 → s.score i ≤ t.score i + c) →
    p.total s v ≤ p.total t v + c
  face_le : ∀ {α} (s : SFormat X α) (v : α → K) {ψ}, s.fmt.LocalSum ψ →
    ∀ (r : ℝ), (∀ i, v i ≠ 0 → r ≤ ψ i) →
    p.total s ({i | ψ i = r}.indicator v) ≤ p.total s v
  mask_le : ∀ {α} (s : SFormat X α) (v : α → K) {P}, s.fmt.IsBox P →
    p.total s (P.indicator v) ≤ p.total s v
  box_le : ∀ {α β} (s : SFormat X α) (v : α → K) (f : β ↪ α),
    s.fmt.IsBox (Set.range f) → p.total (s.pull f) (v ∘ f) ≤ p.total s v

  shift : ∀ (x : Sheet X K) (c : ℝ), p.cost (x.shift c) = p.cost x + c
  singleton : ∀ c, p.cost (.singleton c) = wExtend (τ.charge c)
  one : p.cost 1 = 0
  mul : ∀ x y, p.cost (x*y) = p.cost x + p.cost y
  finset_prod : ∀ {ι : Type} (s : Finset ι) (x : ι → Sheet X K),
    p.cost (∏ i ∈ s, x i) = ∑ i ∈ s, p.cost (x i)

  diag : ∀ {α} (s : Finset X) (hs : s.Nonempty) (v : α → K) (σ : α → ℝ),
    p.total (.diag s hs σ) v =
      esoft (p.width τ s + τ.side) (fun i => wExtend (τ.charge (v i)) + σ i)
  direct : ∀ {ι} [Countable ι] (s : Finset X) (hs : s.Nonempty) (x : ι → Sheet X K) hx,
    p.cost (.direct s hs x hx) =
      esoft (p.width τ s + τ.side) (fun i => p.cost (x i))
  sum_le : ∀ {ι α : Type} [Finite ι] (s : Finset X), s.Nonempty →
    ∀ (a : SFormat X α), a.fmt.On s → ∀ (v : ι → α → K),
    p.total a (fun j => ∑ᶠ i, v i j) ≤
      esoft (p.width τ s + (s.card + 1) * τ.side) (fun i => p.total a (v i))
  convex : ∀ {α} {s t : SFormat X α} (h : s.fmt = t.fmt)
    (v : α → K) {a b : ℝ}, 0 ≤ a → 0 ≤ b → a+b = 1 →
    p.total (s.mix t h a b) v ≤ (a : EReal) * p.total s v + (b : EReal) * p.total t v

  /- ## Nonarchimedean rules -/

  translate : τ.side = 0 → ∀ [AddCommGroup X] [Module ℝ X], p.FlatGap τ →
    ∀ (x : Sheet X K) (z : X), p.cost (x.place (z + ·)) = p.cost x

  blend : τ.side = 0 → ∀ [AddCommGroup X] [Module ℝ X], p.FlatGap τ →
    ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a+b = 1 →
    ∀ {x y z}, Sheet.Blend a b x y z →
    p.cost z ≤ (a : EReal) * p.cost x + (b : EReal) * p.cost y
  sep : τ.side = 0 → ∀ {α} {s : SFormat X α} {v : α → K},
    s.fmt.IsFull → s.fmt.Sep v →
    p.total s v = ⨆ i, (wExtend (τ.charge (v i)) + s.score i)
  push_le : τ.side = 0 → ∀ {α β} (s : SFormat X α) (t : SFormat X β)
    (v : α → K) (f : α → β),
    (∀ x i j, v i ≠ 0 → v j ≠ 0 → s.fmt.eqAt x i j → t.fmt.eqAt x (f i) (f j)) →
    (∀ i, v i ≠ 0 → t.score (f i) ≤ s.score i) →
    (∀ j, {i | f i = j ∧ v i ≠ 0}.Finite) →
    p.total t (fun j => ∑ᶠ i : {i // f i = j}, v i) ≤ p.total s v

  contract : τ.side = 0 → ∀ {α β γ}
    (A : Format X α) (B : Format X β) (C : Format X γ)
    {s : SFormat X (α × γ)} {t : SFormat X (γ × β)} {u : SFormat X (α × β)},
    s.fmt = A.prod C → t.fmt = C.prod B → u.fmt = A.prod B →
    ∀ (v : α × γ → K) (w : γ × β → K),
    (∀ i j, {k | v (i,k) * w (k,j) ≠ 0}.Finite) →
    (∀ i j k, v (i,k) * w (k,j) ≠ 0 → u.score (i,j) ≤ s.score (i,k) + t.score (k,j)) →
    p.total u (fun ij => ∑ᶠ k, v (ij.1,k) * w (k,ij.2)) ≤ p.total s v + p.total t w
  pack_contract : τ.side = 0 → ∀ {ι} [Countable ι]
    (x y : Sheet X (ι → K)) (I : Format X ι),
    (∀ v ∈ x.values, ∀ w ∈ y.values, {i | v i * w i ≠ 0}.Finite) →
    p.cost (x.zipWith y (fun v w => ∑ᶠ i, v i * w i)) ≤
      p.cost (x.pack I) + p.cost (y.pack I)

  matrix_le : τ.side = 0 → ∀ {α β γ}
    (x : X) (C : Format X γ) {s : SFormat X (α × γ)} {t : SFormat X (β × γ)},
    s.fmt = (Format.single x).prod C → t.fmt = (Format.single x).prod C →
    ∀ (v : α × γ → K) (M : Matrix β α K) (c : WithBot ℝ),
    (∀ j k, {i | M j i * v (i,k) ≠ 0}.Finite) →
    (∀ i j k, v (i,k) ≠ 0 → τ.charge (M j i) + t.score (j,k) ≤ ↑(s.score (i,k)) + c) →
    p.total t (act M v) ≤ p.total s v + wExtend c
  pack_matrix : τ.side = 0 → ∀ {ι κ} [Finite ι] [Countable κ]
    (x : Sheet X (ι → K)) (z : X) (M : Matrix κ ι K), (∀ j i, τ.abs (M j i) ≤ 1) →
    p.cost ((x.map fun v j => ∑ᶠ i, M j i * v i).pack (.single z)) ≤
      p.cost (x.pack (.single z))
  pack_diag : τ.side = 0 → ∀ {ι} [Finite ι] (x : Sheet X (ι → K))
    (s : Finset X) (hs : s.Nonempty) (z : X), z ∈ s →
    p.cost (x.pack (.single z)) ≤ p.cost (x.pack (.diag s hs)) ∧
    p.cost (x.pack (.diag s hs)) ≤
      p.cost (x.pack (.single z)) + ↑(p.width τ s * Real.log (Nat.card ι))

end Price

class SheetAPI : Prop where
  sheet : ∀ {X K} [Field K] {p : Price X K} {τ}, p.Law τ → p.SheetLaw τ

alias Price.Law.sheet := SheetAPI.sheet

end OAI.NumberTheory.Langlands.Tensor
