module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Slots
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LayoutOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps

/-!
# Recipes across multiple layouts (pods)
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep
open Logic.Langlands.Pulse Real ArithmeticGeometry.Langlands.Pack

open scoped BigOperators

variable {K : Type} [NormedField K] {N : ℕ} [NeZero N] [Scope] [Clock]


section
variable [Tick] {L : Mill} {a : Pad K} (m : Map) (d : Deck L a)

abbrev Map.pod (k : Fin N → ℕ) := d.recipe m.low k

omit [NormedField K] in
lemma Deck.count (b : Fin N → Band) (k : Fin N → ℕ) :
    (d.recipe b k).N = N * (Fintype.card Groups : ℝ) := by
  change (Fintype.card (Fin N × Groups) : ℝ) = _
  simp

def Deck.addr (b : Fin N → Band) (k : Fin N → ℕ) :
    (Fin N × Row) ≃ (d.recipe b k).cell where
  toFun p := (((p.1,p.2.1),p.2.2),())
  invFun p := (p.1.1.1,(p.1.1.2,p.1.2))

omit [NormedField K] in
lemma Deck.mean {b : Fin N → Band} {k : Fin N → ℕ} (f : (d.recipe b k).cell → ℝ) :
    𝔼 i, f i = 𝔼 j, 𝔼 r, f (d.addr b k (j,r)) := by
  rw [← Finset.expect_product',Finset.univ_product_univ]
  symm
  exact Fintype.expect_equiv (d.addr b k) _ _ (fun _ => rfl)

omit [NormedField K] in
lemma Map.Good.pod {T : ℝ} (h : m.Good T) (k : Fin N → ℕ) :
    (m.pod d k).Good where
  mass _ := rfl
  disj := by
    rintro ⟨⟨i,r⟩,u⟩ ⟨⟨j,s⟩,v⟩ g
    exact h.disjoint i j (r,u) (s,v) (by rintro ⟨⟩; exact g rfl)

omit [NormedField K] in
lemma Deck.board (b : Fin N → Band) (k : Fin N → ℕ) (z : L.F.board.Flag d.A) :
    (d.recipe b k).board (.refl d.A) z =
      𝔼 i, 𝔼 r, pairing (d.x ((b i).cell r) (k i))
        ((L.atBand .low ((b i).cell r)).flag z) := by
  rw [Recipe.board, d.mean]
  simp only [Rack.run_refl]
  rfl

end

variable {phase : PhaseBase K} {s : Seq K}
  {T : ∀ [Tick], ℝ} {m : ∀ [Tick], Map}
  {L : ∀ [Tick], Mill} {a : ∀ [Tick], Pad K} {d : ∀ [Tick], Deck L a}

def Steps (a : ∀ [Tick], Pad K) (k : ∀ [Tick], Fin N → ℕ) : Prop :=
  Often (∀ i, k i ≤ a.layers)

variable {k : ∀ [Tick], Fin N → ℕ}

omit [NormedField K] [Clock] [NeZero N] in
lemma Steps.le (hk : Steps a k) (i : ∀ [Tick], Fin N) :
    Often (k i ≤ a.layers) := by
  unfold Steps at hk; pulse [hk] with h; exact h _

omit [NormedField K] [Clock] [NeZero N] in
lemma steps_turn {n p : ∀ [Tick], ℕ} (h : Often (n < a.layers)) :
    Steps (N:=N) a (Map.turn n p) := by
  unfold Steps; pulse [h] with g
  intro i; rw [Map.turn]; split; exact g.le; exact g

lemma ready (t : Track T m) (dck : Enabled T phase s d) (hk : Steps a k) :
    Recipe.Ready (m.pod d k) where
  good := by pulse [t.good] with h; exact h.pod _ _ _
  many := by
    refine cap_le_groups.trans ?_
    pulse
    rw [Map.pod, d.count]
    have : 1 ≤ (N:ℝ) := by exact_mod_cast (NeZero.pos N)
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) this
  size := by
    simp only [Map.pod,Deck.count,glim_mul]
    exact (limited_std N).moderate.mul moderate_groups
  bench i := (dck.bench (t.lo i.1.1 (i.1.2,i.2))).1
  cheap i := dck.low (t.lo i.1.1.1 (i.1.1.2,i.1.2)) (hk.le _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep
