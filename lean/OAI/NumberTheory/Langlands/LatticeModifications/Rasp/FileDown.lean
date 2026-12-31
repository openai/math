module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rasp.Glint

/-!
# Total loss and filing down

Normalized deletion loss on cuts. If individual coupons pass
with loss tending to zero, so do the collected opals.

A shear can lift off a piece of any horizontal cut at the big
word to a cut at the small. If a loss-free pair has its big cut
near horizontal, its small cut is therefore near horizontal too.

Here we use just a few axioms of shear-loss.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rasp
open Supply PIT KH Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop}
  {S : FieldSetup F} {o : Outpost B} {l : S.Scope o.p}
  {I : Type} {U : UFrame I} {y : ℕ → S.QuakeShape}
  {d : Deck U} {T : I → Terrain l y} {A W : I → Tokens}

abbrev Lot (d : Deck U) (A : I → Tokens) (i : I) :=
  o.Cuts S (glyph d A i)

local notation "P" => Lot (o := o) (S := S)

variable {j : ℕ} {M : Type} {φ : M → Fleck (fun i => (T i).venue) j} {b : ℚ}

lemma Collected.accumulate {u : ∀ i, P d A i} (c : Collected d T A φ b u) :
    ∃ k : M → ∀ i, P d A i,
      (∀ m, WaxYears d T (φ m) b (k m)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ E : Finset M, ∀ G, E ⊆ G → ∀ᶠ i in U.f,
        rdist (G.sup fun m => k m i) (u i) / cost d T A B i ≤ ε := by
  obtain ⟨k,w,l,b⟩ := c.coupons
  refine ⟨k,w, fun ε pos => (b ε pos).imp fun E h G sub => ?_⟩
  filter_upwards [h,(eventually_all_finset G).mpr fun m _ => l m] with i hp hi
  have small := Finset.sup_le hi
  rw [div_le_iff₀ (Terrain.unit_pos ..),rdist_of_le small]
  refine le_trans ?_ hp
  exact sub_le_sub le_rfl (rk_mono (inf_le_right.trans (Finset.sup_mono sub)))


structure Balanced (M : Type) {α β : Type}
    [Lattice α] [OrderBot α] [Ranked α] [Lattice β] [OrderBot β] [Ranked β]
    (L : α → β → ℝ) (a b : ℝ) : Prop where
  sup (E : Finset M) (x y) : L (E.sup x) (E.sup y) ≤ ∑ i ∈ E, L (x i) (y i)
  change (x y u v) : L u v ≤ L x y + (rdist x u / a + rdist y v / b)

lemma aggregate {u : ∀ i, P d A i} {v : ∀ i, P d W i}
    (a : Collected d T A φ b u) (w : Collected d T W φ b v)
    (L : ∀ i, P d A i → P d W i → ℝ)
    (bal : ∀ᶠ i in U.f, Balanced M (L i) (cost d T A B i) (cost d T W B i))
    (coupons : ∀ m k k', WaxYears d T (φ m) b k → WaxYears d T (φ m) b k' →
      Tendsto (fun i => L i (k i) (k' i)) U.f (𝓝 0))
    {ε : ℝ} (pos : 0 < ε) : ∀ᶠ i in U.f, L i (u i) (v i) < ε := by
  classical
  obtain ⟨k,x,b⟩ := a.accumulate
  obtain ⟨k',x',b'⟩ := w.accumulate
  have p : 0 < ε / 3 := by positivity
  obtain ⟨s,e⟩ := b _ p
  obtain ⟨s',e'⟩ := b' _ p
  let E := s ∪ s'
  have t : Tendsto (fun i => ∑ m ∈ E, L i (k m i) (k' m i)) U.f (𝓝 0) := by
    simpa using tendsto_finsetSum E (fun m _ => coupons m _ _ (x m) (x' m))
  filter_upwards [bal,t.eventually (gt_mem_nhds p),
    e E Finset.subset_union_left,e' E Finset.subset_union_right] with i h z g g'
  calc
    _ ≤ _ := h.change _ _ _ _
    _ < (ε / 3) + (ε / 3 + ε / 3) :=
      add_lt_add_of_lt_of_le ((h.sup E _ _).trans_lt z) (add_le_add g g')
    _ = ε := by ring

omit [VelocityKit] in
lemma file_down {u : ∀ i, P d A i} {v : ∀ i, P d W i}
    {H : I → WireSys B.N} {ρ : ∀ i, (H i).Emb o.sys}
    {ε δ : ℝ} (e : 3 * ε < δ) (w : Within d T W ρ v ε)
    (L : I → ℝ) (free : ∀ {η}, 0 < η → ∀ᶠ i in U.f, L i < η)
    (lift : ∀ᶠ i in U.f, ∀ z : B.Cuts S (H i) (glyph d W i),
       ∃ k : B.Cuts S (H i) (glyph d A i),
       rdist (u i) (ρ i k) / cost d T A B i ≤
         3 * (L i + rdist (v i) (ρ i z) / cost d T W B i)) :
    Within d T A ρ u δ := by
  have p : 0 < δ / 3 - ε := by linarith
  filter_upwards [free p, lift, w]
  rintro i l f ⟨z,hz⟩
  rw [rdist_comm] at hz
  refine (f z).imp fun k h => ?_
  rw [rdist_comm]
  exact h.trans_lt <| (mul_lt_mul_of_pos_left (add_lt_add l hz) (by norm_num)).trans_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Rasp
