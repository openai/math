module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossTrack

/-!
# Product chord

Chord interpolation passes to products of tracks.
The finite flag calculation is modular; it needs no distributivity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


private lemma fly {L : Type*} [Lattice L] [OrderBot L] [IsModularLattice L]
    {u : L} (f g : ℕ → L) (hf : Monotone f) (hg : Antitone g)
    (n : ℕ) (hf0 : f 0 = ⊥) (hgn : g n = ⊥)
    (h : ∀ k, u ≤ f k ⊔ g k)
    (P : L → Prop) (pb : P ⊥) (ps : ∀ a b, P a → P b → P (a ⊔ b))
    (hp : ∀ k, k < n → P (g k ⊓ f (k+1))) :
    ∃ c, u ≤ c ∧ P c := by
  have run : ∀ k ≤ n, ∃ c, u ≤ c ⊔ g k ∧ c ≤ f k ∧ P c := by
    intro k hk
    induction k with
    | zero => exact ⟨⊥, hf0 ▸ h 0, bot_le, pb⟩
    | succ k ih =>
      obtain ⟨c, hc, cf, p⟩ := ih (by omega)
      have cf' := cf.trans (hf (Nat.le_succ k))
      refine ⟨_, ?_, sup_le cf' inf_le_right, ps _ _ p (hp _ hk)⟩
      refine ((le_inf hc (h (k+1))).trans
        (sup_inf_le_assoc_of_le _ (cf'.trans le_sup_left))).trans ?_
      rw [sup_assoc]
      exact sup_le_sup le_rfl (inf_sup_le_assoc_of_le _ (hg (Nat.le_succ k)))
  obtain ⟨_, hle, -, p⟩ := run n le_rfl
  rw [hgn, sup_bot_eq] at hle
  exact ⟨_, hle, p⟩

namespace Aerial.Pairing

open CategoryTheory.Langlands

open scoped Ac Topology
open Filter Depths

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)]
  [∀ i, LocalCore (C i)] {X Y Z : Aerial C} {v : Viewport U}
  {x : ℝ → X.Pic v} {y : ℝ → Y.Pic v}


private lemma splitFilm {w} {c p q} (hc : Y.Film v w c)
    (le : c ≤ p ⊔ q) (h : Y.Film v w p ∨ Y.Film v w q) :
    ∃ a b, a ≤ p ∧ b ≤ q ∧ Y.Film v w a ∧ Y.Film v w b ∧ c ≤ a ⊔ b := by
  rcases h with hp | hq
  · exact ⟨_, _, le_rfl, inf_le_left, hp, ((hp.sup hc).sub inf_le_right),
      (le_inf le le_sup_right).trans (sup_inf_le_assoc_of_le _ le_sup_left)⟩
  · exact ⟨_, _, inf_le_right, le_rfl, ((hq.sup hc).sub inf_le_left), hq,
      (le_inf le_sup_right le).trans (inf_sup_le_assoc_of_le _ le_sup_left)⟩

variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))] (e : Pairing X Y Z)

variable {x₀ x₁ : ℝ → X.Pic v} {y₀ y₁ : ℝ → Y.Pic v}

lemma chord (hx : Track x) (hx₀ : Track x₀) (hx₁ : Track x₁)
    (hy : Track y) (hy₀ : Track y₀) (hy₁ : Track y₁)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b=1)
    (fx : ∀ u v, x (a*u+b*v) ≤ x₀ u ⊔ x₁ v)
    (fy : ∀ u v, y (a*u+b*v) ≤ y₀ u ⊔ y₁ v)
    (u t : ℝ) :
    e.duo x y (a*u+b*t) ≤ e.duo x₀ y₀ u ⊔ e.duo x₁ y₁ t := by
  refine (e.track_duo hx hy).le fun δ hd => ?_
  let p := a*u+b*t-δ
  let s (n : ℕ) := -u / b + n * δ
  let F (k : ℕ) := u + b * s k - δ
  let G (k : ℕ) := t - a * s k - δ
  have f₀ : F 0 ≤ 0 := by
    simp only [F, s, Nat.cast_zero, zero_mul, add_zero, mul_div_cancel₀ _ hb.ne']
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((t / a - (-u / b)) / δ)
  have gn : G n ≤ 0 := by
    have le := (div_lt_iff₀ ha).mp
      (show t / a < s n by unfold s; linarith [(div_lt_iff₀ hd).mp hn])
    unfold G
    linarith
  have fm : Monotone F := by intro k j h; unfold F s; gcongr
  have gm : Antitone G := by intro k j h; unfold G s; gcongr
  have ch (k) : x p ≤ x₀ (F k) ⊔ x₁ (G k) := by
    rw [show p = a * F k + b * G k by
      unfold p F G; linear_combination δ * h]
    exact fx ..

  obtain ⟨w, hw, hp, hf, hg⟩ :
      ∃ w, 0 ≤ w ∧ p ≤ w ∧ F n ≤ w ∧ G 0 ≤ w :=
    ⟨max (max 0 p) (max (F n) (G 0)), by simp, by simp, by simp, by simp⟩
  let T := e.duo x₀ y₀ u ⊔ e.duo x₁ y₁ t
  let P (c) := X.Film v w c ∧ e.cross v w c (y w) ≤ T
  have yw := hy.film hw le_rfl
  rw [e.duo_stretch hx hy hw hp]
  suffices ∃ c, x p ≤ c ∧ P c by
    obtain ⟨c, hc, hc', le⟩ := this
    exact (e.mono hc' yw hc le_rfl).trans le
  refine fly (x₀ ∘ F) (x₁ ∘ G) (hx₀.mono.comp fm) (hx₁.mono.comp_antitone gm)
    n (hx₀.silence f₀) (hx₁.silence gn) ch P ?_ ?_ ?_
  · exact ⟨Film.bot, (e.bot_left yw).le.trans bot_le⟩
  · rintro c d ⟨hc, le⟩ ⟨hd', le'⟩
    refine ⟨hc.sup hd', ?_⟩
    rw [e.sup_left hc hd' yw]
    exact sup_le le le'
  · intro k hk
    have lo := (fm hk).trans hf
    have hi := (gm (Nat.zero_le k)).trans hg
    let c := x₁ (G k) ⊓ x₀ (F (k+1))
    have hc : X.Film v w c := (hx₁.film hw hi).sub inf_le_left
    refine ⟨hc, ?_⟩
    let i := w - b * s k
    let j := w + a * s k
    have ch' := fy i j
    rw [show a*i+b*j=w by unfold i j; linear_combination w * h] at ch'
    have or : i ≤ w ∨ j ≤ w := by
      rcases le_total 0 (s k) with h | h
      · exact Or.inl (sub_le_self _ (mul_nonneg hb.le h))
      · exact Or.inr (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ha.le h))
    obtain ⟨_, _, ha', hb', fa, fb, le⟩ := splitFilm yw ch'
      (or.imp (hy₀.film hw) (hy₁.film hw))
    refine (e.mono hc (fa.sup fb) le_rfl le).trans ?_
    rw [e.sup_right hc fa fb]
    refine sup_le_sup ((e.priced hx₀ hy₀ hw lo inf_le_right ha' fa).trans ?_)
      ((e.priced hx₁ hy₁ hw hi inf_le_left hb' fb).trans ?_)
    · apply (e.track_duo hx₀ hy₀).mono
      unfold F i s
      rw [Nat.cast_succ]
      have : b * δ ≤ δ := by
        simpa using mul_le_mul_of_nonneg_right (show b ≤ 1 by linarith only [h, ha]) hd.le
      linear_combination this
    · apply (e.track_duo hx₁ hy₁).mono
      unfold G j
      linear_combination hd.le

end Aerial.Pairing

end OAI.NumberTheory.Langlands.LatticeModifications
