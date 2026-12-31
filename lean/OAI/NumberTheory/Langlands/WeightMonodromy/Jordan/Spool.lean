module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Engine
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Realization
public import OAI.NumberTheory.Langlands.Tile.Word
import OAI.ArithmeticGeometry.Langlands.Codec.Carries
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Capacity
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Level

/-!
# Loading tapes

Constructing reels and tapes from single and mixed words. Also the
normalized size bound and the subsequence principle.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands Combinatorics.Langlands SetTheory.Langlands

open _root_.Filter NumberField

variable {d : Dial} {S : Spindle}

theorem Growth.modest {t : Tape S d} (h : Growth t.pad d.n) : Modest t.paper := by
  rw [Modest, t.pad.entropy]
  obtain ⟨c, hc⟩ := h
  exact d.cost_limited (f := fun _ => _) (fun _ => log_card_nonneg _) c hc

def Reduction.id (P : Pad) : Reduction P P where
  map _ := AddMonoidHom.id _
  surj _ := Function.surjective_id
  atIndex _ := Equiv.refl _
  unit := rfl

theorem Realization.small {p : Permit} (hp : Realization p)
    {t : Tape S d} {a b : Run} (k : Cord a b)
    (h : ∀ j, p (d.n j) (k j)) (hg : Growth t.pad d.n) :
    ∃ G, Nonempty (SmallNet G t.pad a) := by
  have hg' : Growth t.pad (fun j => 2 ^ d.n j) := by
    obtain ⟨c, hc⟩ := hg
    refine ⟨max c 0, fun j => (hc j).trans (mul_le_mul (le_max_left ..) ?_
      (by positivity) (le_max_right ..))⟩
    exact_mod_cast Nat.le_of_lt Nat.lt_two_pow_self
  obtain ⟨G, X, _⟩ := hp k h hg hg' (.id _)
  exact ⟨G, ⟨X⟩⟩

def Digit (d : Dial) (e : ℕ → Reel S) : Prop :=
  ∀ j, digitLoss (d.κ j → (e j).W) ≤ Nat.card (d.κ j)

private theorem repeats (e f : Reel S) :
    ∃ k : ℕ+, digitLoss (Fin k → e.W) ≤ Nat.card (Fin k) ∧
      digitLoss (Fin k → f.W) ≤ Nat.card (Fin k) := by
  let D := max (digitLoss e.W) (digitLoss f.W)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * D)
  have hD : 1 ≤ D := (one_le_digitLoss _).trans (le_max_left ..)
  have hk0 : 0 < (k : ℝ) := by linarith
  let : NeZero k := ⟨(show 0 < k by exact_mod_cast hk0).ne'⟩
  have aux (g : Reel S) (hg : digitLoss g.W ≤ D) :
      digitLoss (Fin k → g.W) ≤ Nat.card (Fin k) := by
    apply digitLoss_fun_le.trans
    rw [Nat.card_fin]
    have h := Real.log_le_sub_one_of_pos (x := k / 2) (by positivity)
    rw [Real.log_div hk0.ne' (by norm_num)] at h
    linarith [Real.log_le_sub_one_of_pos (x := 2) (by norm_num)]
  exact ⟨⟨k, Nat.pos_of_neZero _⟩, aux _ (le_max_left ..), aux _ (le_max_right ..)⟩

theorem subsequence (pages : TwoChainPages)
    {P : ℕ → Prop} (Bad : ℕ → Type*) (bad : ∀ n, ¬ P n → Nonempty (Bad n))
    (e f : ∀ n, Bad n → Reel S)
    (never : ∀ (d : Dial) (x : ∀ j, Bad (d.n j)),
      Digit d (fun j => e _ (x j)) → Digit d (fun j => f _ (x j)) → False) :
    ∀ᶠ n in atTop, P n := by
  rw [eventually_atTop]
  by_contra! hn
  choose n hn hp using fun j => hn (max 2 j)
  let x j := (bad _ (hp j)).some
  choose k he hf using fun j => repeats (e _ (x j)) (f _ (x j))
  have h : Tendsto n atTop atTop :=
    tendsto_atTop_mono (f := id) (fun j => (le_max_right ..).trans (hn j)) tendsto_id
  exact never ⟨n, fun j => (le_max_left ..).trans (hn j), h, k, pages⟩ x he hf

private theorem vec_split {R L : Type} [AddCommGroup R] [Finite R]
    [AddCommGroup L] [Module.Free ℤ L]
    (ι : Type) [Fintype ι] (π : L →+ R) (s : R → L) (sec : Function.RightInverse s π)
    {m : ℕ} (hm : 0 < m) (h : FewAdd m s) :
    SplitCost (ι → R) (Real.log (↑(64 * (∏ _ : ι, m)^7 : ℕ))) := by
  let f : (ι → L) →+ (ι → R) :=
    AddMonoidHom.pi fun i => π.comp (Pi.evalAddMonoidHom _ i)
  apply splitCost_of_section f (fun x i => s (x i)) (fun x => funext fun _ => sec _)
    (Finset.prod_pos fun _ _ => hm)
  exact FewAdd.pi (fun i => h.precomp (Pi.evalAddMonoidHom _ i))

variable {E : Type} [Field E] [NumberField E]
variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {L : Type} [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
variable {ι : Type} [Fintype ι] [Nonempty ι]

abbrev spindle (c : Codec E K) (g : Codec E L) (v : Finset ι) : Spindle :=
  { E, K, L, c, d := g, ι, v }

omit [Fintype ι] [Nonempty ι] in
lemma mask_idem (R : Type) [CommRing R] (v : Finset ι) :
    mask v * mask v = (mask v : ι → R) := by
  funext i
  simp only [mask, Pi.mul_apply]
  split <;> simp

omit [Fintype ι] [Nonempty ι] in
lemma map_mask {R L : Type} [CommRing R] [CommRing L]
    (π : R →+* L) (v : Finset ι) (i) :
    π (mask v i) = mask v i := by
  simp only [mask]
  split <;> simp

namespace Two

variable (c : Codec E K) (v : Finset ι)

lemma aligned {p l} (h : p ≤ l) : Aligned c (c.red l) (Tile.word c h) :=
  ⟨c.reduce_red h, fun _ => rfl⟩

abbrev reel {t s l : ℕ} (ht : t ≤ s) (hs : s ≤ l) : Reel (spindle c c v) where
  R := Word K l
  red := c.red l
  o := t
  p := s
  le := ht
  s := l - s
  other := l - t
  lo := Tile.word c (ht.trans hs)
  hi := Tile.word c hs
  lo_ok := aligned c _
  hi_ok := aligned c _
  chain := Word.reduce_reduce ht hs
  pass := mask v
  idem := mask_idem _ _
  pass_tail := map_mask _ _

variable {t s l : ℕ → ℕ} (ht : t ≤ s) (hs : s ≤ l)
variable (hd : Digit d (fun j => reel c v (ht j) (hs j)))
variable {C : ℕ} (hb : ∀ j, s j ≤ C * d.n j)

omit [Nonempty ι] in
theorem split (c : Codec E K) (ι : Type) [Fintype ι] (l : ℕ → ℕ) :
    ∃ B, ∀ j, SplitCost (ι → Word K (l j)) B :=
  ⟨_, fun j => vec_split ι (c.red (l j)).toAddMonoidHom c.τ c.red_τ c.carry_pos
    (c.fewAdd_τ _)⟩

abbrev tape : Tape (spindle c c v) d where
  atReel j := reel c v (ht j) (hs j)
  digit := hd
  split := split c ι l
  bound := ⟨C, fun j => by change (s j : ℝ) ≤ _; exact_mod_cast hb j⟩

lemma growth {m : ℕ → ℕ} (h : ∀ j, l j ≤ C * m j) :
    Growth (tape c v ht hs hd hb).pad m := by
  refine ⟨Nat.card ι * pitch c * C, fun j => ?_⟩
  change Real.log (Nat.card (ι → Word K (l j))) ≤ _
  rw [log_card_fun, pitch_card c, ← mul_assoc, mul_assoc _ (C : ℝ)]
  have := pitch_pos c
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h j) (by positivity)

end Two

namespace Mix

lemma aligned (t s) : Aligned S.c (red S.c S.d) (Tile.pair S.c S.d t s) :=
  ⟨fun _ => rfl, fun x => Prod.ext (S.c.red_τ x).symm rfl⟩

lemma reverse (t s) : Aligned S.d (red S.c S.d) (Tile.pairRev S.c S.d t s) :=
  ⟨fun _ => rfl, fun x => Prod.ext rfl (S.d.red_τ x).symm⟩

abbrev reel (u : Finset S.ι) (t s : ℕ) : Reel S where
  R := Mix S.K S.L t s
  red := red S.c S.d
  o := t
  p := t
  le := le_rfl
  s := s
  other := s
  lo := Tile.pair S.c S.d t s
  hi := Tile.pair S.c S.d t s
  lo_ok := aligned ..
  hi_ok := aligned ..
  chain _ := Word.reduce_refl _
  pass := pass u S.v
  idem := funext fun i => Prod.ext (congrFun (mask_idem _ u) i) (congrFun (mask_idem _ S.v) i)
  pass_tail _ := rfl

structure ReelSeq (S : Spindle) (d : Dial) where
  u : Finset S.ι
  t : ℕ → ℕ
  s : ℕ → ℕ
  C : ℕ
  ht : ∀ j, t j ≤ C * d.n j
  hs : ∀ j, s j ≤ C * d.n j
  digit : Digit d (fun j => reel u (t j) (s j))

namespace ReelSeq

variable (μ : ReelSeq S d)

theorem split :
    ∃ c, ∀ j, SplitCost (S.ι → Mix S.K S.L (μ.t j) (μ.s j)) c := by
  refine ⟨_, fun j => vec_split S.ι
    ((S.c.red (μ.t j)).toAddMonoidHom.prodMap (S.d.red (μ.s j)).toAddMonoidHom)
    (fun x => (S.c.τ x.1, S.d.τ x.2)) (fun x => Prod.ext (S.c.red_τ _) (S.d.red_τ _))
    (mul_pos S.c.carry_pos S.d.carry_pos) ?_⟩
  exact ((S.c.fewAdd_τ _).precomp (AddMonoidHom.fst _ (Word S.L (μ.s j)))).pair
    ((S.d.fewAdd_τ _).precomp (AddMonoidHom.snd (Word S.K (μ.t j)) _))

abbrev reelAt (j) := reel μ.u (μ.t j) (μ.s j)

abbrev tape : Tape S d where
  atReel := μ.reelAt
  digit := μ.digit
  split := μ.split
  bound := ⟨μ.C, fun j => by change (μ.t j : ℝ) ≤ _; exact_mod_cast μ.ht j⟩

lemma growth : Growth μ.tape.pad d.n := by
  refine ⟨Nat.card S.ι * (pitch S.c + pitch S.d) * μ.C, fun j => ?_⟩
  change Real.log (Nat.card (S.ι → Word S.K (μ.t j) × Word S.L (μ.s j))) ≤ _
  rw [log_card_fun, log_card_prod, pitch_card S.c, pitch_card S.d,
    mul_assoc, mul_assoc, add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (by exact_mod_cast μ.ht j) (pitch_pos S.c).le)
    (mul_le_mul_of_nonneg_left (by exact_mod_cast μ.hs j) (pitch_pos S.d).le)) (by positivity)

lemma small : SmallScale μ.tape := ⟨fun _ => rfl, μ.growth.modest⟩

end ReelSeq
end Mix

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Mix

variable {S : Spindle} {d : Dial}

def Balanced (μ : ReelSeq S d) : Prop :=
  (∀ j, d.n j ≤ μ.C * μ.t j) ∧
  (∀ j, S.c.base ^ μ.t j ≤ μ.C * S.d.base ^ μ.s j) ∧
  (∀ j, S.d.base ^ μ.s j ≤ μ.C * S.c.base ^ μ.t j)

abbrev Survey (μ : ReelSeq S d) {a : Run} (p : Program μ.tape a) (m : ℕ)
    (A B J : Type) [Fintype A] [Fintype B] :=
  ∀ j, RankRequest S.c S.d μ.u S.v (d.n j) p.k m (p.calls j) A B J

def RankWin : Prop :=
  ∀ {S : Spindle} {d : Dial} (μ : ReelSeq S d), Balanced μ →
    ∀ {a : Run} (p : Program μ.tape a)
      {T : Tube.{0}} {X : Late T μ.tape.pad a}, X.Matched →
      ∀ {z n ρ}, p.Won X z n ρ →
        ∀ {m}, 0 < m → ∀ {A B J : Type} [Fintype A] [Fintype B] [Fintype J],
          Survey μ p m A B J → Fintype.card A ≤ Fintype.card B

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Mix
