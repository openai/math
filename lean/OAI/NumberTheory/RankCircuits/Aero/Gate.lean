module

public import OAI.NumberTheory.RankCircuits.Aero.Rig

/-! # Partitioning a block -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Inner

variable (d : Inner K L) (i : d.State S) (M : Mesh) {z : Sensor K α}

abbrev Gate (n : ℕ) := Option (Fin n)

abbrev Bin (n : ℕ) := Gate n × Gate n

def gate (n : ℕ) (m x : ℝ) : Gate n :=
  if h : ⌊x/m⌋₊ < n then some ⟨_,h⟩ else none

lemma sound {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) {j : Fin n}
    (e : gate n m x = some j) : cut m j ≤ x + m ∧ x ≤ cut m j := by
  unfold gate at e
  split at e <;> cases e
  unfold cut
  have lo := (le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg hx hm.le))
  have hi := (div_le_iff₀ hm).mp (Nat.lt_floor_add_one (x/m)).le
  dsimp
  constructor <;> linarith

lemma overflow {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x)
    (e : gate n m x = none) : m * n ≤ x := by
  unfold gate at e
  split at e
  · cases e
  rename_i h
  rw [mul_comm,← le_div_iff₀ hm]
  exact (Nat.cast_le.mpr (not_lt.mp h)).trans (Nat.floor_le (div_nonneg hx hm.le))


def gateLane (z : Sensor K α) (u : Fin n → ℕ) :=
  gate n (M.step z) (weight u / i.t)

def accept (z : Sensor K α) (b : Bin n) (x : (d.block i z n).X) : Prop :=
  (d.gateLane i M z x.1, d.gateLane i M z x.2) = b

def piece (z : Sensor K α) (b : Bin n) (x : (d.block i z n).X) :=
  if d.accept i M z b x then (d.block i z n).val x else 0

lemma piece_sum (z : Sensor K α) (x : (d.block i z n).X) :
    (d.block i z n).val x = ∑ b, d.piece i M z b x := by
  classical
  symm
  let key := (d.gateLane i M z x.1, d.gateLane i M z x.2)
  rw [Finset.sum_eq_single_of_mem key (Finset.mem_univ _)]
  · exact ite_eq_left rfl
  · intro b _ hb
    exact ite_eq_right (Ne.symm hb)

abbrev patch (z : Sensor K α) (b : Bin n) :=
  mint (d.market i) (replace (d.block i z n) (d.piece i M z b))


lemma patch_le {b : Bin n} {E : Device S.Site ((Fin n → α) → L)}
    (f : (d.block i z n).X → E.X)
    (hl : (d.block i z n).loc.Local E.loc f)
    (h : ∀ x, d.accept i M z b x →
       (d.block i z n).val x = E.val (f x) ∧
       (d.block i z n).w x ≤ E.w (f x)) :
    d.patch i M z b ≤ mint _ E := by
  refine via (le_mul f (fun x => if d.accept i M z b x then 1 else 0) hl ?_ ?_ ?_)
  · rcases b with ⟨j,k⟩
    simp only [accept,Prod.mk.injEq]
    simp_rw [show ∀ (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)],
      (if p ∧ q then (1:L) else 0) = (if p then 1 else 0) * (if q then 1 else 0) by
        intros p q _ _ _
        by_cases hp : p <;> simp [hp]]
    exact Layout.Pure.mul (Layout.At.pure (fun _ _ e => by rw [e.1 rfl]))
      (Layout.At.pure (fun _ _ e => by rw [e.2 rfl]))
  · intro x
    split
    · rename_i a; simpa [piece,a] using (h x a).1
    · rename_i a; simp [piece,a]
  · intro x
    split
    · rename_i a; simpa using (h x a).2
    · simp

def clip (m : ℝ) (u : Fin n → ℕ) : Batch n m :=
  if h : weight u ≤ max 0 m then ⟨u,h⟩ else 0

lemma clip_ok {m : ℝ} (u : Fin n → ℕ) (h : weight u ≤ m) :
    (clip m u).val = u := by simp [clip,h.trans (le_max_right 0 _)]

def gapDrag (M : Mesh) (z : Sensor K α) :=
  drag z (M.step z) (M.step z)


lemma patch_good (hz : 0 ≤ z.size) (j k : Fin n) :
    d.patch i M z (some j, some k) ≤
      packet _ d.σ M i.t z (some (j,k)) +
      coin (n * (ideal i.t z - d.trim i z) + gapDrag M z) := by
  rw [packet,wave,post,← mint_bonus,← mint_bonus]
  refine d.patch_le i M (fun x => (clip _ x.1, clip _ x.2))
    (fun _ _ _ h => ⟨fun e => congrArg (clip _) (h.1 e), fun e => congrArg (clip _) (h.2 e)⟩) ?_
  intro x a
  have ht := d.tpos i
  obtain ⟨p,q⟩ := Prod.mk.inj a
  obtain ⟨j1,j2⟩ := sound (M.step_pos z) (div_nonneg (weight_nn _) ht.le) p
  obtain ⟨k1,k2⟩ := sound (M.step_pos z) (div_nonneg (weight_nn _) ht.le) q
  constructor
  · simp [cutP,cutM,clip_ok _ ((div_le_iff₀ ht).mp j2),clip_ok _ ((div_le_iff₀ ht).mp k2)]
    rfl
  · have h := drag_mono hz j1 k1
    simp [debit_eq,tick,units,cutP,cutM,gapDrag]
    unfold drag at *
    linear_combination h

def half (z : Sensor K α) : Sensor K α := {z with band :=
  ⟨z.band.a/2, z.band.b/2, half_pos z.band.pos, by linarith [z.band.lt]⟩}

def shadow (M : Mesh) (z : Sensor K α) :=
  M.step z * z.band.a * z.size / 2


lemma drag_tail (hz : 0 ≤ z.size) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : M.step z * n ≤ x ∨ M.step z * n ≤ y) :
    drag (half z) x y + n * shadow M z ≤ drag z x y := by
  have g : M.step z * n ≤ x+y := by rcases h with h|h <;> linarith
  have ha := mul_nonneg z.band.pos.le hz
  have hb := mul_nonneg hy hz
  dsimp [drag,half,shadow]
  linear_combination (z.band.a*z.size/2) * g + (y*z.size/2) * z.band.lt.le

variable [Finite α] [Nonempty α]


def surplus (z : Sensor K α) :=
  shadow M z - (d.trim i (half z) - d.trim i z + d.spill i z)


lemma patch_bad (hz : 0 ≤ z.size) (b : Bin n)
    (h : b.1 = none ∨ b.2 = none) :
    d.patch i M z b ≤
      mint _ (d.block i z n) + coin (-(n * d.surplus i M z)) := by
  let c : ℝ := -(n * d.surplus i M z) - n * d.spill i z
  calc
    _ ≤ mint _ (d.block i (half z) n) + coin c := ?_
    _ ≤ _ := ?_
  · rw [← mint_bonus]
    refine d.patch_le i M id (fun _ _ _ => id) ?_
    intro x a
    refine ⟨rfl,?_⟩
    unfold accept at a
    rw [← a] at h
    have hx := div_nonneg (weight_nn x.1) (d.tpos i).le
    have hy := div_nonneg (weight_nn x.2) (d.tpos i).le
    have g := drag_tail M hz hx hy
      (h.imp (overflow (M.step_pos z) hx) (overflow (M.step_pos z) hy))
    simp [c,surplus]
    linear_combination g
  · have h0 : 0 ≤ (half z).size := hz
    have g := (d.lens_le i h0).trans (d.decode_lens i (z:=z) hz)
    rw [mint_block,mint_block]
    refine (add_le_add (repeatBy_le g) le_rfl).trans_eq ?_
    rw [map_add, repeatBy_coin,Fintype.card_fin,add_assoc,← map_add]
    rw [show (n:ℝ) * d.spill i z + c = -((n:ℝ) * d.surplus i M z) from add_sub_cancel ..]

lemma pair_supp {R X Y : Type} {p q : R} {s : Finset R} (hp : p ∈ s) (hq : q ∈ s) :
    (pair (X:=X) (Y:=Y) p q).supp ⊆ s :=
  (Layout.supp_prod ..).trans (Set.union_subset
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hp))
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hq)))


lemma lens_hunt (hz : 0 ≤ z.size) {s : Finset S.Site}
    (hp : S.core z.plus ∈ s) (hq : S.core z.minus ∈ s) {c r : ℝ}
    (hr : i.price.width s * Real.log (Fintype.card (Bin n)) < r)
    (hgood : n * (ideal i.t z - d.trim i z) + gapDrag M z ≤ c-r)
    (hbad : r ≤ n * d.surplus i M z) :
    Hunt s (repeatBy (Fin n) (d.lens i z))
      (Set.range (packet (d.market i) d.σ M i.t z)) c := by
  rw [← mint_block]
  refine hunt_fragments (d.price i) ⟨_,hp⟩ (d.block i z n) (pair_supp hp hq)
    (d.piece i M z) (d.piece_sum i M z) hr _ ?_
  intro b
  by_cases h : b.1 = none ∨ b.2 = none
  · exact .inr ((d.patch_bad i M hz b h).trans (add_le_add le_rfl (coin_mono (neg_le_neg hbad))))
  rcases b with ⟨_|j,_|k⟩
  · simp at h
  · simp at h
  · simp at h
  left
  refine ⟨_,⟨some (j,k),rfl⟩, ?_, (d.patch_good i M hz j k).trans
    (add_le_add le_rfl (coin_mono hgood)), ?_⟩
  · exact Here.add ⟨_,rfl,pair_supp hp hq⟩ (here_coin _)
  · change ∃ fee, _ ≤ mint (d.market i) _ + _
    rw [mint_block]
    exact ⟨_,d.packet_upper i M hz _⟩
