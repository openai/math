module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Physical
import OAI.NumberTheory.Langlands.LatticeModifications.Calendar
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Listed

/-!
A narrower dust pool. Still enough in each stripe for calendar
capacity; bounded exponentially in the design level. Thus even the
entire pool size × width of one step goes to zero very strongly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply

open Filter
open scoped Topology

def Wick.amount (n : ℕ) : ℕ := 4 * (2 ^ n)^4

def Wick.ceiling (n : ℕ) : ℕ := 4 * (2 ^ n)^8

def Token.wick (t : Token) : Bool := t.idx < Wick.amount t.addr.n

theorem Wick.base (n : ℕ) : 4*(n+1) ≤ amount n := by
  apply Nat.mul_le_mul_left
  exact (show n+1 ≤ 2^n from Nat.lt_two_pow_self).trans
    (le_self_pow₀ (Nat.two_pow_pos n) (by decide))

theorem Wick.striped (n : ℕ) : n^3 * 2^n ≤ amount n := by
  unfold amount
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide))
  rw [pow_succ (2^n) 3]
  gcongr
  exact Nat.lt_two_pow_self.le

theorem Wick.rate (k : ℕ) :
    Tendsto (fun n => ((Wick.ceiling n : ℝ) * ((n:ℝ)+1)^k * ((mesh n:ℝ) + thin n)))
      atTop (𝓝 0) := by
  have p n : (0:ℝ) ≤ mesh n ∧ (0:ℝ) ≤ thin n := by
    unfold mesh thin
    constructor <;> positivity
  have r := (Real.summable_pow_div_factorial ((2:ℝ)^(8+k))).tendsto_atTop_zero.const_mul 8
  rw [mul_zero] at r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
    (.of_forall fun n => mul_nonneg (by positivity) (add_nonneg (p n).1 (p n).2))
    (.of_forall fun n => ?_)
  calc
    _ ≤ ((Wick.ceiling n : ℝ) * ((2:ℝ)^n)^k * ((mesh n:ℝ) + mesh n)) :=
      mul_le_mul
        (by gcongr; exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self))
        (add_le_add le_rfl (by exact_mod_cast Calendar.thin_small n))
        (add_nonneg (p n).1 (p n).2) (by positivity)
    _ = _ := by
      unfold mesh ceiling
      push_cast
      rw [pow_right_comm (2:ℝ) (8+k) n]
      ring

open Finset

theorem Wick.count {n : ℕ} {T : Tray} {A : Tokens} {F : Face}
    (tickets : ∀ p ∈ T, p.shape = F ∧ p.draft.n = n ∧ p.name ≤ n)
    (few : F.slots.card ≤ n+1) (incl : A ⊆ T.kit.tokens)
    (allWick : ∀ t ∈ A, t.wick = true ∧ ∃ G, t.kind = .dust G) :
    A.card ≤ Wick.ceiling n := by
  let r := range (n+1)
  let s := r ×ˢ r ×ˢ r ×ˢ F.slots ×ˢ (range (amount n))
  let f : ℕ × ℕ × ℕ × ℕ × ℕ → Token := fun (k,b,j,z,i) =>
    Lane.dust ⟨n,k,F⟩ b j z i
  have sub : A ⊆ s.image f := by
    intro t h
    obtain ⟨p,hp,x⟩ := Tray.tokens_iff.mp (incl h)
    obtain ⟨rfl, rfl, hr⟩ := tickets p hp
    obtain ⟨w,G,g⟩ := allWick t h
    have wi : t.idx < amount p.lane.n := by
      simpa [Token.wick,x.n] using w
    exact mem_image.mpr ⟨(p.name,t.addr.batch,t.addr.role,t.slot,t.idx),by
      simp only [s,r,mem_product,mem_range]
      exact ⟨Nat.lt_succ_iff.mpr hr,Nat.lt_succ_iff.mpr x.batch,Nat.lt_succ_iff.mpr x.role,x.slot,wi⟩,by
      rcases t with ⟨⟨a,k,b,j⟩,z,c,i⟩
      obtain rfl : a = _ := x.n
      obtain rfl : k = _ := x.name
      obtain rfl : c = _ := g
      obtain rfl : G = p.lane.shape.onSlots {z} := (x.dust rfl).1
      rfl⟩
  have h : n+1 ≤ 2^n := Nat.lt_two_pow_self
  apply (card_le_card sub).trans
  apply card_image_le.trans
  simp only [s,r,card_product,card_range]
  calc
    _ ≤ 2^n * (2^n * (2^n * (2^n * amount n))) := by
      gcongr
      exact few.trans h
    _ = _ := by unfold amount ceiling; ring

def Wick.pool (A : Tokens) : Prop :=
  ∀ t ∈ A, t.wick = true ∨ ∀ G, t.kind ≠ .dust G

theorem Wick.pool.mono {A B} (p : Wick.pool A) (s : B ⊆ A) : Wick.pool B :=
  fun _ e => p _ (s e)

end OAI.NumberTheory.Langlands.LatticeModifications.Supply
