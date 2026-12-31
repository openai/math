module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Ticket
public import OAI.ArithmeticGeometry.Langlands.Pack.Corner

/-!
# Symmetric and short tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track

open ArithmeticGeometry.Langlands
open Real Logic.Langlands.Pulse
open scoped Pointwise

structure Sample where
  V : Alphabet
  u : V → ℝ

def Sample.any : Sample := ⟨.ofFinite Unit, fun _ => 0⟩

open Classical in
def Sample.sym (W : Pack.Box ℝ) : Sample :=
  if _ : Nonempty W.pts then ⟨.ofFinite W.pts,Subtype.val⟩ else .any

namespace Bonus

def sym (W : Pack.Box ℝ) : Bonus :=
  ⟨(Sample.sym W).V,(Sample.sym W).u,W.carrier⟩

private lemma contains {W : Pack.Box ℝ} (h : W.Valid) :
    W.carrier ⊆ W.carrier + W.carrier :=
  fun x hx => ⟨x,hx,0,h.zero,add_zero x⟩

private lemma repeated {W : Pack.Box ℝ} (h : W.Valid) :
    W.carrier + W.carrier ⊆ (64:ℕ) • W.carrier := by
  have m : Monotone (fun n : ℕ => n • W.carrier) := by
    apply monotone_nat_of_le_succ
    intro n
    change n • W.carrier ⊆ (n+1) • W.carrier
    rw [succ_nsmul]
    exact fun x hx => ⟨x,hx,0,h.zero,add_zero x⟩
  rw [← two_nsmul]
  exact m (by decide : 2 ≤ 64)

lemma thin_zero {W : Pack.Box ℝ} (h : W.Valid) (p : ℝ) (D : Set ℝ) :
    W.Thin p W.err 0 D := by
  obtain ⟨t,ht,sub⟩ := h.double
  intro v s _
  suffices v ⊆ t from (Nat.cast_le.mpr (Finset.card_le_card this)).trans ht
  intro x hx
  obtain ⟨b,hb,_,⟨a,_,rfl⟩,rfl⟩ := s hx
  apply sub; apply repeated h; apply contains h; simpa


lemma sym_good {W : Pack.Box ℝ} (h : W.Valid) : (sym W).Good W.m W.err := by
  let : Nonempty W.pts := ⟨⟨0,h.zero⟩⟩
  obtain ⟨t,ht,sub⟩ := h.double
  have sub' := (repeated h).trans sub
  unfold sym Sample.sym
  rw [dite_eq_left this]
  refine ⟨Subtype.val_injective,Subtype.property,fun x => h.bound _ x.property,?_,
    t,sub',?_⟩
  · change log (Nat.card W.pts) ≤ _
    rw [Nat.card_eq_finsetCard]
    refine (log_le_iff_le_exp ?_).mpr (le_trans ?_ ht)
    · exact lt_of_lt_of_le (exp_pos _) h.size
    · exact_mod_cast Finset.card_le_card ((contains h).trans sub')
  · refine ht.trans ?_
    change _ ≤ _ * (Nat.card W.pts : ℝ)
    rw [Nat.card_eq_finsetCard,show W.m + W.err = 2*W.err + (W.m-W.err) by ring,exp_add]
    exact mul_le_mul_of_nonneg_left h.size (exp_pos _).le

def short (N : ℕ) (θ : ℝ) : Bonus where
  set := Pack.shortSet N θ
  V := haveI : NeZero (max N 1) := ⟨by omega⟩; .ofFinite (Fin (max N 1))
  u i := θ * i.val

lemma short_le {N : ℕ} {θ : ℝ} (hN : 0 < N) (v) :
    |(short N θ).u v| ≤ |θ| * N := by
  let i : Fin (max N 1) := v
  change |θ * i.val| ≤ _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (i.val:ℝ))]
  gcongr; omega

lemma short_good {W : Pack.Box ℝ} {N : ℕ} {θ : ℝ}
    (h : W.Valid) (hN : 0 < N) (size : log N ≤ W.m)
    (hne : θ ≠ 0) (small : |θ| * N ≤ 1) :
    (short N θ).Good W.m W.err := by
  classical
  have card : Nat.card (short N θ).V = N := by
    change Nat.card (Fin _) = _
    simp [show max N 1 = N by omega]
  refine ⟨?_,?_,fun v => (short_le hN v).trans small,?_,?_⟩
  · intro (i : Fin (max N 1)) (j : Fin (max N 1)) e
    exact Fin.ext (Nat.cast_injective (R:=ℝ) (mul_left_cancel₀ hne e))
  · intro (i : Fin (max N 1))
    exact ⟨⟨i.val, by omega⟩, rfl⟩
  · rw [card]; linarith [h.slack]
  · refine ⟨(Finset.range (2*N)).image (fun i : ℕ => θ*i), ?_, ?_⟩
    · rintro _ ⟨_, ⟨i,rfl⟩, _, ⟨j,rfl⟩, rfl⟩
      apply Finset.mem_image.mpr
      exact ⟨i.val+j.val, Finset.mem_range.mpr (by omega), by rw [Nat.cast_add,mul_add]⟩
    · rw [card]
      refine le_trans (b:=(2:ℝ)*N) ?_ (mul_le_mul_of_nonneg_right
        (by linarith [h.slack,add_one_le_exp (2*W.err)]) (by positivity))
      exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_range _)

end Bonus
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
