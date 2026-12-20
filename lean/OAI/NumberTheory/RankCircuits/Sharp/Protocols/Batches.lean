module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Desk
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.PowerTag

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

variable {K : Type} [Field K]
variable {α I J : Type}

open Sharp
namespace Sharp.Batch

/-- Explicit lane type. -/
structure On (P : Setup F S) (K : Type) [Field K] (I : Type) where
  α : Type
  desk : Desk P α
  signal : α → I → 𝓞 K
  inj : Function.Injective signal

/-- Pack. -/
abbrev On.batch [Fintype I] [Nonempty I] (x : On P K I) : Batch P K :=
  ⟨x.α, x.desk, I, x.signal, x.inj⟩

/-- Unpack. -/
abbrev unpack (x : Batch P K) : On P K x.I := ⟨x.α, x.desk, x.signal, x.inj⟩

/-- Batch result with entropy and height bounds and per-lane tag propagation. -/
structure Out (x : Desk P α) (f : α → I → 𝓞 K) (entropy height : ℝ) (y : Batch P K) : Prop where
  carries (j : y.I) : ∃ i : I, x.Carries (fun a => f a i) y.desk (fun a => y.signal a j)
  support (a j) : ∃ a' i, y.signal a j = f a' i
  e : y.e = entropy
  h : y.h ≤ height

abbrev Copy (x : Batch P K) (y : Batch P K) := Out x.desk x.signal x.e x.h y

variable {x : Desk P α} {f : α → I → 𝓞 K}
variable {y : Batch P K} {entropy height : ℝ}

lemma Out.tagged [Spectrum.WAPI] [NumberField K] [IsGalois ℚ K]
    (h : Out x f entropy height y)
    {ι : K →+* F} {b : Band} {m : ℕ}
    (htag : ∀ i, PowerTag ι b m x (fun a => f a i)) : y.Tagged ι b m := by
  intro j
  obtain ⟨i, hi⟩ := h.carries j
  exact (htag i).carry hi

lemma Out.cube [NumberField K] (h : Out x f entropy height y) {w : ℝ}
    (hc : ∀ a i (σ : Arch K), |har σ (f a i)| ≤ Real.exp w / 2) : y.Cube w := by
  intro a j σ
  obtain ⟨a',i,eq⟩ := h.support a j
  rw [eq]
  exact hc a' i σ

variable [Grading P]

/-- Copies across J, laid out via e. -/
def spread [Fintype J] (x : Batch P K) (e : I ≃ x.I × J) : On P K I where
  α := J → x.α
  desk := Desk.pi (fun _ => x.desk)
  signal a i := x.signal (a (e i).2) (e i).1
  inj a b h := by
    funext j
    apply x.inj
    funext k
    simpa using congrFun h (e.symm (k, j))

lemma copy_spread [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (x : Batch P K) (e : I ≃ x.I × J) :
    x.Copy (x.spread e).batch := by
  have hj : (0:ℝ) < Fintype.card J := by positivity
  have hn : (x.spread e).batch.N = (Fintype.card J : ℝ) * x.N := by
    change (Fintype.card I : ℝ) = _
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_comm]
    rfl
  constructor
  · intro i
    exact ⟨_, (Desk.carry_pi (fun _ => x.desk) (e i).2).comp (fun a => x.signal a (e i).1)⟩
  · intro a i
    exact ⟨a (e i).2, (e i).1, rfl⟩
  · rw [Batch.e,Batch.e,hn]
    change (Desk.pi (fun _ : J => x.desk)).e / _ = _
    rw [Desk.e_pi, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_mul_left _ _ hj.ne']
  · rw [Batch.h,Batch.h,hn]
    apply (div_le_div_of_nonneg_right (Desk.ht_pi (fun _ : J => x.desk))
      (mul_pos hj x.N_pos).le).trans_eq
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_mul_left _ _ hj.ne']

lemma Tagged.harvest [Harvest P] [NumberField K] [IsGalois ℚ K] {x : Batch P K}
    {ι : K →+* F} {b : Band} {m : ℕ}
    (h : x.Tagged ι b m) : 0 ≤ x.excess b m := by
  let r : Unit → Entry K := fun _ => ⟨1,b,m⟩
  have sep : Separate r := fun _ _ ne => False.elim (ne (Subsingleton.elim _ _))
  have hhar := Harvest.highSub x.desk ι r sep x.signal (fun _ j => h j)
  rw [x.desk.H_inj x.inj] at hhar
  simp [DeskTheory.mu, r] at hhar
  unfold excess Batch.e Batch.h
  rw [div_eq_mul_inv (↑m * b.mu), mul_comm (↑m * b.mu), ← mul_div_assoc]
  exact sub_nonneg.mpr (div_le_div_of_nonneg_right hhar x.N_pos.le)

end Sharp.Batch

namespace DeskTheory

variable {x : Desk P α} {f : α → I → 𝓞 K}
variable [Fintype I] [Nonempty I]

/-- Obtain an unblocked batch for a signal. -/
lemma Desk.image_batch [Grading P] (x : Desk P α) (f : α → I → 𝓞 K) :
    ∃ y : Batch.On P K I,
      Batch.Out x f (x.H f / Fintype.card I) (x.ht / Fintype.card I) y.batch ∧
      x.Carries f y.desk y.signal ∧ ∀ b, ∃ a, y.signal b = f a := by
  obtain ⟨y,hy⟩ := Grading.image x f
  refine ⟨⟨_,y,Subtype.val,Subtype.val_injective⟩, ?_, hy.carry,
    fun ⟨_,a,h⟩ => ⟨a,h.symm⟩⟩
  constructor
  · intro i
    exact ⟨i,hy.carry.comp (fun s => s i)⟩
  · rintro ⟨_,a,h⟩ i
    exact ⟨a,i,congrFun h.symm i⟩
  · rw [← hy.e]
    rfl
  · exact div_le_div_of_nonneg_right hy.ht (show (0:ℝ) ≤ Fintype.card I from by positivity)

/-- Obtain a blocked batch at the reveal price, up to arbitrarily small error. -/
lemma Reveal.out (s : Reveal x f) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : Batch P K, Batch.Out x f (x.H f / Fintype.card I)
      (s.r / Fintype.card I + ε) y := by
  have hi : (0:ℝ) < Fintype.card I := by positivity
  let b := s.block (ε * Fintype.card I) (mul_pos hε hi)
  have hj : (0:ℝ) < Fintype.card b.I := by positivity
  let y : Batch P K := {
    α := _
    desk := b.y
    I := b.I × I
    signal := fun a i => (a i.1).val i.2
    inj := fun _ _ h => funext fun j =>
      Subtype.ext (funext fun i => congrFun h (j,i))
  }
  have hn : y.N = Fintype.card b.I * (Fintype.card I : ℝ) := by simp [Batch.N,y]
  refine ⟨y, ?_⟩
  constructor
  · intro i
    exact ⟨i.2,(b.carry i.1).comp (fun s => s i.2)⟩
  · intro a i
    obtain ⟨a',h⟩ := (a i.1).property
    exact ⟨a',i.2,congrFun h.symm i.2⟩
  · rw [Batch.e,hn]
    change b.y.e / _ = _
    rw [b.e,mul_div_mul_left _ _ hj.ne']
  · rw [Batch.h,hn]
    apply (div_le_div_of_nonneg_right b.ht (mul_pos hj hi).le).trans_eq
    rw [mul_div_mul_left _ _ hj.ne',add_div,mul_div_cancel_right₀ _ hi.ne']

end DeskTheory

end OAI.NumberTheory.RankCircuits
