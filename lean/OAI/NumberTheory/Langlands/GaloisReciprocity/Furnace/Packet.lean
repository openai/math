module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Sampler
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Blend

/-!
# Packets of weighted sights
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open Surface

variable {K : Sky} {S : Static} {F : Surface K S}
variable {A : Alphabet} {P : F.Plan A} {δ : ℝ}


structure Packet (κ : Type) (U W : Screen S) where
  e : κ → Sight U W
  weight : κ → ℝ

namespace Packet

variable {U W : Screen S} {κ : Type} [Fintype κ] (T : Packet κ U W)
variable {B : Alphabet}

def mass : ℝ := ∑ i, T.weight i * (T.e i).screen.rank

def left (x : U.Cut A) : ℝ :=
  ∑ i, T.weight i * rk ((T.e i).left.cut x)

def right (z : W.Cut A) : ℝ :=
  ∑ i, T.weight i * rk ((T.e i).right.cut z)

def mean (Z : W.Flag A) : ℝ :=
  ∑ i, T.weight i * ((T.e i).right.flag Z).mean

def trueObj (f : Port A B) (H : U.Flag A) (Z : W.Flag B) : ℝ :=
  ∑ i, T.weight i * aim (T.e i) f H Z

def tick (f : Port A B) (x : U.Cut A) (Z : W.Flag B) : ℝ :=
  ∑ i, T.weight i * Furnace.hit (T.e i) f x Z

theorem left_top : T.left (⊤ : U.Cut A) = T.mass := by simp [left,mass]

theorem right_top : T.right (⊤ : W.Cut A) = T.mass := by simp [right,mass]

/-- Weight normalization included. -/
structure Small (δ m : ℝ) : Prop where
  nonneg (i) : 0 ≤ T.weight i
  left {A : Alphabet} (x : U.Cut A) : |T.left x - m * rk x| ≤ δ^4 * m

variable {T} {m : ℝ}

theorem Small.mass_le (A : Alphabet) (h : T.Small δ m)
    (hd : δ^4 ≤ 1) (hm : 0 ≤ m) : T.mass ≤ 2 * m := by
  have hi := (abs_le.mp (h.left (⊤ : U.Cut A))).2
  rw [left_top] at hi
  nlinarith [U.rk_le_one (⊤ : U.Cut A)]

theorem Small.blend (h : T.Small δ m)
    {J : Type} {q : FinLaw J} {M : ℝ} {H : U.Flag A} {x : J → U.Cut A}
    (hr : Represents q M δ H x)
    (f : Port A B) (Z : W.Flag B) (hz : Z.InRange 0 1)
    {N : ℝ} (hn : 0 < N) :
    Blend δ (4*M*N) (T.trueObj f H (sign N Z))
      (q.expect (fun j => T.tick f (x j) Z))
      (q.expect (fun j => T.left (x j))) (T.mean Z) T.mass := by
  unfold trueObj tick Packet.left mean mass
  rw [q.expect_sum, q.expect_sum]
  apply blend_sum
  intro i
  rw [q.expect_const_mul, q.expect_const_mul]
  exact Blend.scale (hr (T.e i) f Z hz hn) (h.nonneg i)

theorem Small.lip (h : T.Small δ m)
    (hd : δ^4 ≤ 1) (hm : 0 ≤ m)
    (f : Port A B) (x : U.Cut A) (Y Z : W.Flag B)
    (hl : ∀ i,
      Furnace.hit (T.e i) f x Y - Furnace.hit (T.e i) f x Z ≤
        (T.e i).screen.rank * (2*m)) :
    T.tick f x Y - T.tick f x Z ≤ 4 * m^2 := by
  have hm' := h.mass_le A hd hm
  refine le_trans (b := T.mass * (2*m)) ?_ (by nlinarith)
  unfold tick mass
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [← mul_sub, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hl i) (h.nonneg i)

end Packet
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
