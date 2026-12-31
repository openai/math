module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.ExactAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Ledger
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery.Box
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Route calculus

Levels approved for travel (also billed) are closed under lattice operations
and relative rank approximation.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : ETape P L}
    {U : Set Nat.Primes} {B : Box L} {w : ℝ} {p : Nat.Primes} {a b : ℝ}

variable {f : Ferry t}

/-- Bundled travel and bill. -/
structure Approved (U : Set Nat.Primes) (f : Ferry t) (x : Levels t) : Prop where
  travels : Travels U f x
  bill : Bill t U x.dry (fun w B p a b => x.wet w B p a b 0)

instance : Bot (Levels t) := ⟨⟨fun _ _ => ⊥, fun _ _ _ _ _ _ => ⊥⟩⟩

def Levels.combine (x y : Levels t) (k : Bool) : Levels t where
  dry w B := mix k (x.dry w B) (y.dry w B)
  wet w B p a b j := mix k (x.wet w B p a b j) (y.wet w B p a b j)

/-- Approximation everywhere, relative to mass. -/
structure Close (U : Set Nat.Primes) (x y : Levels t) (ε : ℝ) : Prop where
  dry {w : ℝ} {B : Box L} : B.mass < w → rdist (x.dry w B) (y.dry w B) ≤ ε * B.mass
  wet {w : ℝ} {B : Box L} {p : Nat.Primes} {a b : ℝ} : B.mass < w → p ∈ U → a < b → ∀ j,
    rdist (x.wet w B p a b j) (y.wet w B p a b j) ≤ ε * ((b-a)*B.mass)

namespace Approved

lemma bot (hf : f.Valid U) (h : t.Valid) : Approved U f ⊥ where
  travels := {
    larger := fun _ _ _ => le_rfl
    radix := fun _ _ _ _ _ _ => (Mor.push_bot _).le
    lens := fun _ _ _ _ => le_rfl
    slide := fun _ _ _ _ _ _ => (Mor.push_bot _).le
    move := by
      intro w B p a b c d hb hp hab e
      have rank := (hf.ok w p a b c d (B.mass_pos.trans hb) hp hab e).1 ⊥
      change f.move _ _ _ _ _ _ ⊥ ≤ ⊥
      exact (eq_of_le_of_rk_ge bot_le (by rw [rank, Arith.rk_sb_bot, Arith.rk_sb_bot])).ge
  }
  bill := bill_bot h

private lemma mix_mono {A : Type*} [Lattice A] (k) {x y u v : A} (h : x ≤ u) (i : y ≤ v) :
    mix k x y ≤ mix k u v := by
  cases k
  · exact inf_le_inf h i
  · exact sup_le_sup h i

private lemma push_mix {C : Ac} [Abel C] {X Y : C} (k) {g : Mor X Y}
    {x y} {u v} (h : g.push x ≤ u) (i : g.push y ≤ v) :
    g.push (mix k x y) ≤ mix k u v := by
  cases k <;> simp only [mix]
  · exact le_inf ((g.push_mono inf_le_left).trans h) ((g.push_mono inf_le_right).trans i)
  · rw [Mor.push_sup]
    exact sup_le_sup h i

variable {x y : Levels t}

theorem combine (hx : Approved U f x) (hy : Approved U f y) (hf : f.Valid U)
    (h : t.Valid) (k) : Approved U f (x.combine y k) where
  travels := {
    larger := fun i j l => mix_mono k (hx.travels.larger i j l) (hy.travels.larger i j l)
    radix := fun p _ _ _ i j => push_mix k (hx.travels.radix p i j) (hy.travels.radix p i j)
    lens := fun i j l m => mix_mono k (hx.travels.lens i j l m) (hy.travels.lens i j l m)
    slide := fun i j l m n o =>
      push_mix k (hx.travels.slide i j l m n o) (hy.travels.slide i j l m n o)
    move := by
      intro w B p a b c d hb hp hab e
      obtain ⟨_,hi,hs,_⟩ := hf.ok w p a b c d (B.mass_pos.trans hb) hp hab e
      refine le_trans ?_ (mix_mono k (hx.travels.move hb hp hab e) (hy.travels.move hb hp hab e))
      cases k
      · exact (hi ..).le
      · exact (hs ..).le
  }
  bill := hx.bill.combine hy.bill h k

private lemma conclude {A : Type*} [Lattice A] [Ranked A] {x y : A} (m n : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ u v, u ≤ v ∧ gap x u ≤ ε*m ∧ rdist y v ≤ ε*n) : x ≤ y := by
  apply gap_nonpos.mp
  refine le_of_forall_pos_le_add fun δ hd => ?_
  let k := max (m+n) 1
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have he := div_pos hd hk
  obtain ⟨u,v,huv,hu,hv⟩ := h _ he
  rw [rdist_comm] at hv
  refine (gap_triangle x v y).trans ((add_le_add ((gap_anti_right huv _).trans hu)
    ((gap_le_rdist ..).trans hv)).trans ?_)
  rw [← mul_add, zero_add]
  exact (mul_le_mul_of_nonneg_left (le_max_left ..) he.le).trans (div_mul_cancel₀ _ hk.ne').le

private lemma gap_wet {X Y : R.C} [Arith.IsTorsion X] [Arith.IsTorsion Y]
    (g : Mor X Y) (x y : Sb X) : gap (g.push x) (g.push y) ≤ rdist x y := by
  refine le_trans ?_ (gap_le_rdist ..)
  rw [gap_eq, gap_eq, ← Mor.push_sup, Arith.rk_sb, Arith.rk_sb (g.push y),
    R.deg_push, R.deg_push]
  simp only [← Arith.rk_sb]
  have h : rk (y ⊓ g.ker) ≤ rk ((x ⊔ y) ⊓ g.ker) := rk_mono (inf_le_inf_right _ le_sup_right)
  linarith

theorem closed (hf : f.Valid U)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, Approved U f y ∧ Close U x y ε) :
    Approved U f x where
  bill := Bill.closed fun ε he => by
    obtain ⟨y,hy,hc⟩ := h _ he
    refine ⟨_,_,hy.bill,fun hb => ⟨hc.dry hb, ?_⟩⟩
    intro p a b hp hab
    rw [mul_left_comm]
    exact hc.wet hb hp hab _
  travels := {
    larger := by
      intro w B C hb hc hbc
      refine conclude B.mass C.mass fun ε he => ?_
      obtain ⟨y,hy,k⟩ := h _ he
      exact ⟨_,_,hy.travels.larger hb hc hbc, (gap_le_rdist ..).trans (k.dry hb), k.dry hc⟩
    radix := by
      intro p u w B hb hu
      refine conclude B.mass B.mass fun ε he => ?_
      obtain ⟨y,hy,k⟩ := h _ he
      exact ⟨_,_,hy.travels.radix p hb hu, (Mor.gap_push ..).trans
        ((gap_le_rdist ..).trans (k.dry (hb.trans_le hu))), k.dry hb⟩
    lens := by
      intro w B C p r j hb hc hp hl
      refine conclude ((r-0)*B.mass) ((r-0)*C.mass) fun ε he => ?_
      obtain ⟨y,hy,k⟩ := h _ he
      exact ⟨_,_,hy.travels.lens hb hc hp hl, (gap_le_rdist ..).trans (k.wet hb hp hl.pos j),
        k.wet hc hp hl.pos _⟩

    slide := by
      intro w B p a b c d hb hp hab hcd i j
      refine conclude ((b-a)*B.mass) ((d-c)*B.mass) fun ε he => ?_
      obtain ⟨y,hy,k⟩ := h _ he
      exact ⟨_,_,hy.travels.slide hb hp hab hcd i j, (gap_wet ..).trans (k.wet hb hp hab _),
        k.wet hb hp hcd _⟩
    move := by
      intro w B p a b c d hb hp hab e
      refine conclude ((b-a)*B.mass) ((d-c)*B.mass) fun ε he => ?_
      obtain ⟨y,hy,k⟩ := h _ he
      refine ⟨_,_,hy.travels.move hb hp hab e, ?_, k.wet hb hp (by linarith) _⟩
      obtain ⟨hr,_,hs,_⟩ := hf.ok w p a b c d (B.mass_pos.trans hb) hp hab e
      rw [gap_eq, ← hs, hr, hr, ← gap_eq]
      exact (gap_le_rdist ..).trans (k.wet hb hp hab _)
  }

end Approved

lemma Icon.Valid.approved [R.Full] {x : Icon t} (hx : x.Valid U f) (s) : Approved U f (x.ge s) where
  travels := hx.travels s
  bill := hx.twin.bill s

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delivery
