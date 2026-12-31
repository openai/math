module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Rack.Chase
public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Pool
import Mathlib.Tactic.Linarith

/-!
# Corner gains
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln

open CategoryTheory.Langlands
open Dust
open scoped Ac

variable {N : Ac.{0}} [Tensor N] {X Y Z : N}
variable {C : Ac.{0}} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)

namespace Rack

variable {α : Type} [DecidableEq α] {J : Finset α} {E : N} {V W : Pair J → N}

abbrev Key (J : Finset α) := Bits J ⊕ Pair J

def src (X : N) (V : Pair J → N) : Key J → N
  | .inl _ => X
  | .inr i => V i

abbrev col (E X : N) (V : Pair J → N) := bipro (fun k => src X V k ⊗ₒ E)

def p (z : Bits J) : Mor (col E X V) (X ⊗ₒ E) :=
  bipro.proj (fun k => src X V k ⊗ₒ E) (.inl z)

def q (i : Pair J) : Mor (col E X V) (V i ⊗ₒ E) :=
  bipro.proj (fun k => src X V k ⊗ₒ E) (.inr i)

def d (R : Rack J E X V W) : Mor (col E X V) (bipro fun i => W i ⊗ₒ E) :=
  bipro.lift (R.row p q)

lemma d_proj (R : Rack J E X V W) (i) :
    R.d ≫ₐ bipro.proj _ i = R.row p q i :=
  bipro.lift_proj ..

variable {G}

def pinch (V : Pair J → N) (H : G.c.Cut X) : ∀ k, G.c.Cut (src X V k)
  | .inl z => if z = Bits.top J then H else ⊤
  | .inr _ => ⊤

/-- Slab price with the top cut. -/
def price (R : Rack J E X V W) (G : Gadget N C) (H : G.c.Cut X) (h : ℝ) :=
  G.c.cost (G.pool E (pinch V H)) R.d (G.floor h _)

variable (r : Rail G X) (a : ∀ i, Band G (V i))

def test (H : G.c.Cut X) : ∀ k, G.c.Cut (src X V k)
  | .inl z => if z = Bits.top J then r.atK J.card ⊓ H else r.cut
  | .inr i => (a i).cut

def base : ∀ k, G.c.Cut (src X V k)
  | .inl _ => r.base
  | .inr i => (a i).base

def total (H : G.c.Cut X) :=
  ((Fintype.card (Bits J) : ℝ)-1)*r.span +
    (r.lastBand J.card).spanUnder H + ∑ i, (a i).span

lemma test_gap (H : G.c.Cut X) :
    ∑ k, gap (test r a H k) (base r a k) = total r a H := by
  have h : gap r.cut r.base = r.span := by
    rw [G.c.gap_def, inf_eq_right.mpr r.le]; rfl
  have h' : gap (r.atK J.card ⊓ H) r.base = (r.lastBand J.card).spanUnder H :=
    G.c.gap_join ..
  rw [Fintype.sum_sum_type, total]
  refine congrArg₂ (·+·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (Bits.top J))]
    have hc : 1 ≤ (Finset.univ : Finset (Bits J)).card :=
      Finset.card_pos.mpr ⟨Bits.top J, Finset.mem_univ _⟩
    refine congrArg₂ (·+·) ((Finset.sum_congr rfl (g := fun _ => r.span) ?_).trans ?_) ?_
    · intro i hi; erw [test, ite_eq_right (Finset.mem_erase.mp hi).1]; exact h
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Nat.cast_sub hc, Nat.cast_one, Finset.card_univ]
    · erw [test, ite_eq_left rfl]; exact h'
  · change gap (a i).cut (a i).base = _
    rw [G.c.gap_def, inf_eq_right.mpr (a i).le]; rfl

def smoke (J : Finset α) :=
  Fintype.card (Bits J)*cap J + Fintype.card (Pair J)*(2*cap J + 6)

variable {r a} {b : ∀ i, Screen G (W i)} {e s t h : ℝ} {R : Rack J E X V W}
  {H : G.c.Cut X} {k : G.c.Cut (col E X V)}

set_option backward.isDefEq.respectTransparency.types false in
private lemma hits_p (hk : k ≤ G.pool E (test r a H)) (z) :
    G.Hits k (p z) (G.c.wr r.cut E) 0 := by
  refine Gadget.hits_zero_of_leads (((G.pool_piled E (test r a H)).proj (.inl z)).mono hk
    (G.c.wr_mono ?_))
  rw [test]; split
  · exact inf_le_left.trans (r.upper _)
  · exact le_rfl

private lemma hits_q (hk : k ≤ G.pool E (test r a H)) (i) :
    G.Hits k (q i) (G.c.wr (a i).cut E) 0 :=
  Gadget.hits_zero_of_leads (((G.pool_piled E (test r a H)).proj (.inr i)).mono hk le_rfl)

private lemma hits_top (hk : k ≤ G.pool E (test r a H)) :
    G.Hits k (p (Bits.top J)) (G.c.wr (r.atK J.card) E) 0 := by
  refine Gadget.hits_zero_of_leads (((G.pool_piled E (test r a H)).proj (.inl (Bits.top J))).mono hk
    (G.c.wr_mono ?_))
  erw [test, ite_eq_left rfl]; exact inf_le_left

private lemma sum_le {ι : Type} [Fintype ι] {f : ι → ℝ} {b : ℝ} (h : ∀ i, f i ≤ b) :
    ∑ i, f i ≤ Fintype.card ι * b :=
  (Finset.sum_le_sum (fun i _ => h i)).trans (by simp)


/-- Error coefficients for send-to-cut and charge-to-base losses. -/
structure Fog where
  sent : ℝ
  cp : ℝ
  cq : ℝ

def haze (J : Finset α) (w : Fog) :=
  Fintype.card (Bits J) * w.cp + Fintype.card (Pair J) * (w.cq + w.sent)

def Win (R : Rack J E X V W) (r : Rail G X)
    (a : ∀ i, Band G (V i)) (b : ∀ i, Screen G (W i))
    (w : Fog) (e : ℝ) : Prop :=
  ∀ ⦃D⦄ ⦃k : G.c.Cut D⦄ ⦃p : Bits J → Mor D (X ⊗ₒ E)⦄ ⦃q : ∀ i, Mor D (V i ⊗ₒ E)⦄,
    (∀ z, G.Hits k (p z) (G.c.wr r.cut E) 0) →
    (∀ i, G.Hits k (q i) (G.c.wr (a i).cut E) 0) →
    G.Hits k (p (Bits.top J)) (G.c.wr (r.atK J.card) E) 0 →
    (∀ i, G.Hits k (R.row p q i) (G.c.wr (b i).cut E) (w.sent * e)) ∧
    ((∀ i, G.Hits k (R.row p q i) (G.c.wr (b i).base E) 0) →
      (∀ z, G.Hits k (p z) (G.c.wr r.base E) (w.cp * e)) ∧
      (∀ i, G.Hits k (q i) (G.c.wr (a i).base E) (w.cq * e)))

def soot (J : Finset α) : Fog := ⟨3, cap J, 2 * cap J + 3⟩

lemma soot_haze (J : Finset α) : haze J (soot J) = smoke J := by
  unfold haze soot smoke; dsimp only; ring

lemma Tested.win (testimony : R.Tested r a b e) (he : 0 ≤ e) :
    R.Win r a b (soot J) e :=
  fun _ _ _ _ hp hq top => ⟨testimony.sends hp hq, fun t =>
    ⟨testimony.dawn he hp hq top t, testimony.dusk he hp hq top t⟩⟩

variable {f : Fog}

private lemma caught (testimony : R.Win r a b f e)
    (hk : k ≤ G.pool E (test r a H))
    (hd : G.c.Leads k R.d (G.pool E fun i => (b i).base)) :
    gap k (G.pool E (base r a)) ≤ Fintype.card (Bits J)*(f.cp * e) +
      Fintype.card (Pair J)*(f.cq * e) := by
  have w (i) : G.Hits k (R.row p q i) (G.c.wr (b i).base E) 0 := by
    rw [← R.d_proj i]
    exact Gadget.hits_zero_of_leads (hd.seq ((G.pool_piled ..).proj i))
  refine ((G.pool_piled E (base r a)).gap_le k).trans ?_
  rw [Fintype.sum_sum_type]
  refine add_le_add (sum_le fun z => ?_) (sum_le fun i => ?_)
  · exact ((testimony (hits_p hk) (hits_q hk) (hits_top hk)).2 w).1 z
  · exact ((testimony (hits_p hk) (hits_q hk) (hits_top hk)).2 w).2 i

set_option backward.isDefEq.respectTransparency.types false in
lemma Win.flame (testimony : R.Win r a b f e) (H : G.c.Cut X)
    (one : G.rank E = 1)
    (roll : ∀ i, (b i).Roll s t) (hs : 0 ≤ s) (ht : 0 < t)
    (hh : s+t ≤ h) (hw : h ≤ G.W) :
    (h-s-t)*(total r a H - haze J f * e) ≤ t * R.price G H h := by
  let M := G.pool E (test r a H)
  let B := G.pool E fun i => (b i).base
  let C' := G.pool E fun i => (b i).cut
  have bc : B ≤ C' := G.pool_mono E fun i => (b i).le
  have bad : G.c.cost M R.d C' ≤ Fintype.card (Pair J)*(f.sent * e) := by
    refine ((G.pool_piled ..).cost_le M R.d).trans (sum_le fun i => ?_)
    have w : M ≤ G.pool E (test r a H) := le_rfl
    have a := (testimony (hits_p w) (hits_q w) (hits_top w)).1 i
    rw [← R.d_proj] at a; exact a
  have gain : total r a H - haze J f * e ≤ G.c.cost M R.d B - G.c.cost M R.d C' := by
    let k := M ⊓ G.c.comap R.d B
    have km : k ≤ G.pool E (test r a H) := inf_le_left
    have w := caught testimony km ((G.c.map_le _).mpr inf_le_right)
    have ink : gap M k = G.c.cost M R.d B := by
      rw [G.c.gap_def, inf_eq_right.mpr km, G.c.cost_comap]
    have show_gap : gap M (G.pool E (base r a)) = total r a H := by
      rw [show M = _ from rfl, G.gap_pool, test_gap, one, mul_one]
    have tri := gap_triangle M k (G.pool E (base r a))
    rw [show_gap, ink] at tri
    unfold haze
    linarith only [tri, bad, w]
  have tall : G.Slim s C' := by
    rw [Gadget.Slim, ← G.pool_floor]
    exact G.pool_mono E fun i => (roll i).tall
  have next : G.shift t C' ≤ B := by
    unfold C'; rw [G.shift_pool]
    exact G.pool_mono E fun i => (roll i).next
  have mp : M ≤ G.pool E (pinch V H) := by
    apply G.pool_mono
    rintro (z|i)
    · rw [test, pinch]; split
      · exact inf_le_right
      · exact le_top
    · rw [pinch]; exact le_top
  refine (mul_le_mul_of_nonneg_left gain (by linarith only [hh])).trans ?_
  exact (G.roll hs ht hh hw M R.d B C' bc tall next).trans
    (mul_le_mul_of_nonneg_left (G.c.cost_mono R.d mp le_rfl) ht.le)

lemma Tested.flame (testimony : R.Tested r a b e) (he : 0 ≤ e) (H : G.c.Cut X)
    (one : G.rank E = 1)
    (roll : ∀ i, (b i).Roll s t) (hs : 0 ≤ s) (ht : 0 < t)
    (hh : s+t ≤ h) (hw : h ≤ G.W) :
    (h-s-t)*(total r a H - smoke J * e) ≤ t * R.price G H h := by
  rw [← soot_haze]
  exact (testimony.win he).flame H one roll hs ht hh hw

end Rack
end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
