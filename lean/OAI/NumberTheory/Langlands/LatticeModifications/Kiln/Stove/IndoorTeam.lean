module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Indoor
public import OAI.NumberTheory.Langlands.LatticeModifications.WireStack
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.WasteRow
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Vapor

/-!
# Indoor team insertion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable {s : Stove} {M : s.Press} {S : Shelf}
variable {r : RateCard} {a t e : ℝ} {X : Badges} {o : Option ℝ}

lemma Burns.single [Mirror.MirrorKit] [SemiRotorKit.{0,0}] [RotorKit.{0,0}]
    (hb : s.Burns S) {Y}
    (hx : Used S X) (hy : Used S Y) (hz : Used S (X ∪ Y)) (disj : Disjoint X Y)
    (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 ≤ t)
    (ho : Headroom o (a*t*r.unit Y))
    (mild : s.Mild X e (r.unit X))
    (quiet : s.Quiet (X ∪ Y) e (r.unit X) a)
    (fog : ∀ᶠ k in s.V.f, Slabs (s.A k).g (Fog (s.A k) (s.h k).book r X Y e t)) :
    Insert.Single s.G.counter (s.g.book.mul X Y (X ∪ Y)) o (4*e*r.unit X) := by
  intro E P p he hp v hv
  apply (hb.market.loss_one _ p hv).trans
  obtain ⟨M,hm⟩ := hb.press
  obtain ⟨L⟩ := lamp M hb he
  obtain ⟨B,q,z⟩ := (hb.full hy.sub).shines_ok ho L hp
  apply quiet.guide (hb.mul_waste hm ⟨disj,rfl⟩ hx hy hz q) mild
  filter_upwards [fog,z] with k f u
  exact fog_waste (hb.onGear k) f ht ha ha' (L.b k) u

variable {n : ℕ} {Y Z : Fin n → Badges}

lemma mild_copies (hn : 0 < n) (he : 0 ≤ e)
    (h : ∀ j, s.Mild (Y j) e (r.unit (Y j))) :
    ∀ᶠ k in s.V.f, (∑ i : Copies r X Y, s.error (Y i.1) k) ≤ e * r.unit X := by
  unfold Mild at h
  filter_upwards [eventually_all.mpr h] with k hk
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ i : Fin n, e * (r.unit X / n) := by
      apply Finset.sum_le_sum
      intro i _
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      apply (mul_le_mul_of_nonneg_left (hk i) (Nat.cast_nonneg _)).trans
      rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ he
      rw [← le_div_iff₀ (rate_pos ..), div_div]
      exact copies_le ..
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_left_comm, mul_div_cancel₀ _ hn'.ne']

lemma Burns.row [Mirror.MirrorKit] [SemiRotorKit.{0,0}] [RotorKit.{0,0}]
    (hb : s.Burns S) (bank : S.Bank X Y Z)
    (ha : 0 ≤ a) (ha' : a < 1) (ht : 0 ≤ t) (hn : 0 < n) (he : 0 ≤ e)
    (ho : Headroom o (a*t*r.unit X))
    (mild : ∀ j, s.Mild (Y j) e (r.unit (Y j)))
    (quiet : s.Quiet X e (r.unit X) a)
    (cloud : ∀ᶠ k in s.V.f, Slabs (s.A k).g (Cloud (s.A k) (s.h k).book r X Y Z e t)) :
    Insert.Row s.G.counter (fun j => s.g.book.mul (Y j) (Z j) X)
      (fun j => r.copies X (Y j) n) o (4*e*r.unit X) := by
  intro E P p hE hp v hv
  apply (hb.market.loss_row (fun j : Copies r X Y => p j.1) _ hv).trans
  obtain ⟨M,hm⟩ := hb.press
  obtain ⟨L⟩ := lamp M hb hE
  have hx := hb.line hm (Or.inr bank.total)
  have hy j := hb.line hm (Or.inr (bank.left j))
  have hz j := hb.full (bank.right j).sub
  choose B q z using fun j => (hz j).shines_ok ho L (hp j)
  have sq := Wire.TracksTwo.bundle (fun j : Copies r X Y => hb.mul (bank.cat j.1) bank.total.sub)
  apply quiet.guide (sq.waste hb (.bundle fun j => (hy j.1).full) (.bundle fun j => hz j.1)
    (.bundle fun j => (hy j.1).shows) hx.shows (.bundle fun j => q j.1)) (mild_copies hn he mild)
  filter_upwards [cloud,eventually_all.mpr z] with k c hk
  exact cloud_waste (S := fun i => B i k) (hb.onGear k) c ht ha ha' (L.b k) hk

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove
