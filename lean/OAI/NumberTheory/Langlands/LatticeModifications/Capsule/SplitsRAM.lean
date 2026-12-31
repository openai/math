module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.RectPaid
public import OAI.NumberTheory.Langlands.LatticeModifications.EnamelFence
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Hears
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossTrack

/-!
# RAM through a split
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open CategoryTheory.Langlands


open scoped Ac
open Filter

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {X Y Z : I → Type*}
  {x : Capsule C X} {y : Capsule C Y} {z : Capsule C Z}
  {S : Set (Σ i, X i)} {T : Set (Σ i, Y i)} {R : Set (Σ i, Z i)}
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {hx : x.Valid U} {hy : y.Valid U} {v : Viewport U}
  {h : ℝ} {a : x.aerial.Pic v} {b : y.aerial.Pic v}

def send (e : Polisher x y z) : Aerial.Sends x.aerial y.aerial z.aerial :=
  ⟨fun i => (e i).inv⟩

variable {e : Polisher x y z}

lemma Splits.lower [U.CI] (sp : Splits x y z U e S T R)
    {hz : z.Valid U} {c : z.aerial.Pic v} {u w : ℝ}
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hs : u + w = h)
    (ha : x.aerial.Film v h a) (pa : x.Supplied hx v S h a)
    (hb : y.aerial.Film v h b) (pb : y.Supplied hy v T h b)
    (hc : z.aerial.Film v h c) (pc : z.Sold hz v R h c) :
    ((send e).split v).Sees (lower u a) (lower w b) c := by
  have hh := (add_nonneg hu hw).trans_eq hs
  obtain ⟨p, _, rp, α, ap⟩ := pa.snug hh ha
  obtain ⟨q, _, rq, β, bq⟩ := pb.snug hh hb
  have le := pc.le_sub hh hc (sp.snug hx hy hh rp rq ap bq)
  refine ((send e).split v).ram.mono ?_ ((α.lower u).val.le) ((β.lower w).val.le) le
  refine Sound.test_sub _ _ _ _ ?_
  filter_upwards [rp, rq] with i ri rj
  have t : v.width i * u + v.width i * w = v.width i * h := by rw [← mul_add, hs]
  rw [← t]
  exact enamel_rel (v.W_pos _).le (e i)
    (mul_nonneg (v.width_pos _).le hu) (mul_nonneg (v.width_pos _).le hw)
    (by rw [t]; exact ri.killed) (by rw [t]; exact rj.killed)

lemma Splits.pays [U.CI] (sp : Splits x y z U e S T R)
    {hz : z.Valid U} {a : ℝ → x.aerial.Pic v} {b : ℝ → y.aerial.Pic v} {c : ℝ → z.aerial.Pic v}
    (ha : Track a) (pa : ∀ h, x.Sold hx v S h (a h))
    (hb : Track b) (pb : ∀ h, y.Sold hy v T h (b h))
    (hc : Track c) (pc : ∀ h, z.Sold hz v R h (c h))
    (u w : ℝ) :
    ((send e).split v).Sees (a u) (b w) (c (u+w)) := by
  have hu := le_max_right u 0
  have hw := le_max_right w 0
  have hh := add_nonneg hw hu
  have h := sp.lower hw hu rfl
    (ha.film hh le_rfl) (pa _).covers
    (hb.film hh le_rfl) (pb _).covers
    (hc.film hh le_rfl) (pc _)
  rw [ha.slide _ hw, hb.slide _ hu, add_sub_cancel_left, add_sub_cancel_right] at h
  refine SnapSplit.sees_mono _ h ?_ ?_ (hc.mono ?_)
  · rcases le_total 0 u with h|h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ha.silence le_rfl]
      exact bot_le
  · rcases le_total 0 w with h|h
    · rw [max_eq_left h]
    · rw [max_eq_right h, hb.silence le_rfl]
      exact bot_le
  · rw [add_comm u]
    exact add_le_add (le_max_left ..) (le_max_left ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
