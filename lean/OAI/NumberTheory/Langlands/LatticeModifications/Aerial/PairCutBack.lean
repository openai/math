module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Pairing
public import OAI.NumberTheory.Langlands.LatticeModifications.FilmLight

/-!
# Pairing through shorter widths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aerial

open scoped Ac Topology
open Filter Depths

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)]
  [∀ i, LocalCore (C i)]
  {v : Viewport U} {X Y Z : Aerial C} {h t r : ℝ}

omit [Serre.Available.{u}] in
lemma Rated.down {x} (hx : X.Rated v (h+t) r x) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    X.Rated v h r (fun i => (tau (v.width i * t) _).push (x i)) := by
  filter_upwards [hx] with i hi
  have p := (v.width_pos i).le
  rw [mul_add] at hi
  exact ⟨killed_cut_tau (mul_nonneg p hh) (mul_nonneg p ht) hi.killed,
    (rate_push ..).trans hi.le⟩

lemma Gloss.down {a} (ha : X.Gloss v (h+t) r a) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    X.Gloss v h r (Lowers.lower t a) := by
  obtain ⟨_, e, hx⟩ := ha
  exact ⟨_, e.lower _, hx.down hh ht⟩

lemma Film.down {a} (ha : X.Film v (h+t) a) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    X.Film v h (Lowers.lower t a) := by
  obtain ⟨_, hx⟩ := ha
  exact (hx.down hh ht).film

namespace Pairing

open CategoryTheory.Langlands

variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  (e : Pairing X Y Z) {a : X.Pic v} {b : Y.Pic v}

lemma crop_left (ha : X.Film v (h+t) a) (hb : Y.Film v h b) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    e.cross v (h+t) a b = e.cross v h (lower t a) b := by
  obtain ⟨_, x, u, hx⟩ := ha
  obtain ⟨_, y, w, hy⟩ := hb
  have k := le_add_of_nonneg_right (a := h) ht
  refine (e.shows_raw hx (hy.mono k le_rfl) u w).eq
    (e.shows_raw (hx.down hh ht) hy (u.lower _) w) ?_
  filter_upwards [hx, hy] with i f g
  unfold raw enamel facet
  rw [mul_add] at f ⊢
  rw [diamond_subdivide_left (mul_nonneg (v.width_pos i).le hh)
    (mul_nonneg (v.width_pos i).le ht) f.killed g.killed]

lemma crop_right (ha : X.Film v h a) (hb : Y.Film v (h+t) b) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    e.cross v (h+t) a b = e.cross v h a (lower t b) := by
  obtain ⟨_, x, u, hx⟩ := ha
  obtain ⟨_, y, w, hy⟩ := hb
  have k := le_add_of_nonneg_right (a := h) ht
  refine (e.shows_raw (hx.mono k le_rfl) hy u w).eq
    (e.shows_raw hx (hy.down hh ht) u (w.lower _)) ?_
  filter_upwards [hx, hy] with i f g
  unfold raw enamel facet
  rw [mul_add] at g ⊢
  rw [diamond_subdivide (mul_nonneg (v.width_pos i).le hh)
    (mul_nonneg (v.width_pos i).le ht) f.killed g.killed]

lemma crop (ha : X.Film v (h+t) a) (hb : Y.Film v (h+t) b) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    lower t (e.cross v (h+t) a b) = e.cross v h (lower t a) (lower t b) := by
  rw [← e.lower_left ha hb, e.crop_right (ha.down hh ht) hb hh ht]

lemma anti (ha : X.Film v h a) (hb : Y.Film v h b) (hh : 0 ≤ h) (ht : h ≤ t) :
    e.cross v t a b ≤ e.cross v h a b := by
  obtain ⟨t, ht₀, rfl⟩ := exists_nonneg_add_of_le ht
  rw [e.crop_right ha (hb.mono ht) hh ht₀, e.lower_right ha hb]
  exact lower_le ..

end Pairing

end OAI.NumberTheory.Langlands.LatticeModifications.Aerial
