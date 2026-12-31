module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossTrack

/-!
# Unrestricted payment between tracks

A through-fee subfilm of an expensive track lifts to any larger
width at the same additional price, within that track.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


open scoped Ac
open Filter Depths

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  {v : Viewport U} {X Y Z : Aerial C}

omit [Serre.Available] in
lemma killed_pull_tau {A : Ac} [Abel A] [TauDepth A] {h t : ℝ}
    (hh : 0 ≤ h) (ht : 0 ≤ t) {X : A} {x : Sb X} (hx : Killed h x.obj) :
    Killed (h+t) ((tau t _).pull x).obj := by
  rw [killed_cut_iff, ← tau_ker, add_comm, tau_add ht hh, Mor.ker_seq, tau_ker]
  exact Mor.pull_mono _ (killed_cut_iff.mp hx)

lemma Aerial.Film.raise {a z : X.Pic v} {h t q : ℝ}
    (ha : X.Film v h a) (hz : X.Film v q z)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (hle : a ≤ Lowers.lower t z) :
    ∃ c ≤ z, Lowers.lower t c = a ∧ X.Film v (h+t) c := by
  obtain ⟨_, x, f, hx⟩ := ha
  obtain ⟨s, y, g, hy⟩ := hz
  let k := fun i => y i ⊓ (tau (v.width i * t) _).pull (x i)
  have hk : X.Rated v (h+t) s k := by
    filter_upwards [hx, hy] with i u w
    rw [mul_add]
    have p := (v.width_pos i).le
    exact ⟨killed_cut_mono (killed_pull_tau (mul_nonneg p hh) (mul_nonneg p ht)
      u.killed) inf_le_right, (w.sub inf_le_left).le⟩
  have j := hk.shows_capture
  refine ⟨_, inf_eq_left.mp ((j.inf g).eq j (Eventually.of_forall fun i =>
      inf_eq_left.mpr inf_le_left)),
    ((j.lower t).eq ((g.lower t).inf f) (Eventually.of_forall fun _ => Mor.push_inf_pull ..)).trans
      (inf_eq_right.mpr hle), _, _, j, hk⟩

variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  (e : Aerial.Pairing X Y Z)


lemma Aerial.Pairing.paste {x : ℝ → X.Pic v} {y : ℝ → Y.Pic v} (hx : Track x) (hy : Track y)
    {p q h : ℝ} (hh : 0 ≤ h)
    {a b} (fa : X.Film v h a) (fb : Y.Film v h b)
    (ha : a ≤ x p) (hb : b ≤ y q) :
    e.cross v h a b ≤ e.duo x y (p+q-h) := by
  rcases le_total p h with hp|hp
  · exact e.priced hx hy hh hp ha hb fb
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hp
  obtain ⟨c, hc, e', fc⟩ := fb.raise
    (hy.film (le_max_left 0 (q+t)) (le_max_right ..))
    hh ht (by rwa [hy.down _ ht])
  rw [← e', ← e.crop_right fa fc hh ht, show h+t+q-h=h+t+(q+t)-(h+t) by ring]
  exact e.priced hx hy (add_nonneg hh ht) le_rfl ha hc fc

end OAI.NumberTheory.Langlands.LatticeModifications
