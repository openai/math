module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Winner
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Series
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Zoom.Mass

/-!
# Enter the selected zoom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Filter _root_.Topology

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] [Finite R] {Q : Quest t R}
  (a : Tune Q)

abbrev scene : Series t := ⟨a.zoom,fun i => (a.d i).toDesk⟩

abbrev seqF := (i : ℕ) → (a.d i).F.Single

abbrev see (x : a.seqF) : a.scene.F := a.zoom.see x

lemma see_flat {x : a.seqF} (h : ∀ i, (a.d i).Horiz (x i)) :
    a.scene.Horiz (a.see x) := (a.scene.horiz_iff _).mpr ⟨x,rfl,h⟩

def V := a.see a.winner

def part (w) := a.see (fun i => a.pass i w)

lemma flatV : a.scene.Horiz a.V := a.see_flat a.winner_flat

lemma totalV : a.V ≤ a.see a.totalPass :=
  a.zoom.see_le.mpr a.zoom_leak

lemma weighsV : Zoom.Weighs a.V 1 := by
  refine (Zoom.weighs_iff a.winner).mpr ?_
  exact tendsto_const_nhds.congr' (a.zoom_mass.mono fun _ e => e.symm)

lemma massV : Zoom.mass a.V = 1 := a.weighsV.mass_eq

lemma neV : a.V ≠ ⊥ := by
  intro e
  have m := a.massV
  rw [e,Zoom.mass_bot] at m
  exact zero_ne_one m

lemma parts_cover : 1 ≤ ∑ᶠ w, Zoom.mass (a.part w ⊓ a.V) := by
  let := rowIndex Q
  rw [finsum_eq_sum_of_fintype]
  have t (w) : Tendsto (fun i => a.zoom.m i * rk (a.pass i w ⊓ a.winner i)) late
      (𝓝 (Zoom.mass (a.part w ⊓ a.V))) :=
    (a.weighsV.modest.mono inf_le_right).mass _ rfl
  have d : Tendsto (fun i => 1 - 2*a.δ i) late (𝓝 1) := by
    simpa using (a.δt.const_mul 2).const_sub 1
  refine le_of_tendsto_of_tendsto d (tendsto_finsetSum _ fun w _ => t w) ?_
  filter_upwards [a.zoom.mn,a.zoom_mass,a.winner_stats] with i n e h
  have b := mul_le_mul_of_nonneg_left h.2.2 n
  rwa [mul_left_comm,e,mul_one,finsum_eq_sum_of_fintype, Finset.mul_sum] at b

/-- Relative error and absolute exponent bound follow from containment
of a nonzero piece in zoom. -/
lemma nonzero {x y : a.seqF} {s} (hs : a.T < s)
    (hx : a.see x ≠ ⊥) (hy : a.see x ≤ a.see y) :
    (∀ᶠ i in late, price s (a.c.q i) ≤ rk (x i)) ∧
    Tendsto (fun i => gap (x i) (y i) / rk (x i)) late (𝓝 0) := by
  obtain ⟨k,p,h⟩ := Zoom.large hx
  constructor
  · filter_upwards [h,(a.zoom_price hs).eventually (gt_mem_nhds p),a.zoom.mn]
      with i b g n
    exact le_of_not_gt fun e => (g.trans_le b).not_ge (mul_le_mul_of_nonneg_left e.le n)
  have t := a.zoom.see_le.mp hy
  have t' : Tendsto (fun i => (a.zoom.m i * gap (x i) (y i)) / k) late (𝓝 0) := by
    simpa using t.div_const k
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t'
    (Eventually.of_forall fun _ => div_nonneg (gap_nonneg ..) (rk_nonneg _)) ?_
  filter_upwards [h,a.zoom.mn] with i b n
  rw [div_le_div_iff₀ (pos_of_mul_pos_right (p.trans_le b) n) p]
  exact (mul_le_mul_of_nonneg_left b (gap_nonneg ..)).trans_eq (by ring)

abbrev Blades := (i : ℕ) → Blade R a.c.k (a.d i).toDesk

/-- Forbidden rate improvement in the zoom. -/
lemma stuck_goal {y : a.Blades} {u v} (g : a.Gain u v)
    (h : ∀ i, (y i).Sharp Q.c Q.r a.rest (a.M*a.c.q i) ((a.N*a.c.o + v)*a.c.q i))
    {X} (f : a.scene.Horiz X)
    (le : X ≤ a.see fun i =>
      (y i).goal (a.M*a.c.q i) a.eps ((a.N*a.c.u + u)*a.c.q i)) :
    X = ⊥ := by
  by_contra hx
  obtain ⟨x,rfl,w⟩ := (a.scene.horiz_iff _).mp f
  let n : ℝ := a.M
  have np : 0 < n := Nat.cast_pos.mpr a.Mp
  let U := a.N*a.c.u + u
  let O := a.N*a.c.o + v
  have e z q : (z/n) * (n*q) = z*q := by rw [← mul_assoc,div_mul_cancel₀ _ np.ne']
  obtain ⟨m,t⟩ := a.nonzero (a.improved g) hx le
  apply a.stuck
  refine ⟨⟨a.c.W,a.c.live,a.c.k,a.rest,a.rest_card,U/n,O/n,
    fun i => n*a.c.q i, fun _ => mul_pos np (a.c.pos _), a.c.tend.const_mul_atTop np,
    a.d, y, fun i => by rw [e]; exact h _, x,w,?_,?_⟩⟩
  · filter_upwards [m] with i mi
    rw [price,add_mul,← mul_div_assoc, ← sub_div, e,
      ← mul_assoc,mul_comm _ n, ← add_mul]
    exact mi
  · simp only [e]
    exact t

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
