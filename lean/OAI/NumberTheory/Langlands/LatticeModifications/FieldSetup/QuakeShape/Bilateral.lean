module

public import OAI.NumberTheory.Langlands.LatticeModifications.Plinth
import Mathlib.Tactic.Linarith

/-!
# Bilateral readings

The reading used for the common frame (§42). Its depth cone contains
the native depth cones on both sides. (In fact the precedence constraints
are exactly the common ones; here we prove what we need.)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {a : S.QuakeShape} {w : S.Reading} {s : Bool}
open ClockData

private theorem slide {α : Type} {i j x y : α} {l r : List α} (hy : y ≠ j) :
    [x,y].Sublist (l ++ i :: j :: r) → [x,y].Sublist (l ++ j :: i :: r) := by
  induction l with
  | nil =>
    intro h
    simp only [List.nil_append] at *
    cases h with
    | cons _ g =>
      cases g with
      | cons _ g => exact (g.cons _).cons _
      | cons_cons _ g => exact (g.cons _).cons_cons _
    | cons_cons _ g =>
      cases g with
      | cons _ g => exact (g.cons_cons _).cons _
      | cons_cons => exact (hy rfl).elim
  | cons z l ih =>
    intro h
    rw [List.cons_append] at h ⊢
    cases h with
    | cons _ g => exact (ih g).cons _
    | cons_cons _ g =>
      apply List.Sublist.cons_cons
      simpa [or_comm, or_left_comm, or_assoc] using g

lemma Parallel.precedes (h : a.Parallel w) {u v : S.Leg} (g : a.prevails w u v) :
    Earlier (a.order s) u v := by
  obtain ⟨i,j,⟨l,r,h0,h1⟩,hi,hj,-⟩ := h
  unfold prevails Earlier at g
  unfold Earlier
  cases hs : w (.inl v) <;> rw [hs] at g
  · cases s
    · exact g
    rw [h0] at g
    rw [h1]
    exact slide (by rintro rfl; simp [hj] at hs) g
  · cases s
    · rw [h1] at g
      rw [h0]
      exact slide (by rintro rfl; simp [hi] at hs) g
    · exact g

lemma Accepts.precedes (h : a.Accepts w s) {u v : S.Leg} (g : a.prevails w u v) :
    Earlier (a.order s) u v := by
  rcases h with ⟨b,hb,rfl⟩|hp
  · have e : a.order s = a.order b := by
      rcases hb with rfl|hb
      · rfl
      cases s <;> cases b
      · rfl
      · exact hb
      · exact hb.symm
      · rfl
    rw [e]
    exact g
  · exact hp.precedes g

lemma Accepts.mono {p gap : ℝ} {z : S.clock.Osc → ℝ} (h : a.Accepts w s)
    (hz : a.Clear (fun _ => s) p gap z) :
    a.Clear w p gap z :=
  Drop.mono_prec hz (fun _ _ => h.precedes)

lemma Accepts.cone_subset {p : ℝ} (h : a.Accepts w s) :
    a.cone (fun _ => s) p ⊆ a.cone w p :=
  fun _ => h.mono

lemma exists_bilateral (h : a.Ordinary ∨ ∃ i j, a.Adjacent i j) :
    ∃ w : S.Reading, ∀ s, a.Accepts w s := by
  classical
  rcases h with h|⟨i,j,h⟩
  · exact ⟨fun _ => false, fun _ => .inl ⟨_, .inr h, rfl⟩⟩
  · have hne : i ≠ j := by
      obtain ⟨_,_,e,_⟩ := h
      have := a.nodup false
      simp [e, List.nodup_append'] at this
      tauto
    exact ⟨fun k => decide (k = .inl j), fun _ =>
      .inr ⟨i,j,h,by simpa, by simp,fun _ _ g => by simpa⟩⟩

/-- Rational native speeds exist. -/
lemma exists_integral_native (a : S.QuakeShape) (s : Bool) (p : Nat.Primes) :
    ∃ v : S.clock.Panel → ℝ, S.clock.Native p (a.order s) v ∧
      ∀ i, ∃ z : ℤ, v i = z := by
  classical
  let B := (a.order s).length
  let v : S.clock.Panel → ℝ :=
    Sum.elim (fun i => 2*B - (a.order s).idxOf i) (fun _ => 1)
  have lo i : (B : ℝ) < v (.inl i) := by
    have hi : ((a.order s).idxOf i : ℝ) < B :=
      Nat.cast_lt.mpr (List.idxOf_lt_length_iff.mpr (a.mem s i))
    simp only [v,Sum.elim_inl]
    linarith
  refine ⟨v,⟨?_,?_,?_⟩,?_⟩
  · rintro (i|i)
    · exact lt_of_le_of_lt (Nat.cast_nonneg _) (lo i)
    · exact zero_lt_one
  · apply List.pairwise_iff_getElem.mpr
    intro i j _ _ h
    simpa [v, (a.nodup s).idxOf_getElem]
  · intro i j
    have hp : (2:ℝ) ≤ (p.val : ℝ) := by exact_mod_cast p.property.two_le
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (lo i) (lt_of_lt_of_le (by norm_num) hp))
    exact le_trans (sub_le_self _ (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg _))
  · rintro (i|i)
    · exact ⟨2*B - (a.order s).idxOf i, by simp [v]⟩
    · exact ⟨1, by simp [v]⟩


lemma Accepts.exists_clear (h : a.Accepts w s) (p : Nat.Primes) (fee : ℝ) :
    ∃ z, a.Clear w p fee z := by
  obtain ⟨v,hv,-⟩ := a.exists_integral_native s p
  have hv' : a.Clear w p 0 _ := h.mono hv.spreadAxes
  obtain ⟨δ,hδ,hv''⟩ := Drop.exists_gt hv'
  refine ⟨(max fee 1 / δ) • _, Drop.mono_margin
    (Drop.smul hv'' (div_pos (lt_max_of_lt_right zero_lt_one) hδ)) ?_⟩
  rw [div_mul_cancel₀ _ hδ.ne']
  exact le_max_left ..

open Filter _root_.Topology

lemma Accepts.one_mem_closure (h : a.Accepts w s) (p : Nat.Primes) :
    1 ∈ closure (a.cone w p) := by
  obtain ⟨z,hz⟩ := h.exists_clear p 0
  have t : Tendsto (fun r : ℝ => r • z + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_id (x := (𝓝 (0:ℝ)))).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).smul_const z |>.add_const 1
  refine mem_closure_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact Drop.add_const (smul_dropCone hz hr)
    (Nat.one_le_cast.mpr p.property.one_lt.le) zero_le_one

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeShape

