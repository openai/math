module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Model

/-!
# Geometry and saturation of the replica space

For saturation pass the bound via distance to a closed convex set.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reel

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

variable {R : Type 1} [GateSystem R] [Coherent R]
variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]
variable {A B : Reel R}
variable [∀ A, Space (X A)] {n : ℕ}
open scoped unitInterval

omit [Nice X] [Coherent R] [∀ A, Nonempty (X A)] in
lemma tick_chord (a : A.birth ≤ n) (x y : X (A.obj n)) (t : I) :
    tick a (chord x y t) = chord (tick a x) (tick a y) t := by
  rw [tick, ← chord_pack', (isometry_run _).map_chord]; rfl

omit [Nice X] [Coherent R] [∀ A, Nonempty (X A)] in
lemma Seed.chord {x y : ∀ n, X (A.obj n)} (s : Seed x) (r : Seed y) (t : I) :
    Seed (fun n => chord (x n) (y n) t) := by
  filter_upwards [s,r] with n sx ry
  obtain ⟨a,e⟩ := sx
  obtain ⟨_,f⟩ := ry
  exact ⟨a, by rw [tick_chord,e,f]⟩

omit [Nice X] [Coherent R] in
lemma geoconvex_early (A : Reel R) : Geoconvex (A.early X) := by
  rintro _ ⟨x,s,h⟩ _ ⟨y,r,k⟩ t
  exact ⟨_, s.chord r t, WireLimit.Lim.chord (A := A.idx X) (x := x) (y := y) h k tendsto_const_nhds⟩

instance : Space (Rep X A) :=
  A.geoconvex_early.closure.space

lemma put_chord (a : A.birth ≤ n) (x y : X (A.obj n)) (t : I) :
    put a (chord x y t) = chord (put a x) (put a y) t :=
  eq_chord (by rw [dist_put, dist_put, dist_chord_left, mul_left_comm])
    (by rw [dist_put, dist_put, dist_chord_right, mul_left_comm])

lemma Model.chord {x y : ∀ n, X (A.obj n)} {p q : Rep X A}
    (h : Model x p) (k : Model y q) {s : ℕ → I} {t : I} (e : Tendsto s atTop (𝓝 t)) :
    Model (fun n => chord (x n) (y n) (s n)) (chord p q t) := by
  have c : Continuous (fun a : Rep X A × Rep X A × I => OAI.NumberTheory.Transcendence.Schanuel.CAT.chord a.1 a.2.1 a.2.2) := by fun_prop
  apply Tendsto.congr' _ ((c.tendsto _).comp
    (h.tendsto.prodMk_nhds (k.tendsto.prodMk_nhds e)))
  filter_upwards [eventually_ge_atTop A.birth] with n a
  simp [place_of_le a, put_chord]

instance [Saturated X] : Saturated (Rep X) where
  split {A B} p q := by
    have iso := isometry_pack_right (A := A) q
    have pr := (Geoconvex.range_iso iso).projects iso.isClosedEmbedding.isClosed_range.isComplete (Set.range_nonempty _) p
    obtain ⟨r,e⟩ := pr.mem
    refine ⟨r,?_⟩
    obtain ⟨x,h⟩ := exists_model p
    obtain ⟨y,k⟩ := exists_model q
    -- Fresh discrepancy plus the representation errors.
    have lim := ((h.pack k).dist ((h.pack k).run wakeG)).add
      (((tendsto_const_nhds (x := p)).dist h.tendsto).add (k.tendsto.dist (tendsto_const_nhds (x := q))))
    rw [dist_self, dist_self, add_zero, add_zero] at lim
    apply ge_of_tendsto lim
    filter_upwards [eventually_ge_atTop A.birth, eventually_ge_atTop B.birth] with n a b
    obtain ⟨z,hz⟩ := Saturated.split (A := A.obj n) (x n) (y n)
    apply le_trans (e.symm ▸ pr.dist_le (Set.mem_range_self (put a z)))
    apply le_trans (dist_triangle4 p (place n (x n)) (put a z ⊠ place n (y n)) _)
    rw [dist_pack_left, add_comm (dist p _), add_assoc]
    refine add_le_add ?_ le_rfl
    rw [place_of_le (A := A ◇ B) (max_le a b), place_of_le b, ← put_pack, dist_put]
    exact mul_le_mul_of_nonneg_left hz (shrink_pos n).le

end OAI.NumberTheory.Transcendence.PeriodBounds.Reel
