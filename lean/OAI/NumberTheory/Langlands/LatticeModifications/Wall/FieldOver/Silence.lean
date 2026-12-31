module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Anchor
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Topology

/-!
# Local compact motion on separated lattices

For a fixed depth and debt bound some neighborhood of the identity
acts silently: fixes every lattice through that depth, if the lattice
has gauge debt within the bound. Also anchor stability.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver

open _root_.OAI.NumberTheory.Langlands.Witt Gauge Filter Topology

variable {G : Ground} (F : FieldOver G)

open Laurent.PAdic in
private lemma eventEntry (s : ℝ) (a : ℤ) :
    ∀ᶠ g : G.J in 𝓝 1,
      ∀ e i j, (matrix (F.gauge g) - 1) e i j ∈ Frame.fil G.p F.K s a := by
  simp only [eventually_all]
  intro e i j
  have c : ContinuousAt (fun g : G.J => (J.gauge g e).val i j) 1 :=
    (J.continuous_entry e i j).continuousAt
  filter_upwards [(Laurent.nhds_basis_fil _).tendsto_right_iff.mp c a trivial] with g h
  let f := algebraMap G.k (unitBall F.K)
  change Laurent.Fil ((J.gauge g e).val i j - _) a at h
  rw [← show matrix (F.gauge 1) = 1 by simp]
  change Frame.of (Laurent.map f _) - Frame.of (Laurent.map f _) ∈ _
  rw [← map_sub, ← map_sub]
  exact Frame.mem_fil.mpr ⟨_, h.map f, by simp⟩

lemma silence (s : ℝ) (a : ℤ) :
    ∀ᶠ g : G.J in 𝓝 1, ∀ x : Gauge G.n G.E F.Frame,
      (∀ e i j, matrix x e i j ∈ Frame.fil G.p F.K (s / Real.log G.p) a) →
      (∀ e i j, matrix x⁻¹ e i j ∈ Frame.fil G.p F.K (s / Real.log G.p) a) →
      Coset.Close (Tags.depth G.p F.K s) (Coset.mk F.W x) (F.gauge g • Coset.mk F.W x) := by
  let d := s / Real.log G.p
  filter_upwards [F.eventEntry d (1 - a - a)] with g hg x h k
  have h' : Coset.Close (Frame.ideal G.p F.K d)
      (Coset.mk F.W 1) (Coset.mk F.W (x⁻¹ * (F.gauge g * x))) := by
    apply Coset.close_one
    rw [show matrix (x⁻¹ * (F.gauge g * x)) - 1 =
        matrix x⁻¹ * ((matrix (F.gauge g) - 1) * matrix x) by
      rw [sub_mul, one_mul, mul_sub, ← map_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one]]
    intro e i j
    rw [Pi.mul_apply, Matrix.mul_apply, show (1 : ℤ) = a + (1 - a - a + a) by omega]
    refine sum_mem fun l _ => Frame.mul_mem_fil (k ..) ?_
    rw [Pi.mul_apply, Matrix.mul_apply]
    exact sum_mem fun _ _ => Frame.mul_mem_fil (hg ..) (h ..)
  have z : Coset.Close (Tags.depth G.p F.K s)
      (Coset.mk F.W (x * 1)) (Coset.mk F.W (x * (x⁻¹ * (F.gauge g * x)))) :=
    h'.smul (Congr.refl _ x)
  rw [mul_one, mul_inv_cancel_left] at z
  exact z

lemma stable_center (s : ℝ) (x : Coset G.n G.E F.W F.Frame) :
    ∀ᶠ g : G.J in 𝓝 1, Coset.Close (Tags.depth G.p F.K s) x (F.gauge g • x) := by
  cases x
  rename_i x
  have z (y : Gauge G.n G.E F.Frame) :
      ∀ᶠ a in atBot, ∀ e i j, matrix y e i j ∈ Frame.fil G.p F.K (s / Real.log G.p) a := by
    simp only [eventually_all]
    intro e i j
    obtain ⟨b, h⟩ := Frame.exists_fil (matrix y e i j) (s / Real.log G.p)
    exact (eventually_le_atBot b).mono fun _ l => Frame.fil_anti le_rfl l h
  obtain ⟨a, u, v⟩ := ((z x).and (z x⁻¹)).exists
  exact (F.silence s a).mono fun _ h => h x u v

lemma stable_anchors (s : ℝ) (n : ℕ) :
    ∀ᶠ g : G.J in 𝓝 1, ∀ x : Coset G.n G.E F.W F.Frame,
      x.Anchored s n → (F.gauge g • x).Anchored s n := by
  filter_upwards [eventually_all.mpr fun i : Fin (n + 1) =>
    F.stable_center s (Coset.anchor i)] with g h
  rintro x ⟨i, l, c⟩
  exact ⟨i, l, (c.smul (Congr.refl _ _)).trans (h ⟨i, by omega⟩).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver
