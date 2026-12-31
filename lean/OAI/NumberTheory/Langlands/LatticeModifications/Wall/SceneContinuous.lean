module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneAct
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Topology

import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw
import OAI.NumberTheory.Langlands.WittVector.LocalRing

/-! Continuity of the rational action for boxes. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Filter Topology Gauge _root_.OAI.NumberTheory.Langlands.Witt
open scoped Laurent.PAdic

namespace FieldOver

variable {G : Ground} (F : FieldOver G)

local notation "L" => Laurent G.p (unitBall F.K)

private lemma eventually_lift :
    ∀ᶠ a : MatFamily G.n G.E L in 𝓝 0,
      ∃ x : Gauge G.n G.E F.W, MatFamily.map Laurent.of (matrix x) = 1 + a := by
  have ev : ∀ᶠ a : MatFamily G.n G.E L in 𝓝 0, ∀ e i j, (a e i j).Fil 1 := by
    refine eventually_all.mpr fun e => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    exact (((continuous_apply e).matrix_elem i j).tendsto _).eventually
      ((Laurent.isOpen_fil 1).mem_nhds (show Laurent.Fil 0 1 from by simp))
  filter_upwards [ev] with a ha
  choose b hb using fun e i j => Laurent.fil_zero_iff.mp (show Laurent.Fil (a e i j) 0 from
    fun k hk => ha e i j k (lt_trans hk zero_lt_one))
  let c : MatFamily G.n G.E F.W := fun e => Matrix.of (b e)
  have hc : MatFamily.map WittVector.constantCoeff c = 0 :=
    funext fun e => Matrix.ext fun i j =>
      (Laurent.fil_of_iff _).mp ((hb e i j).symm ▸ ha e i j) 0 (by decide)
  have hu : IsUnit (1 + c) := by
    rw [← Step.isUnit_map (WittVector.isLocalHom_constantCoeff ..),map_add,hc,map_one,add_zero]
    exact isUnit_one
  obtain ⟨x,hx⟩ := Step.exists_gauge hu
  have hc' : MatFamily.map Laurent.of c = a :=
    funext fun e => Matrix.ext (hb e)
  exact ⟨x, by rw [hx,map_add,map_one,hc']⟩

lemma eventually_close_one (s : ℝ) (x : Coset G.n G.E F.W F.Frame) :
    ∀ᶠ g : G.J in 𝓝 1, Coset.Close (F.depth s) x (F.gauge g • x) := by
  let ι := Ideal.Quotient.mk (F.depth s)
  let D := MatFamily.map (n := G.n) (E := G.E) (ι.comp Witt.Frame.of)
  let m := MatFamily.map (n := G.n) (E := G.E) ι
  have sur (b) : ∃ a, D a = m b := by
    choose a ha using fun e i j => Witt.Frame.approx (b e i j) (s / Real.log G.p)
    exact ⟨(fun e => Matrix.of (a e)),funext fun e => Matrix.ext fun i j =>
      (Ideal.Quotient.eq.mpr (ha e i j)).symm⟩
  obtain ⟨x,rfl⟩ := Coset.mk_surjective x
  obtain ⟨a,ha⟩ := sur (matrix x)
  obtain ⟨b,hb⟩ := sur (matrix x⁻¹)
  let J := _root_.OAI.NumberTheory.Langlands.LatticeModifications.J.gauge.comp (_root_.OAI.NumberTheory.Langlands.LatticeModifications.J.map (n := G.n) (σ := G.σ)
    (p := G.p) (algebraMap G.k (unitBall F.K)))
  have hJ : Continuous fun g => matrix (J g) :=
    continuous_pi fun e => continuous_matrix fun i j =>
      (Laurent.continuous_map _).comp (_root_.OAI.NumberTheory.Langlands.LatticeModifications.J.continuous_entry e i j)
  have lim : Tendsto (fun g => b * (matrix (J g) - 1) * a) (𝓝 1) (𝓝 0) := by
    have ct : Continuous (fun g => b * (matrix (J g) - 1) * a) :=
      (continuous_const.mul (hJ.sub continuous_const)).mul continuous_const
    simpa only [map_one,sub_self,mul_zero,zero_mul] using ct.tendsto 1
  filter_upwards [lim.eventually F.eventually_lift] with g hg
  obtain ⟨y,hy⟩ := hg
  change Coset.Close _ (Coset.mk _ x) (Coset.mk _ (F.gauge g * x))
  refine Coset.close_mk.mpr ⟨y,matrix_injective ?_⟩
  simp only [map_mul,matrix_map]
  change m (matrix x) * D (MatFamily.map Laurent.of (matrix y)) =
    D (matrix (J g)) * m (matrix x)
  rw [hy,map_add,map_mul,map_mul,map_sub,map_one,ha,hb,mul_add,mul_one,← mul_assoc,
    ← mul_assoc,← map_mul,matrix_mul_matrix_inv,map_one,one_mul,sub_mul,one_mul,
    add_sub_cancel]

end FieldOver

namespace Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} (C : Scene S F)

lemma eventually_near_one (d : S.Depths) (x : C.Strings) :
    ∀ᶠ g : R.JAll in 𝓝 1, C.Near d x (g • x) := by
  refine eventually_all.mpr fun i => ?_
  have ev : ∀ᶠ g : R.JAll in 𝓝 1, ∀ j, Coset.Close (F.depth (d i (.inl j)))
      ((x i).lat j) (F.gauge (g i) • (x i).lat j) :=
    eventually_all.mpr fun j => by
      have lim : Tendsto (fun g : R.JAll => g i) (𝓝 1) (𝓝 1) :=
        (continuous_apply i : Continuous (fun g : R.JAll => g i)).tendsto _
      have h := lim.eventually (F.eventually_close_one (d i (.inl j)) ((x i).lat j))
      exact h
  exact ev.mono (fun _ h => ⟨h,fun _ => .refl ..⟩)

lemma eventually_near (d : S.Depths) (x : C.Strings) (g : R.JAll) :
    ∀ᶠ g' : R.JAll in 𝓝 g, C.Near d (g • x) (g' • x) := by
  have lim : Tendsto (g⁻¹ * ·) (𝓝 g) (𝓝 1) :=
    inv_mul_cancel g ▸ (continuous_const.mul continuous_id').tendsto g
  filter_upwards [lim.eventually (C.eventually_near_one d x)] with g' h
  simpa only [← mul_smul,mul_inv_cancel_left] using h.smul g

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
