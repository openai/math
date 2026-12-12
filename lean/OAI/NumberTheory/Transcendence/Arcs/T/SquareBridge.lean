module

public import OAI.NumberTheory.Transcendence.Arcs.T.SquareSpec
public import OAI.NumberTheory.Transcendence.Arcs.T.Square
import OAI.NumberTheory.Transcendence.Shared.SL2

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arcs.T.Square
open Surface SL2
open Curves (πpath)
open scoped unitInterval

lemma lift_exists {x y : X} (p : Path x y) : ∃ f : C(I, ℂ), ∀ t, proj (f t) = p t :=
  ⟨cover.liftPath p.toContinuousMap (sectionPt x) (p.source.trans (sectionPt x).prop.symm),
    fun t => congrFun (cover.liftPath_lifts ..) t⟩

lemma unique {α} (ha : IsSquare α) : α = raw := by
  rcases α with ⟨⟨f, h⟩, _⟩
  have e : @f = @raw.c.ev := by
    funext x y p
    induction p using Path.Homotopic.Quotient.ind with
    | mk p =>
      obtain ⟨u, hu⟩ := lift_exists p
      exact (ha p u hu).trans (square p u hu).symm
  subst f
  rfl

lemma lattice_iff (g : G) (v) : v ∈ lattice g ↔ proj (act g⁻¹ v) = 0 := by
  have iff (z : ℂ) : proj z = 0 ↔
      (∃ m : ℤ, (m : ℝ) = z.re) ∧ (∃ n : ℤ, (n : ℝ) = z.im) := by
    change (_, _) = (_, _) ↔ _
    simp only [Prod.mk.injEq, AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  rw [iff]
  constructor
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, by simp⟩, ⟨n, by simp⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨m, n, ?_⟩
    apply Eq.trans (act_act_inv _ _).symm
    congr 1
    simpa [← hm, ← hn] using (Complex.re_add_im (act g⁻¹ v)).symm

lemma net_eq {x y : X} (p : Path x y) :
    proj (raw.c.ev (.mk p)) = y - x := by
  obtain ⟨f, hf⟩ := lift_exists p
  rw [square p f hf, map_sub, hf, hf, p.source, p.target]

theorem square_torus_bridge : Bridge where
  lift := @lift_exists
  exists_unique := ⟨raw, square, fun _ h => unique h⟩
  examples α ha C R := by
    obtain rfl := unique ha
    have area : raw.area = 1 := by
      rw [Raw.area, MeasureTheory.measureReal_def, total (((R.volume _ _).mpr rfl))]
      simp
    refine ⟨area, fun g => ?_⟩
    obtain ⟨β, qb, hb⟩ := R.SL raw g
    have net {x y : X} (p : Path x y) :
        β.c.ev (.mk p) ∈ lattice g ↔ y = x := by
      rw [hb, lattice_iff, act_inv_act, net_eq, sub_eq_zero]
    have line {v} (hv : v ∈ lattice g) :
        ∃ p : Path (0:X) 0, β.c.ev (.mk p) = v ∧ β.Straight p := by
      let f : C(I, ℂ) := ⟨fun t => (t : ℝ) • act g⁻¹ v, by fun_prop⟩
      let p : Path (0:X) 0 := {
        toFun := fun t => proj (f t)
        continuous_toFun := oq.continuous.comp f.continuous
        source' := by simp [f]
        target' := by simpa [f] using (lattice_iff _ _).mp hv }
      have e : β.c.ev (.mk p) = v := by
        rw [hb, square p f (fun _ => rfl)]
        simp [f]
      refine ⟨p, e, fun t => ?_⟩
      rw [Raw.dev, hb, e, square _ (⟨fun s => f (Set.Icc.convexComb 0 t s),
        by fun_prop⟩) (fun _ => rfl)]
      simp [f]
      rw [← Complex.real_smul, map_smul, act_act_inv, Complex.real_smul]
    have active (p : Path (0:X) 0) (hp : β.Straight p) (t : I) :
        (t:ℝ) • β.c.ev (.mk p) ∈ lattice g ↔ p t = 0 := by
      rw [← hp t, Raw.dev, net, p.source]
    refine ⟨β, qb, hb, ?_, ?_, fun v => ?_⟩
    · rw [← R.area, qb, C.area_act, R.area, area]
    · ext v
      constructor
      · rintro ⟨p, rfl⟩
        exact (net p).mpr rfl
      · intro hv
        obtain ⟨p, e, _⟩ := line hv
        exact ⟨p, e⟩
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(net p).mpr rfl, fun t ht ht' hh => ?_⟩
      let s : I := ⟨t, ht.le, ht'.le⟩
      exact hp.internal s ht ht' ((active _ hp.straight s).mp hh)
    · rintro ⟨hv, hprim⟩
      obtain ⟨p, rfl, hp⟩ := line hv
      exact ⟨p, ⟨rfl, rfl, fun t h h' e => hprim _ h h' ((active _ hp t).mpr e),
        hp, fun hn => hprim (1/2) (by norm_num) (by norm_num) (by rw [hn, smul_zero, ← hn]; exact hv)⟩, rfl⟩

end OAI.NumberTheory.Transcendence.Arcs.T.Square
