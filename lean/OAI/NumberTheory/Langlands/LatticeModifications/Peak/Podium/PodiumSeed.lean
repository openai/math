module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium.PodiumFare
import OAI.NumberTheory.Langlands.Price.WindowSill
import OAI.NumberTheory.Langlands.FareUtil
import OAI.NumberTheory.Langlands.Price.PolyHolo

/-! Raw lift has seed growth, by mass recovery. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium

open Langlands

open Lab Langlands.DG _root_.Filter Topology

variable {V : Podium} {K : Key} {η A : ℝ}

/- Extend eventual non-strict inequality from positive rationals. -/
lemma eventually_real {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g)
    (h : ∀ᶠ a : ℚ in 𝓝[>] 0, f a ≤ g a) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), f a ≤ g a := by
  obtain ⟨δ,d,p⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have d' : 0 < (δ:ℝ) := by exact_mod_cast d
  filter_upwards [Ioo_mem_nhdsGT d'] with a ha
  by_contra! lt
  obtain ⟨r,hr,gr⟩ := Rat.denseRange_cast.exists_mem_open
    (show IsOpen (Set.Ioo 0 (δ:ℝ) ∩ {x | g x < f x}) from
      isOpen_Ioo.inter (isOpen_lt cg cf)) ⟨a,ha,lt⟩
  exact (show f r ≤ g r from p (show r ∈ Set.Ioo 0 δ from ⟨by exact_mod_cast hr.1,
      by exact_mod_cast hr.2⟩)).not_gt gr

public lemma Tiny.seed_growth (h : V.Valid K η) (s : V.Sharp K A)
    {C : DGCat.{0}} {G : Enh C V.C} {f : Hear C} {vol : ℝ}
    (tiny : V.Tiny K vol G f) (hv : 0 < vol)
    {z : ℂ} (hz : 0 < z.im) (X : C.Obj) :
    ∃ b : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ),
      (V.P.price (pos z ⟨0,t⟩)).mass (G.ob X) ≤ b * t^K.d := by
  have tend := (tiny.on_axis h hv hz X).fare_m
  let b := |(vol • f z X).m| + 1
  have nn : 0 ≤ b := by unfold b; positivity
  have bb : (vol • f z X).m < b :=
    (le_abs_self _).trans_lt (lt_add_one _)
  have edge : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), (V.fare z (-a) (G.ob X)).m ≤ b * a^K.d := by
    refine eventually_real (Fare.continuous_m.comp (h.edge_cont hz _)) (by fun_prop) ?_
    filter_upwards [self_mem_nhdsWithin, tend.eventually (ge_mem_nhds bb)]
      with a (ha : 0 < a) e
    rwa [Fare.smul_m, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity),
      ← Complex.ofReal_ratCast] at e
  obtain ⟨F,q⟩ := s.drop z hz
  have v := q.initial.toVertical q.poly.isPolyOn (Nat.cast_nonneg _)
  let c := Real.exp (64*K.D + 2)
  refine ⟨c * b * 3 ^ K.d, ?_⟩
  obtain ⟨δ,d,p⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp edge
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ/3 from div_pos d (by norm_num))] with t ht
  obtain ⟨a,⟨lo,hi⟩,bd⟩ := v.sill_mass q.poly.holoOn (G.ob X) ht.1
  have ap := ht.1.trans_le lo
  calc
    _ ≤ c * (V.fare z (-a) (G.ob X)).m :=
      ge_of_tendsto ((h.edge_limit hz a _).fare_m.const_mul _)
        (eventually_mem_nhdsWithin.mono (fun y hy => bd y hy))
    _ ≤ c * (b * a^K.d) :=
      mul_le_mul_of_nonneg_left (p (show a ∈ Set.Ioo 0 δ from
        ⟨ap, by linarith [ht.2]⟩)) (Real.exp_pos _).le
    _ ≤ c * (b * (3*t)^K.d) := by
      have : 0 < c := Real.exp_pos _
      gcongr
    _ = _ := by rw [mul_pow]; ring

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Podium
