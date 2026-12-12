module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ColumnBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.CoefficientBounds

/-!
# Scope jet bound up to the rim
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Real (exp log)
open MatrixApprox

open Line

variable [IsSurface S] {x : S} {z : ℂ}
variable {ι : Type} {P : ι → Port S} {s : Seed S ι} {i j : ι}
variable {t : Scope S} {f g h : S → ℂ} {L : Line S}
variable {p m n : ℕ}

omit [IsSurface S] in
lemma Scope.Ready.glass (ht : t.Ready s P) (hx : x ∈ wet P) : Glass s.line t x :=
  ⟨ht.coord _ hx,ht.frame _ hx⟩

variable [CompactSpace S]

lemma Weight.tri {X : Type} (w : Weight X) (f g : X → ℂ) (x : X) :
    w.size f x ≤ w.size (f-g) x + w.size g x := by
  simpa [Weight.size] using w.size_sub (f-g) (-g) x

lemma toExp (a : ℝ) : a ≤ exp a := by linarith [Real.add_one_le_exp a]
lemma Shade.edge (D : Shade s P) {ε : ℝ} (hε : 0 < ε) (hx : x ∈ wet P) (j : ι) :
    ∀ᶠ y in 𝓝 x, ∀ n l : ℕ, l < n →
      s.line.ink.size (s.sectionFn P j l) y ≤ exp (2*D.C + ε * n) := by
  have hh := (D.H.puff_down ((neg_nonpos.mpr hε.le).trans D.pos.le)).legal.sound j
  have hx' : x ∉ (puff P (-ε) j).disk := fun h => hx.2 (mem_iUnion.mpr ⟨j, by
    change x ∈ (P j).core
    simpa using (P j).disk_subset_core (neg_neg_of_pos hε) h⟩)
  filter_upwards [hh.closed.isOpen_compl.eventually_mem hx'] with y hy n l hl
  have cp := D.cp
  have hn : D.C ≤ D.C * exp (ε*n) :=
    le_mul_of_one_le_right cp.le (Real.one_le_exp_iff.mpr (by positivity))
  rw [Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (toExp (2*D.C)) (Real.exp_pos _).le)
  rw [two_mul,add_mul]
  by_cases hd : y ∈ (puff P D.b j).disk
  · refine (Weight.tri _ _ (s.polar P j l) _).trans (add_le_add ((D.inner j l hd).2.trans hn) ?_)
    rw [Seed.polar,polar_size,D.base.zero,sub_zero]
    have hz := lt_of_not_ge (mt (mem_add_disk hh ((D.H.legal.sound j).disk_target hd)).mpr hy)
    rw [div_eq_mul_inv]
    refine mul_le_mul (D.size j _ hd).1 ?_ (by positivity) cp.le
    refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le hz.le (l+1))).trans ?_
    rw [Real.exp_neg, inv_pow, inv_inv, ← Real.exp_nat_mul, mul_comm]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) hε.le)
  exact (D.outer j l hd).2.trans (by linarith)

lemma Sound.streak [Finite ι] (H : Sound s P) (ht : t.Ready s P) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ x ∈ wet P, ∀ p n : ℕ,
      MatSmall (C*p + ε*n) (s.jets P t p n x) := by
  obtain ⟨D⟩ := H.shade
  refine ((eventually_gt_atTop (0:ℝ)).and (evGlobal (leaky_wet H.legal).compact ?_)).exists
  intro x hx
  have g := ht.glass hx
  obtain ⟨a,ha,he⟩ := evExp
    (g.frame.ink_cont.inv₀ (s.line.ink.size_pos g.frame.2).ne')
  have hd := eventually_all.mpr (D.edge hε hx)
  have hn := eventually_all.mpr fun j => eventually_ne_nhds (wet_ne hx j)
  obtain ⟨c,hc,hb⟩ := g.cauchy (he.and (hd.and (g.eventually.and hn)))
  filter_upwards [tendsto_fst.eventually (eventually_ge_atTop (2*D.C+a+c)),
    tendsto_snd.eventually hb,tendsto_snd.eventually g.eventually,tendsto_snd.eventually hn]
    with z hz hval hg hne p n i j
  simp only [Seed.jets,Matrix.of_apply]
  rw [← H.cf_jet_of hg.focus hg.frame _ _ _ (hne j.1)]
  refine (hval (2*D.C + ε*n + a) _ ?_ _).trans (Real.exp_le_exp.mpr ?_)
  · rintro y ⟨hu,hv,hy,hw⟩
    rw [Real.exp_add]
    exact ⟨H.regular _ _ (hw j.1), s.line.ink.ratio_le hy.frame.2 hu (hv j.1 n _ j.2.isLt)⟩
  have hip : (i.val : ℝ)+1 ≤ p := by exact_mod_cast i.isLt
  nlinarith only [hz,hip,hc,ha,D.cp,Nat.cast_nonneg (α := ℝ) i.val]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
