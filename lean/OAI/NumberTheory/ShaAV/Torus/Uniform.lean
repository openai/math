module
public import OAI.NumberTheory.ShaAV.Torus.Chart
public import OAI.NumberTheory.ShaAV.Torus.Lattice
public import OAI.NumberTheory.ShaAV.Torus.Transport
public import OAI.NumberTheory.ShaAV.AV.Group

/-!
# Complex torus coordinates and metric comparison

Apply the elementary exponential construction. The range is all points:
it is open of finite index by compactness; choosing a positive integer n killing
the quotient, we see the range is exactly the n-fold multiples, hence Zariski
closed. Its finitely many cosets cover the irreducible variety, so there is
just one coset.
-/

public section

open Filter Topology Asymptotics
open OAI.NumberTheory.RankCircuits.EC

namespace SAV.Torus

variable (X : AV)

private theorem surj
    (h : ∀ f : X → X, X.Reg X f → X.IsClosed (Set.range f))
    (e : (Fin X.g → ℂ) →+ X) (he : Finite (X ⧸ e.range)) :
    Function.Surjective e := by
  letI := X.toPV.top
  haveI : IrreducibleSpace X := X.irred
  exact surj_of_irred
    (fun n z => h _ ((X.reg_add_left z).comp (X.reg_nsmul n))) e he

attribute [local instance] PV.euclidean PV.euclid_compact PV.euclid_t2 AV.euclid_group

local notation "W" => World.inf 1

private theorem compare (t : X ≃+ Torus X.g) (ht : Continuous t)
    (h : t =Θ[𝓝 0] (fun x => X.chord W x 0)) :
    ∃ C > (0 : ℝ), ∀ x y : X,
      dist (t x) (t y) ≤ C * X.chord W x y ∧
      X.chord W x y ≤ C * dist (t x) (t y) := by
  have hd : Continuous (fun z : X × X => dist (t z.1) (t z.2)) :=
    (ht.comp continuous_fst).dist (ht.comp continuous_snd)
  have hloc (x y : X) :
      (fun z => dist (t z.1) (t z.2)) =Θ[𝓝 (x,y)] (fun z => X.chord W z.1 z.2) := by
    rcases eq_or_ne x y with rfl|hne
    · have hs : Tendsto (fun z => z.1 - z.2) (𝓝 (x,x)) (𝓝 0) := by
        simpa using! (continuous_fst.sub continuous_snd).tendsto (x,x)
      have hb : (fun z => t (z.1 - z.2)) =Θ[𝓝 (x,x)] (fun z => X.chord W (z.1 - z.2) 0) :=
        ⟨h.1.comp_tendsto hs, h.2.comp_tendsto hs⟩
      simpa only [map_sub, dist_eq_norm] using hb.norm_left.trans (X.theta_sub x)
    · have hn : dist (t x) (t y) ≠ 0 := dist_ne_zero.mpr (t.injective.ne hne)
      exact isTheta_of_div_tendsto_nhds_ne_zero
        ((X.euclid_chord.tendsto (x,y)).div (hd.tendsto (x,y)) hn)
        (div_ne_zero ((X.chord_pos W).mpr hne).ne' hn)
  obtain ⟨C,hC,hb⟩ := global_theta
    (fun z : X × X => dist (t z.1) (t z.2)) (fun z => X.chord W z.1 z.2)
    (fun _ => dist_nonneg) (fun _ => X.chord_nonneg ..) (fun z => hloc z.1 z.2)
  exact ⟨C,hC,fun x y => hb (x,y)⟩

/-- Complex uniformization from properness and the local analytic disc. -/
theorem uniform [DiscKit] (hp : ∀ X : AV, Nonempty X.Params)
    (h : ∀ (X : AV) (f : X → X), X.Reg X f → X.IsClosed (Set.range f)) :
    BaseUniform := by
  intro X
  obtain ⟨p⟩ := hp X
  obtain ⟨c,hc⟩ := p.exists_localChart
  have hs := surj X (h X) c.exp
    (c.exp.range.quotient_finite_of_isOpen c.exp_open.isOpen_range)
  have hg : Module.finrank ℝ (Fin X.g → ℂ) = 2 * X.g := by
    rw [Module.finrank_pi_fintype]
    simp [Nat.mul_comm]
  obtain ⟨t,ht,ht',hb⟩ := c.exists_torus hs hg
  refine ⟨t, ?_, compare X t ht (hb.trans hc)⟩
  exact @Continuous.mk _ _ _ X.toPV.top _ fun s h => ht'.isOpen_preimage s (X.euclidean_le s h)

end SAV.Torus
