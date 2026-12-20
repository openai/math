module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Ribbon
public import OAI.NumberTheory.RankCircuits.LT.Geo.Radial

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open MeasureTheory Filter Topology Set
open scoped CompactlySupported

variable {L H : Type} [CommGroup L] [TopologicalSpace L]
    [Group H] [TopologicalSpace H]

variable {P : Type} [TopologicalSpace P] [MeasurableSpace H]

/-- Sum-one weight on a lattice (indexed by Λ). -/
def Curtain {Λ : Type} (ℓ : Λ → L) (w : C_c(L, ℂ)) : Prop :=
  ∀ z, HasSum (fun t => w (ℓ t * z)) 1

namespace Ribbon

variable {μ : Measure H} {χ : H → P} {orbit : H → H} {i : L →* H}
    {r : L → P} (a : Ribbon μ χ orbit i r 1)
include a

variable [IsTopologicalGroup L] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [BorelSpace H]
    [μ.IsHaarMeasure] [T2Space P]

private theorem localize (g₀ : H) :
    ∃ U ∈ 𝓝 (orbit g₀), ∀ f : C_c(H, ℂ), tsupport f ⊆ U →
      ∃ (e : Eye i) (ψ : C_c(H, ℂ)),
        tsupport ψ ⊆ e.dom ∧ (∀ z ∈ e.q '' tsupport ψ, r z = r 1 → z = 1) ∧
        (∀ g, ψ (i (e.q g)⁻¹ * g) = f (orbit g)) ∧
        ∀ p, Continuous p →
          ∫ x, f x * p (χ x) ∂μ = ∫ g, ψ g * p (r (e.q g)) ∂μ := by
  obtain ⟨e,F,d,one,cc,jac⟩ := a.charts g₀
  have nhds : ∀ᶠ g in 𝓝 g₀, g ∈ e.dom ∧ (r (e.q g) = r 1 → e.q g = 1) :=
    (e.op.eventually_mem d).and ((e.cont.continuousAt (e.op.mem_nhds d)).eventually
      (by rw [one]; exact a.isolates))
  obtain ⟨u,j,tide,src,_,fu,small⟩ := (jac _ d one).2.small nhds
  have dom : u.source ⊆ e.dom := fun _ h => (small h).1
  have cast (x) (hx : x ∈ u.source) : χ (u x) = r (e.q x) := by
    rw [← fu hx]; exact cc _ (dom hx)
  have base (x) (hx : x ∈ u.source) (h : e.q x = 1) :
      u x = orbit x ∧ j x = 1 :=
    ⟨(fu hx).symm.trans (jac _ (dom hx) h).1,
      ((jac _ (dom hx) h).2.unique ⟨_,_,tide,hx,rfl,fu⟩).symm⟩
  rw [← (base _ src one).1]
  refine ⟨_,u.open_target.mem_nhds (u.map_source src), ?_⟩
  intro f hs
  have k := f.hasCompactSupport.isCompact.image_of_continuousOn (u.continuousOn_symm.mono hs)
  have sub : u.symm '' tsupport f ⊆ u.source := image_subset_iff.mpr fun _ h => u.map_target (hs h)
  have ct : ContinuousOn (fun g => (j g : ℂ) * f (u g)) u.source :=
    (Complex.continuous_ofReal.comp_continuousOn tide.cont).mul (f.continuous.comp_continuousOn u.continuousOn)
  obtain ⟨ψ,eq,kψ⟩ := Fog.extend u.open_source ct k sub fun x hx hn =>
    ⟨_,subset_tsupport _ (right_ne_zero_of_mul hn),u.left_inv hx⟩
  have s := kψ.trans sub
  refine ⟨e,ψ,s.trans dom,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (small (s hx)).2
  · intro g
    let n := i (e.q g)⁻¹ * g
    change ψ n = _
    by_cases hn : n ∈ u.source
    · have gd := (e.mem ..).mp (dom hn)
      have b := base n hn ((e.q_mul _ g gd).trans (inv_mul_cancel _))
      rw [eq hn]
      change (j n : ℂ) * f (u n) = _
      rw [b.1,b.2,Complex.ofReal_one,one_mul, show orbit n = _ from a.act ..]
    · have : ψ n = 0 := not_not.mp fun h => hn (s (subset_tsupport _ h))
      rw [this]
      symm
      by_contra h
      apply hn
      let x := u.symm (orbit g)
      have tgt := hs (subset_tsupport _ h)
      have hx : x ∈ u.source := u.map_target tgt
      have ux : u x = orbit g := u.right_inv tgt
      have qx := (small hx).2 (by rw [← cast _ hx,ux,a.on_orbit])
      obtain ⟨t,tx⟩ := (a.stabilizer x g).mp (((base x hx qx).1).symm.trans ux)
      have nx : n = x := by
        unfold n
        rw [← tx,e.q_mul _ _ (dom hx),qx,mul_one,map_inv,inv_mul_cancel_left]
      rwa [nx]
  · intro p pc
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := u.target) (f := fun x => f x * _),
        tide.integral (show Continuous (fun x => f x * p (χ x)) from
          f.continuous.mul (pc.comp a.cast_cont)),
        ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := u.source)
          (f := fun g => ψ g * _)]
    · refine setIntegral_congr_fun u.open_source.measurableSet fun x hx => ?_
      simp [eq hx,cast _ hx,mul_assoc]
    · exact fun x hx => not_not.mp fun h => hx (s (subset_tsupport _ (left_ne_zero_of_mul h)))
    · exact fun x hx => not_not.mp fun h => hx (hs (subset_tsupport _ (left_ne_zero_of_mul h)))

variable [T2Space L] [LocallyCompactSpace L] [SecondCountableTopology L]
    [MeasurableSpace L] [BorelSpace L]

/-- Sum over the lattice to get the orbit function; integrate to get the
trace contribution. Then this trace contribution is the radial density at
1 of a scalar multiple of pushforward to characteristic parameters. -/
theorem density (ν : Measure L) [ν.IsHaarMeasure] {Λ : Type} {ℓ : Λ → L} {w : C_c(L, ℂ)}
    (hw : Curtain ℓ w) (f : C_c(H, ℂ)) :
    ∃ b : C_c(H, ℂ), (∀ g, HasSum (fun t => b (i (ℓ t) * g)) (f (orbit g))) ∧
      Radial ν r (fun p => (∫ z, w z ∂ν) * ∫ x, f x * p (χ x) ∂μ) (∫ g, b g ∂μ) := by
  induction f using Fog.induction with
  | zero => exact ⟨0,fun g => hasSum_zero, by simpa using (Radial.zero (ν := ν) (r := r))⟩
  | @add f f' h h' =>
    obtain ⟨b,u,v⟩ := h
    obtain ⟨b',u',v'⟩ := h'
    refine ⟨b+b', fun g => (u g).add (u' g), ?_⟩
    simp only [CompactlySupportedContinuousMap.add_apply,
      integral_add (μ := μ) b.integrable b'.integrable]
    refine (v.add v' a.rad_cont).congr fun p pc => ?_
    have cp : Continuous (fun x => p (χ x)) := pc.comp a.cast_cont
    simp [add_mul,integral_add (μ := μ) (Fog.mul_integrable f cp) (Fog.mul_integrable f' cp),mul_add]
  | loc y =>
    by_cases hy : χ y = r 1
    · obtain ⟨g₀,rfl⟩ := (a.cast _).mp hy
      obtain ⟨U,u,loc⟩ := a.localize g₀
      refine ⟨U,u,fun f hs => ?_⟩
      obtain ⟨e,ψ,s,isol,read,change⟩ := loc f hs
      obtain ⟨D,b,sd,db,eq,push⟩ := e.distribute a.inc_cont ν μ w ψ s
      refine ⟨b, ?_, D,db,fun z h => isol z (sd h), univ,univ_mem,?_⟩
      · intro g
        simp_rw [eq,read,a.act]
        by_cases hz : f (orbit g) = 0
        · simp [hz]
        · rw [← read] at hz
          have d := (e.mem ..).mp (s (subset_tsupport _ hz))
          simp_rw [e.q_mul _ _ d]
          simpa only [one_mul] using (hw (e.q g)).mul_right (f (orbit g))
      · intro p pc _
        simp only [change p pc]
        exact (push (fun z => p (r z)) (pc.comp a.rad_cont)).symm
    · obtain ⟨U,V,u,v,yU,one,dis⟩ := t2_separation hy
      refine ⟨_, (u.preimage a.cast_cont).mem_nhds yU, ?_⟩
      intro f hs
      refine ⟨0, fun g => ?_, ?_⟩
      · have z : f (orbit g) = 0 := not_not.mp fun h =>
          disjoint_left.mp dis (show χ _ ∈ U from hs (subset_tsupport _ h)) (by rwa [a.on_orbit])
        rw [z]; exact hasSum_zero
      · simp only [CompactlySupportedContinuousMap.zero_apply,integral_zero]
        refine Radial.zero.congr_near (v.mem_nhds one) fun p _ sp => ?_
        have van (x) : f x * p (χ x) = 0 := not_not.mp fun h =>
          disjoint_left.mp dis (show χ _ ∈ U from hs (subset_tsupport _ (left_ne_zero_of_mul h)))
            (sp (right_ne_zero_of_mul h))
        simp [van]

end Ribbon

end OAI.NumberTheory.RankCircuits.LT.Geo
