module

public import OAI.NumberTheory.Langlands.SeedAPI


/-!
# Upgrade a countable set of probes to a seed
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

namespace Watch

open WireSys

variable {B : Base} [B.R.NeutralTensor]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsCompactLie G]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

local notation:max "R₀" => B.R
local notation:max "P" => B.P
local notation:max "C" => Arith.ofN B.R

variable {X : B.R.N}


omit [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] in
theorem eval_continuous (z : TimeGroup G) :
    Continuous (fun x : D.sub.sys.pred X => D.eval z (D.sub.incl x)) := by
  simp only [D.eval_incl]
  apply Isometry.continuous; apply isometry_iff_dist_eq.mpr
  intro x y; rw [Emb.dist_app, Emb.dist_app]

variable [TangentAPI]

omit [BorelSpace G] in
theorem plant (cover : IsCover B D) (good : ∀ p, (B.P.spec p).Good)
    {Q : Set (Probe R₀ G)} (cnt : Q.Countable) (sub : Q ⊆ D.probes)
    (thin : ∀ᶠ p in cofinite, ThinStab Q P p) :
    ∃ Q', Seed P D Q' := by
  choose X x hx eq using fun q : Q => sub q.property
  choose a ha lim using fun q => mem_closure_iff_seq_limit.mp
    (cover.dense (X q) ⟨x q,hx q⟩)
  let b (q : Q) (n : ℕ) := D.sub.incl (a q n)
  obtain ⟨S,c,d⟩ := TopologicalSpace.exists_countable_dense (TimeGroup G)
  have := cnt.to_subtype
  have := c.to_subtype
  let f : Q × ℕ × S → Probe R₀ G :=
    fun i => D.probe _ (D.eval i.2.2.val (b i.1 i.2.1))
  refine ⟨Set.range f,Set.countable_range f,?_,?_,?_,?_⟩
  · rintro _ ⟨⟨q,n,z⟩,rfl⟩
    refine ⟨_,_,D.eval_mem z.val (b q n),?_,rfl⟩
    rw [cover.scales _ (D.sub.incl_mem _),EReal.mul_ne_bot]
    refine ⟨Or.inl ?_,Or.inr (ha q n),Or.inl ?_,Or.inl ?_⟩
    · simp
    · simp
    · exact_mod_cast (TimeGroup.scale_pos z.val).le
  · rintro _ ⟨i,rfl⟩
    exact cover.continuous.eval _
  · rintro _ ⟨⟨q,n,z⟩,rfl⟩
    refine (d.preimage (Homeomorph.mulLeft z.val).isOpenMap).mono ?_
    intro w hw
    exact ⟨(q,n,⟨z.val*w,hw⟩),by simp [f,D.shift_probe,D.eval_mul]⟩
  · filter_upwards [thin] with p hp e g hg
    have := good p
    refine hp e g ?_
    intro q hq w
    let r : Q := ⟨q,hq⟩
    have qr : D.probe (X r) (x r) = q := eq r
    rw [← qr]
    refine tendsto_nhds_unique_of_eventuallyEq
      (e.tendsto_tanDist_of_tendsto (B.P.spec p) (C (X r))
        ((eval_continuous w).continuousAt.tendsto.comp (lim r))
        ((eval_continuous (w*g)).continuousAt.tendsto.comp (lim r)))
      tendsto_const_nhds (Eventually.of_forall fun n => ?_)
    obtain ⟨z,hz⟩ := d.nonempty
    have u := hg _ (Set.mem_range_self (r,n,⟨z,hz⟩)) (z⁻¹*w)
    change e.tanDist _ (C (X r)) (D.eval _ (D.eval z (b r n)))
      (D.eval _ (D.eval z (b r n))) = 0 at u
    simpa only [← D.eval_mul,mul_assoc,mul_inv_cancel_left] using! u

end Watch
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
