module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Boxes

/-!
# Basic probe limits
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections

namespace Probe

variable {L : ℝ} {q : Probe L}

theorem scale_pos (i : Index) : 0 < scale i := Real.exp_pos _

theorem beta_pos (q : Probe L) (i : Index) : 0 < q.beta i :=
  mul_pos (scale_pos i) (q.high i).mass_pos

theorem eventually_iff {p : Index → Prop} :
    (∀ᶠ i in q.flt, p i) ↔
       ∀ᶠ k in q.outer, ∀ᶠ n in (q.innerU : Filter ℤ), p (k, n) :=
  Iff.rfl

theorem eventually {p : Index → Prop}
    (h : ∀ᶠ k in q.outer, ∀ᶠ n in (q.innerU : Filter ℤ), p (k, n)) :
    ∀ᶠ i in q.flt, p i :=
  eventually_iff.mpr h

theorem fst_outer (q : Probe L) :
    Tendsto Prod.fst q.flt q.outer :=
  tendsto_iff_forall_eventually_mem.mpr fun _ h =>
    eventually ((eventually_mem_set.mpr h).mono fun _ hk => eventually_const.mpr hk)

theorem Valid.eventually {p : Index → Prop} (v : q.Valid)
    (h : ∀ᶠ k in q.outer, ∀ᶠ n in atTop, p (k, n)) :
    ∀ᶠ i in q.flt, p i :=
  Probe.eventually (h.mono fun _ hk => v.large hk)

theorem Valid.snd_atTop (v : q.Valid) :
    Tendsto Prod.snd q.flt atTop :=
  tendsto_iff_forall_eventually_mem.mpr fun _ h =>
    v.eventually (Eventually.of_forall fun _ => h)

theorem Valid.tendsto {X} [TopologicalSpace X] {f : Index → X} {g : ℕ → X} {l : X}
    (v : q.Valid) (g_lim : Tendsto g q.outer (𝓝 l))
    (h : ∀ᶠ k in q.outer, Tendsto (fun n => f (k,n)) atTop (𝓝 (g k))) :
    Tendsto f q.flt (𝓝 l) :=
  tendsto_iff_forall_eventually_mem.mpr fun _ hs =>
    v.eventually <| (h.and (g_lim.eventually (eventually_mem_nhds_iff.mpr hs))).mono
      (fun _ hk => hk.1.eventually hk.2)

theorem mass_eq (q : Probe L) (i : Index) : (q.high i).mass = (q.ref i.1).mass :=
  mass_shift ..

theorem Valid.lo_high (v : q.Valid) (i : Index) : (q.high i).band.lo = i.2 := by
  rw [high, Box.shift_band, FBand.shift_lo, v.lo, zero_add]

theorem Valid.lower_high (v : q.Valid) (i : Index) : (q.high i).band.lower = scale i :=
  congrArg Real.exp (v.lo_high i)

theorem Valid.ref_mass (v : q.Valid) :
    Tendsto (fun k => (q.ref k).mass) q.outer (𝓝 0) := by
  simpa only [Box.mass, mul_zero] using v.thin.mul v.narrow

theorem Valid.mass (v : q.Valid) :
    Tendsto (fun i => (q.high i).mass) q.flt (𝓝 0) :=
  (v.ref_mass.comp q.fst_outer).congr fun i => (mass_eq q i).symm

theorem Valid.age (v : q.Valid) :
    Tendsto (fun i => (q.high i).age) q.flt (𝓝 0) :=
  v.thin.comp q.fst_outer

theorem Valid.fit (v : q.Valid) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ i in q.flt, (q.high i).mass < d :=
  v.mass.eventually (gt_mem_nhds hd)

theorem Valid.apart (v : q.Valid) (B : Box L) :
    ∀ᶠ i in q.flt, Apart (q.high i) B :=
  let h := tendsto_intCast_atTop_atTop.comp v.snd_atTop
  (h.eventually (eventually_ge_atTop B.band.hi)).mono fun i hi =>
    (Apart.of_le ((v.lo_high i).symm ▸ hi : B.band.hi ≤ (q.high i).band.lo)).symm

theorem Valid.family [DecidableEq (Box L)] (v : q.Valid)
    {B : Box L} {d : ℝ} (h : B.mass < d) :
    ∀ᶠ i in q.flt, Family d {q.high i, B} :=
  ((v.apart B).and (v.fit <| sub_pos.mpr h)).mono fun _ hi =>
    hi.1.family (le_sub_iff_add_le.mp hi.2.le)

theorem beta_atTop (q : Probe L) (k : ℕ) :
    Tendsto (fun n => q.beta (k,n)) atTop atTop := by
  simp only [beta, mass_eq]
  exact (Real.tendsto_exp_atTop.comp tendsto_intCast_atTop_atTop).atTop_mul_const'
    (q.ref k).mass_pos

theorem Valid.beta (v : q.Valid) : Tendsto q.beta q.flt atTop :=
  tendsto_iff_forall_eventually_mem.mpr fun _ hs =>
    v.eventually <| Eventually.of_forall fun k => (q.beta_atTop k).eventually hs

end Probe
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
