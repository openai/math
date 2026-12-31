module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match.Local

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sync

/-!
# A common return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)
variable {γ : ReturnGerm B.P}

variable [GermExactAPI] [SpCylAPI]
variable (hd : IsCover B D) (hg : γ.Good)
variable (read : ReadsAll B)

def Fine (θ z : TimeGroup G) (k : G) : Prop :=
  ∀ q : Probe B D, ∀ ε > (0:ℝ), ∃ d > 0, lag hd hg θ z q d k < ε

include s read in
theorem common {θ : TimeGroup G} (clock : θ.1 = Multiplicative.ofAdd γ.time) :
    ∃ k, Fine hd hg θ 1 k := by
  classical
  by_contra! h
  unfold Fine at h
  push Not at h
  choose q e p bad using h
  let U (k : G) := {u | dist ((q k).face u) ((q k).face k) ≤ e k / 2}
  have nh (k) : U k ∈ 𝓝 k := near hd _ _ k (half_pos (p k))
  obtain ⟨t,_,o⟩ := isCompact_univ.elim_nhds_subcover U (fun k _ => nh k)
  have h : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ k ∈ t, x ≤ e k / 2 :=
    (eventually_all_finset t).mpr fun k _ =>
      mem_nhdsWithin_of_mem_nhds (ge_mem_nhds (half_pos (p k)))
  obtain ⟨δ,b,pδ⟩ := (h.and (show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin)).exists
  obtain ⟨c,hc,a⟩ := finite hd hg read clock s (t.image q) pδ
  obtain ⟨u,r⟩ := a 1 c hc (by simp)
  obtain ⟨k,m,g⟩ := mem_iUnion₂.mp (o (mem_univ u))
  have gu : dist ((q k).face u) ((q k).face k) ≤ e k / 2 := g
  linarith [bad k c hc, r (q k) (Finset.mem_image_of_mem q m), b k m,
    (lag_tri hd hg θ 1 (q k) hc k u).1]

omit [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [GermExactAPI] [SpCylAPI] in
theorem translate {θ : TimeGroup G} {k : G} (h : Fine hd hg θ 1 k) (z) :
    Fine hd hg (θ * (kLift k)⁻¹) z 1 := by
  intro q ε e
  let u : Probe B D := ⟨q.A, turn D _ z q.Y, q.mem.move z⟩
  obtain ⟨d,p,g⟩ := h u ε e
  refine ⟨d,p,?_⟩
  rw [lag, q.face_one, mul_inv_rev, inv_inv]
  simp only [lag, Chart.atWin, slow, fast, Probe.face, u, one_mul, ← turn_mul,
    mul_one, mul_assoc] at g ⊢
  exact g

include s read in
theorem uniform {θ : TimeGroup G} (clock : θ.1 = Multiplicative.ofAdd γ.time)
    (h : ∀ z, Fine hd hg θ z 1) (q : Probe B D) {ε} (he : 0 < ε) :
    ∃ c > 0, ∀ z d, 0 < d → d ≤ c * scale z → lag hd hg θ z q d 1 ≤ ε := by
  have p : 0 < ε / 3 := by positivity
  obtain ⟨c,hc,g⟩ := finite hd hg read clock s {q} p
  refine ⟨c,hc,fun z d dp b => ?_⟩
  obtain ⟨k,r⟩ := g z d dp b
  have l := r q (Finset.mem_singleton_self _)
  obtain ⟨d',dp',l'⟩ := h z q _ p
  linarith [
    (lag_tri hd hg θ z q dp 1 k).1,
    (lag_tri hd hg θ z q (lt_min dp dp') 1 k).2,
    lag_mono hd hg θ z q (min_le_left d d') k,
    lag_mono hd hg θ z q (min_le_right d d') 1]

include s hd hg read in
theorem synchronize : ∃ θ, Sync D γ θ := by
  let θ : TimeGroup G := (Multiplicative.ofAdd γ.time, 1)
  obtain ⟨k,h⟩ := common s hd hg read (θ := θ) rfl
  have c : (θ * (kLift k)⁻¹).1 = Multiplicative.ofAdd γ.time := by
    simp [kLift, θ]
  refine ⟨_, c, fun A Y m ε he => ?_⟩
  let q : Probe B D := ⟨A,Y,m⟩
  obtain ⟨r,p,g⟩ := uniform s hd hg read c (translate hd hg h) q he
  refine ⟨r,p,fun z d dp b => ?_⟩
  have l := g z d dp b
  rw [lag, q.face_one, div_le_iff₀ dp, mul_comm ε] at l
  exact l

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match
