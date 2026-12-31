module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source.Differentiate
import OAI.NumberTheory.Langlands.HilbRep.ASmoothBasic
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source.Anchors

/-!
# Evaluation in all plays

Transfer the level functionals by expressing them in derivatives
and using the common anchors. Check consistency and automorphy
after a common smoother (cutting the level as needed); identities
hold on all plays if they hold in the source.
-/

open Filter MeasureTheory Topology
open scoped InnerProductSpace

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source

open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {P : Source (MGL n (Adele F))}

local notation "G" => MGL n (Adele F)

variable {ι : Type}

/-- Evaluation for each play, with a common vector representer after smoothing. -/
structure Evaluator (r : AutoRealization P.π) (S : AutoApprox n F) (A : Arena P ι) where
  eval {Q} (R : A.Play Q) : AutoRealization Q.π
  source : (eval A.original).eval = r.eval
  bound : ∃ d C, 0 < C ∧ ∀ {Q} (R : A.Play Q), Q.π.IsSobolev d C (eval R).eval
  β : ℕ → G → A.V
  inner {Q} (R : A.Play Q) (i g x) :
    ⟪R.vec (β i g), x⟫_ℂ = (eval R).form (S.op Q.π i x) g

/-- Preliminary level functionals. -/
structure PartialEval (r : AutoRealization P.π) (A : Arena P ι) where
  L {Q} (R : A.Play Q) : ℕ → (Q.π.ASmooth →L[ℂ] ℂ)
  source {m} (hm : 0 < m) : ∀ v ∈ P.π.aLevel m, r.eval v = L A.original m v
  bound : ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ {Q} (R : A.Play Q),
    ∀ m : ℕ, 0 < m → ∀ v, ‖L R m v‖ ≤ C * m ^ d * Q.π.aSemi d v
  represent {T} (h : P.Transfers T) (m : ℕ) :
    ∃ y, ∀ {Q} (R : A.Play Q) x, ⟪R.vec y, x⟫_ℂ = L R m (T Q x)

section

local notation "Words" => List (LieAlg (ArchGL n F))

private abbrev jet (π : HilbRep G) (xs : Words) := π.aVal.comp (π.adρs xs)

private lemma semi_jets (π : HilbRep G) (d : ℕ) :
    ∃ (s : Finset Words) (C : ℝ), 0 ≤ C ∧ ∀ v,
      π.aSemi d v ≤ C * ∑ i : s, ‖jet π i v‖ := by
  obtain ⟨s, C, -, h⟩ := Seminorm.bound_of_continuous
    π.arch.withSeminorms_jetSemi _ (π.arch.continuous_semi d)
  refine ⟨s, C, C.coe_nonneg, fun v => (h v.val).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)⟩
  refine Seminorm.finset_sup_apply_le (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun i hi =>
    Finset.single_le_sum (fun j _ => norm_nonneg (jet π j.val v)) (Finset.mem_univ (⟨i, hi⟩ : s))

private lemma jets_semi (s : Finset Words) (d₀ : ℕ) :
    ∃ d ≥ d₀, ∃ C : ℝ, 0 ≤ C ∧ ∀ (π : HilbRep G) v,
      ∑ i : s, ‖jet π i v‖ ≤ C * π.aSemi d v := by
  let d := max d₀ (s.sup List.length)
  let c (i : s) := (i.val.map norm).prod
  have hc i : 0 ≤ c i :=
    List.prod_nonneg fun x hx => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; positivity
  refine ⟨d, le_max_left .., ∑ i, c i, Finset.sum_nonneg (fun _ _ => hc _), fun π v => ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (π.arch.norm_dρs_le i v.val).trans
    (mul_le_mul_of_nonneg_left (π.aSemi_mono ?_ v) (hc i))
  exact le_max_of_le_right (Finset.le_sup i.prop)

private lemma partial_eval (r : AutoRealization P.π) (hp : P.HasTransfer) :
    ∃ (ι : Type) (A : Arena P ι), A.Transfer ∧ Nonempty (PartialEval r A) := by
  obtain ⟨d, B, hB, hr⟩ := r.bound
  obtain ⟨s, C, hC, hs⟩ := semi_jets P.π d
  have h m x (hx : x ∈ P.π.aLevel (m+1)) :
      ‖r.eval x‖ ≤ B * C * (m+1 : ℝ) ^ d * ∑ i : s, ‖jet P.π i x‖ := by
    refine (hr _ (Nat.succ_pos m) x hx).trans ?_
    rw [Nat.cast_succ]
    exact (mul_le_mul_of_nonneg_left (hs x) (by positivity)).trans (le_of_eq (by ring))
  obtain ⟨A, z, ht, hz, K, hK, hbound⟩ := anchors hp _
    (D := fun i : s => (jet P.π i).toLinearMap) (mul_nonneg hB.le hC) h
  let L {Q} (R : A.Play Q) (m : ℕ) :=
    ∑ i : s, (innerSL ℂ (R.vec (z (m-1) i))).comp (jet Q.π i)
  have hL {Q} (R : A.Play Q) (m : ℕ) (x) :
      L R m x = ∑ i : s, ⟪R.vec (z (m-1) i), jet Q.π i x⟫_ℂ := by
    unfold L
    rw [sum_apply]
    rfl
  refine ⟨_, A, ht, ⟨L, ?_, ?_, ?_⟩⟩
  · rintro (_|m) hm v hv
    · omega
    rw [hL]
    exact hz m v hv
  · obtain ⟨d', hd', C', hC', hs'⟩ := jets_semi s (d+1)
    refine ⟨d', K * C' + 1, by positivity, ?_⟩
    intro Q R
    rintro (_|m) hm v
    · omega
    rw [hL]
    refine (pairings_bound (hbound R m) _).trans <|
      (mul_le_mul_of_nonneg_left (hs' Q.π v) (by positivity)).trans ?_
    rw [← mul_assoc, mul_right_comm K]
    push_cast
    have := apply_nonneg (Q.π.aSemi d') v
    have : 1 ≤ (m+1 : ℝ) := by simp
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  · intro T hT m
    choose b hb using fun i : s => hT.derivative i
    obtain ⟨y, hy⟩ := A.represent (z (m-1)) b
    refine ⟨y, ?_⟩
    intro Q R x
    rw [hy, hL]
    simp only [hb]
    rfl

end

namespace PartialEval

variable {r : AutoRealization P.π} {A : Arena P ι}
  (e : PartialEval r A)
  (S : AutoApprox n F)
  {Q : Source (MGL n (Adele F))} (R : A.Play Q)

private abbrev c (i : ℕ) : Q.π.ASmooth →L[ℂ] ℂ :=
  (e.L R (S.m i)).comp ((S.op Q.π i).comp Q.π.aVal)

variable [Levels F n]

private lemma tendsto_rat (γ : MGL n F) {m k : ℕ} (hm : 0 < m) (hk : 0 < k)
    (h : Set.MapsTo (P.π.aρ (rat γ)) (P.π.aLevel m) (P.π.aLevel k))
    {v} (hv : v ∈ Q.π.aLevel m) :
    Tendsto (fun i => e.c S R i v) atTop (𝓝 (e.L R k (Q.π.aρ (rat γ) v))) := by
  let g := rat γ
  let l (Q' : Source G) (R' : A.Play Q') := (e.L R' k).comp (Q'.π.aρ g)
  obtain ⟨μ, hμ⟩ := Levels.cut_level hm S
  refine (((l Q R).continuous.tendsto v).comp (S.tendsto_smooth Q.π v)).congr fun i => ?_
  have ht := (P.transfers_cut S i).pre μ
  obtain ⟨y, hy⟩ := e.represent ht (S.m i)
  obtain ⟨z, hz⟩ := e.represent (ht.post g) k
  have he : z = y := by
    refine A.ext_original fun x => ?_
    let w := S.op P.π i (P.mean μ x)
    rw [hy, hz]
    change e.L A.original k (P.π.aρ (rat γ) w) = e.L A.original (S.m i) w
    rw [← e.source hk _ (h ((hμ P).1 i x)), r.rational_eval,
      e.source (S.m_pos i) _ (S.mem _ _ _)]
  change l Q R (S.op Q.π i (Q.π.aVal v)) = e.L R (S.m i) (S.op Q.π i (Q.π.aVal v))
  rw [← (hμ Q).2 v hv]
  exact (hz R _).symm.trans (he ▸ hy R _)

private lemma tendsto {m} (hm : 0 < m) {v} (hv : v ∈ Q.π.aLevel m) :
    Tendsto (fun i => e.c S R i v) atTop (𝓝 (e.L R m v)) := by
  have h := e.tendsto_rat S R 1 hm hm
    (fun x hx => by rwa [map_one, P.π.aρ_one]) hv
  rwa [map_one, Q.π.aρ_one] at h

include S in
private lemma realize : ∃ r' : AutoRealization Q.π,
    ∀ {m}, 0 < m → ∀ v ∈ Q.π.aLevel m, r'.eval v = e.L R m v := by
  have hex v : ∃ z, Tendsto (fun i => e.c S R i v) atTop (𝓝 z) := by
    obtain ⟨m, hm, hv⟩ := Levels.exists_level Q.π v
    exact ⟨_, e.tendsto S R hm hv⟩
  choose f hf using hex
  let l : Q.π.ASmooth →ₗ[ℂ] ℂ :=
    { toFun := f
      map_add' := fun x y => tendsto_nhds_unique (hf _) <| by
        simp only [map_add]
        exact (hf x).add (hf y)
      map_smul' := fun a x => tendsto_nhds_unique (hf _) <| by
        simp only [map_smul]
        exact (hf x).const_smul a }
  have hl {m} (hm : 0 < m) v (hv : v ∈ Q.π.aLevel m) : l v = e.L R m v :=
    tendsto_nhds_unique (hf _) (e.tendsto S R hm hv)
  refine ⟨⟨l, ?_, ?_⟩, hl⟩
  · intro γ v
    obtain ⟨m, hm, hv⟩ := Levels.exists_level Q.π v
    obtain ⟨k, hk, h⟩ := Levels.translates (isCompact_singleton (x := rat γ)) hm
    rw [hl hk _ (h Q.π _ rfl hv)]
    exact tendsto_nhds_unique (e.tendsto_rat S R γ hm hk (h P.π _ rfl) hv) (hf _)
  · obtain ⟨d, C, hC, hb⟩ := e.bound
    refine ⟨d, C, hC, fun m hm v hv => ?_⟩
    rw [hl hm v hv]
    exact hb R m hm v

include e in
private lemma glue : Nonempty (Evaluator r S A) := by
  choose E hE using fun {Q} (R : A.Play Q) => e.realize S R
  have hb (i : ℕ) (g : G) :
      ∃ y, ∀ {Q} (R : A.Play Q) x,
        ⟪R.vec y, x⟫_ℂ = (E R).form (S.op Q.π i x) g := by
    obtain ⟨k, hk, h⟩ := Levels.translates (isCompact_singleton (x := g)) (S.m_pos i)
    obtain ⟨y, hy⟩ := e.represent ((P.transfers_cut S i).post g) k
    refine ⟨y, ?_⟩
    intro Q R x
    rw [hy, (E R).form_apply, hE R hk _ (h Q.π _ rfl (S.mem _ _ _))]
    rfl
  choose β hβ using hb
  refine ⟨E, ?_, ?_, β, fun R i g x => hβ i g R x⟩
  · refine LinearMap.ext fun v => ?_
    obtain ⟨m, hm, hv⟩ := Levels.exists_level P.π v
    rw [hE A.original hm v hv, e.source hm v hv]
  · obtain ⟨d, C, hC, h⟩ := e.bound
    refine ⟨d, C, hC, ?_⟩
    intro Q R m hm v hv
    rw [hE R hm v hv]
    exact h R m hm v

end PartialEval

lemma evaluator [Levels F n] (r : AutoRealization P.π) (S : AutoApprox n F)
    (hp : P.HasTransfer) :
    ∃ (ι : Type) (A : Arena P ι), A.Transfer ∧ Nonempty (Evaluator r S A) := by
  obtain ⟨ι, A, ht, e⟩ := partial_eval r hp
  exact ⟨ι, A, ht, e.some.glue S⟩

lemma Interpret.split {Q} (R : Interpret P Q) (h : P.π.Split) : Q.π.Split := by
  intro t
  rw [← R.orbit, show P.orbit (MGL.split n F t) = 1 from Subtype.ext (h t), map_one]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Source
