module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ClusterScope
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI

/-!
# Secant cluster limits proof
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Filter Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J K : Type} [Finite J] {X : B.R.N}

omit [B.R.NeutralTensor] in
private theorem cluster [SecondCountableTopology T.K] (z : ℕ → J → T.Z) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (I : Type) (_ : Finite I) (q : J → I),
      Function.Surjective q ∧
        ∃ (a : ℕ → I → T.Z) (v : J → T.Z), T.Escapes a atTop ∧
          ∀ j, Tendsto (fun n => z (φ n) j / a n (q j)) atTop (𝓝 (v j)) := by
  classical
  let x (n : ℕ) (i j : J) : EReal × T.K :=
    (↑(z n i / z n j).1.toAdd, (z n i / z n j).2)
  obtain ⟨l, φ, hφ, h⟩ := CompactSpace.tendsto_subseq x
  let r : Setoid J := {
    r := fun i j => ∃ v, Tendsto (fun n => z (φ n) i / z (φ n) j) atTop (𝓝 v)
    iseqv := {
      refl i := ⟨1, by simp⟩
      symm := by
        rintro _ _ ⟨_,hi⟩
        exact ⟨_, by simpa using hi.inv⟩
      trans := by
        rintro _ _ _ ⟨_,hi⟩ ⟨_,hj⟩
        exact ⟨_, by simpa using hi.mul hj⟩
    }
  }
  let q := Quotient.mk r
  let b (i : Quotient r) : J := i.out
  have qb (i) : q (b i) = i := Quotient.out_eq i
  let a (n : ℕ) (i : Quotient r) := z (φ n) (b i)
  have hex (i : J) :
      ∃ v, Tendsto (fun n => z (φ n) i / a n (q i)) atTop (𝓝 v) :=
    Quotient.exact (qb _).symm
  choose v hv using hex
  refine ⟨φ, hφ, Quotient r, inferInstance, q, fun i => ⟨b i, qb i⟩, a, v, ?_, hv⟩
  intro i j hij
  let d (n) := (a n i / a n j)
  change Tendsto (fun n => |(d n).1.toAdd|) atTop atTop
  have hd := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h (b i)) (b j)
  have ht : Tendsto (fun n => ((d n).1.toAdd : EReal)) atTop (𝓝 (l (b i) (b j)).1) := hd.fst_nhds
  generalize (l (b i) (b j)).1 = t at ht
  induction t with
  | top => exact tendsto_abs_atTop_atTop.comp (EReal.tendsto_coe_nhds_top_iff.mp ht)
  | bot => exact tendsto_abs_atBot_atTop.comp (EReal.tendsto_coe_nhds_bot_iff.mp ht)
  | coe t =>
    exfalso
    apply hij
    rw [← qb i, ← qb j]
    apply Quotient.sound
    refine ⟨(Multiplicative.ofAdd t, (l (b i) (b j)).2), ?_⟩
    have h1 : Tendsto (fun n => (d n).1) atTop (𝓝 (Multiplicative.ofAdd t)) :=
      EReal.tendsto_coe.mp ht
    exact h1.prodMk_nhds hd.snd_nhds

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [TowerCompletionAPI] [T.SecantLaws] [RankQuotients.{0}]
theorem clusterScope : T.ClusterScope where
  blocks {I J K} _ {A X} t p j z l s hs h _ hε := by
    have := T.complete.complete
    let f (k) (u) := T.D.action.act u (p k)
    let D := Set.pi Set.univ (fun k => f k '' s k)
    have hd : IsCompact D := isCompact_univ_pi fun k =>
      (hs k).image (T.complete.continuous (p k))
    filter_upwards [h.uniform t j hd.totallyBounded hε] with i hi
    intro v hv
    simp_rw [RightAct.act_mul_app]
    exact hi (fun k => f k (v k)) (fun k _ => ⟨_, hv k, rfl⟩)
  subsequence z := by
    obtain ⟨φ,hφ,I,hI,q,hq,a,v,ha,hv⟩ := cluster z
    refine ⟨φ,hφ,I,hI,q,hq,v,?_⟩
    intro K A X t p j
    rw [tendsto_iff_ultrafilter]
    intro u hu
    let U : UFrame ℕ := ⟨u⟩
    obtain ⟨S,⟨Q⟩⟩ := (bdd_const U T.unary).exists_ul
    have ha' : T.Escapes a U.f := fun i j h => (ha i j h).mono_left hu
    obtain ⟨e,he,-⟩ := ha'.secant Q
    refine t.tendsto_rk Q e _ _ ?_
    intro k
    rw [he _ _, Q.eq_iff]
    let b n := z (φ n) (j k) / a n (q (j k))
    have ht : Tendsto (fun n => T.D.action.act (b n) (p k)) U.f
        (𝓝 (T.D.action.act (v (j k)) (p k))) :=
      ((T.complete.continuous (p k)).tendsto _).comp ((hv _).mono_left hu)
    have hd := (tendsto_const_nhds (x := T.D.action.act (v (j k)) (p k))).dist ht
    have heq (n) : T.D.action.act (z (φ n) (j k)) (p k) =
        T.D.action.act (a n (q (j k))) (T.D.action.act (b n) (p k)) := by
      simp [← RightAct.act_mul_app, b]
    rw [dist_self] at hd
    simp_rw [heq, Emb.dist_app]
    exact hd

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
