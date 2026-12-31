module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
public import OAI.NumberTheory.Langlands.WireSys.RightAct.Family.Sub
import OAI.NumberTheory.Langlands.WireSys.RightAct.IsContinuous.LieFix

/-! Product property of the locked system via Lie-level product laws. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
open WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Lock)
variable {I J : Type} [Finite I] [Finite J] {X : B.R.N}

omit [B.R.NeutralTensor] in
lemma closed_bundle (J : Type) : IsClosed (L.bundle J : Set (J → T.K)) := by
  simp [bundle]
  exact isClosed_set_pi fun _ _ => L.closed

instance (J : Type) : (L.bundle J).Normal where
  conj_mem _ hk _ j hj := L.normal.conj_mem _ (hk j hj) _

lemma attainClosed (J : Type) [Finite J] : (L.prodSub J).AttainClosed :=
  RightAct.attainClosed_fix ..

variable [T.ProductLaws]

instance (J : Type) [Finite J] : (L.prod J).Attained := (L.attainClosed J).attained

lemma approx_stage (x : (L.prod J).pred X) {r : ℝ} (hr : 0 < r) :
    ∃ q : J → LieQuotient T.K, (∀ j, L.H ≤ (q j).kernel) ∧
      ∃ y, (T.stages (fun j => .lie (q j))).mem y ∧ dist x.val y < r := by
  classical
  have hc : (innerAct T J).IsContinuous :=
    (T.action_continuous J).comp (swell T J).continuous
  obtain ⟨q,hle,y,hy,hd⟩ :=
    hc.approx_lie_invariant _ (L.closed_bundle J) (x := x.val) x.property hr
  let f (j : J) : T.K →ₜ* (J → T.K) := {
    toMonoidHom := MonoidHom.mulSingle (fun _ => T.K) j
    continuous_toFun := by exact continuous_mulSingle (A := fun _ => T.K) j
  }

  refine ⟨fun j => LieQuotient.ofHom (q.proj.comp (f j)), fun j k hk =>
    (q.proj_eq_one (f j k)).mpr (hle ?_), y, T.mem_stages.mpr ?_, hd⟩
  · intro i _
    change Pi.mulSingle (M := fun _ => T.K) j k i ∈ L.H
    rw [Pi.mulSingle_apply]
    split
    · exact hk
    · exact L.H.one_mem
  · intro j
    refine T.mem_stage.mpr fun k hk => ?_
    have hw : T.here j (1,k) = swell T J (f j k) := by
      funext i
      change (if i = j then (1,k) else (1 : T.Z)) = (1, Pi.mulSingle (M := fun _ => T.K) j k i)
      rw [Pi.mulSingle_apply]; split <;> rfl
    rw [actAt_eq, hw]
    exact hy _ ((q.proj_eq_one _).mp hk)

lemma prodSub_eq (J : Type) [Finite J] :
    L.prodSub J = T.product.sub (fun _ : J => L.unarySub) := by
  let U := T.product.sub (fun _ : J => L.unarySub)
  apply le_antisymm
  · intro X x hx
    have hclosed := T.product.attainClosed_sub (fun _ : J => L.unarySub)
    apply (hclosed.metricClosed X).closure_subset
    apply Metric.mem_closure_iff.mpr
    intro r hr
    obtain ⟨q,hle,y,hy,hd⟩ := L.approx_stage ⟨x,hx⟩ hr
    have hs : T.stages (fun j => .lie (q j)) ≤ U := by
      rw [ProductLaws.stages_generated]
      apply T.product.sub_mono
      intro j X x hx
      have hstay := (T.axis_stage j (.lie (q j)) x).mpr hx
      refine L.mem_unarySub.mpr fun k hk => (T.axis j).injective ?_
      rw [← T.actAt_axis]
      exact T.mem_stage.mp hstay k (hle j hk)

    exact ⟨_, hs hy, hd⟩
  · apply T.product.sub_le (L.attainClosed J)
    intro j
    exact Emb.image_le_iff.mpr (fun _ x hx => (L.axis_mem j x).mpr hx)

lemma generated (J : Type) [Finite J] :
    (⨆ j : J, (L.axis j).range).attain = ⊤ := by
  let U := (⨆ j : J, (L.axis j).range).attain
  have h : T.product.sub (fun _ : J => L.unarySub) ≤ (L.prodSub J).incl.image U := by
    refine T.product.sub_le ?_ (fun j => Emb.image_le_iff.mpr (fun _ x hx => ?_))
    · apply Emb.attainClosed_image
      exact Sub.attainClosed_attain _
      exact (L.prodSub J).incl.attainClosed_range
    · refine ⟨L.axis j ⟨_,hx⟩, ?_, rfl⟩
      have hh : (L.axis j).range ≤ U :=
        (le_iSup (fun j => (L.axis j).range) j).trans (Sub.le_attain _)
      exact hh ⟨_,rfl⟩
  rw [← L.prodSub_eq J] at h
  exact top_unique (fun _ x _ => Emb.app_mem_image.mp (h x.property))

instance : L.product.Valid where
  attained J _ := inferInstanceAs (L.prod J).Attained
  independent J _ := inferInstanceAs (L.prod J).Independent
  generated := L.generated
  act_axis g j _ x := L.act_axis g j x
  rank_law s _ p := by
    have h := T.product.rank_law s (fun j => L.unarySub.incl (p j))
    convert h using 2
    · funext z
      rw [← L.unarySub.incl.rk_app, RawPP.Hom.app_finset_inf]
      rfl
    · change rk (s.inf fun j => L.axis j (p j)) = _
      rw [← (L.prodSub _).incl.rk_app, RawPP.Hom.app_finset_inf]
      rfl

lemma axis_surjective [Subsingleton J] (j : J) (x : (L.prod J).pred X) :
    ∃ y, L.axis j y = x := by
  obtain ⟨y,hy⟩ := T.axis_surjective j x.val
  refine ⟨⟨y, ?_⟩, (L.prodSub J).incl.injective hy⟩
  rw [← L.axis_mem j, hy]
  exact x.property

instance atLevel_independent (H : Subgroup T.K) : (T.atLevel H).sys.Independent :=
  ((T.axis ()).comp (T.atLevel H).incl).independent

instance atLevel_attained (H : Subgroup T.K) : (T.atLevel H).sys.Attained := by
  have : T.unary.Attained := by
    apply (T.axis ()).attained
    intro X p _
    exact T.axis_surjective () p
  have : (T.atLevel H).AttainClosed := RightAct.attainClosed_fix ..
  exact this.attained

lemma unary_attained : L.unary.Attained := inferInstance

lemma reindex_iff (f : I ↪ J) (x : (L.prod J).pred X) :
    (∃ y, L.reindex f y = x) ↔ ∀ j ∉ Set.range f, (T.const j).mem x.val := by
  rw [← T.reindex_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y.val,rfl⟩
  · rintro ⟨y,hy⟩
    refine ⟨⟨y, ?_⟩, (L.prodSub J).incl.injective hy⟩
    rw [← L.reindex_mem f, hy]
    exact x.property

lemma mass_prod (J : Type) [Finite J] (X) : (L.prod J).mass X = len B.R.N X :=
  T.mass_prod J X

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock

