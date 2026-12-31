module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Diffuse
import OAI.NumberTheory.Langlands.AG.EO.Chromatic
import OAI.NumberTheory.Langlands.AG.StampDesc
import OAI.NumberTheory.Langlands.AG.Op.RightFactor

/-! # Producing samples -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open AG _root_.CategoryTheory Space locus

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)]


omit [ChowBM k] [Biv (Space k)] in
lemma exists_swatch {X : Node k} {τ : Type} (L : τ → ELine X.gd)
    {T} (t : EO.Profile X.gd T) : ∃ M, Swatch L t M := by
  choose M h using fun i => ((L i).pull t.map).exists_desc _
    (GD.pairToDiscrete_ff t.cover) t.surj.fpqc
  exact ⟨M,h⟩

variable [GradeLaw (Space k)] [HomogeneousSeeds (Space k)]
  [BMLaws (Space k)] [CycleAPI k]
  [ChowCharge k] [ChargeAPI k] [WK.StackAPI k] [EmptyK k]
  {X Y : Node k} {U : Set X.space.Pt} {ι τ : Type} [Finite ι]
  {H : (ι → ℝ) →ₗ[ℝ] EPicR Y.gd}
  {α : X.E} {n : ℕ}

lemma patch (u : Y.Map X) (st : X.gd.Stable U) (cl : IsClopen U)
    (inside : ∀ y, ptMap u.f y ∈ U)
    {y A} (d : X.Dark U y) (c : Y.Scales H n (u.kPull y) A)
    (eq : ∀ {T} (t : EO.Profile X.gd T), t.Cut U Set.univ → ∀ {s} (e : t.Cut X.cap s),
      Op.part (t.act e (EO.charge y)) n = t.act e (EO.part n α)) :
    Sample u H n α A := by
  rintro ⟨x,h⟩
  obtain ⟨w,f,p,q⟩ := mask_inside st cl x
  refine ⟨x+(y-w), ?_, ?_⟩
  · rw [map_add,map_sub,map_add,map_sub,← h,add_eq_left,sub_eq_zero]
    refine EO.ext_clopen cl st ?_
    rintro T _ t (i|i) s e
    · rw [EO.act_part X.closed, eq t i, ← h,
          EO.act_part X.closed,EO.act_part X.closed,
          EO.act_charge X.closed,EO.act_charge X.closed,
          EO.Profile.wk,LinearMap.comp_apply,LinearMap.comp_apply,q t i]
    · rw [EO.act_part X.closed, EO.act_part X.closed,
          EO.act_charge X.closed,EO.act_charge X.closed,
          EO.Profile.wk,LinearMap.comp_apply,LinearMap.comp_apply,
          d.ewk t i,f.ewk t i]
  · have : u.kPull w = u.kPull x := p (u.inside inside)
    rw [map_add,map_sub,this,add_comm,sub_add_cancel]
    exact c.exactMatch


variable [Orientation k] [FlatAPI k] [EulerAPI k] [ChernAPI k] [StampChargeAPI k]
    {L : τ → ELine X.gd} {x : τ → ι → ℝ} {P : MvPolynomial τ ℚ}

lemma Paint.sample (u : Y.Map X) (h : X.Paint U n α L P)
    (inside : ∀ y, ptMap u.f y ∈ U)
    (meas : ∀ i, EPicR.cls ((L i).pull u.map) = H (x i)) :
    Sample u H n α (MvPolynomial.aeval (fun i => Dir (x i)) P) := by
  obtain ⟨z,d,p,w⟩ := mask_unit h.stable h.clopen h.full
  have c : Y.Scales H 0 (u.kPull z) 1 := by
    rw [show u.kPull z = _ from p (u.inside inside)]
    exact Scales.unit _
  obtain ⟨y,d',c',e'⟩ := diffuse u d c meas h.homogeneous
  rw [zero_add,mul_one] at c'
  refine patch u h.stable h.clopen inside d' c' ?_
  intro T t i s e
  obtain rfl : Set.univ = s := (i.mono e h.full).antisymm (Set.subset_univ _)
  obtain ⟨M,m⟩ := exists_swatch L t
  have r := proper (X:=T) isClosed_univ
  have lead : (t.act e (EO.charge z)).Leads (0:ℕ) (charge (incl Set.univ) Set.univ 1) := by
    have wk : t.wk e z = 1 := by
      rw [← t.wk_one,EO.Profile.wk,EO.Profile.wk,LinearMap.comp_apply,
        LinearMap.comp_apply,t.ewk_one,w t i]
    rw [EO.act_charge X.closed,wk,Nat.cast_zero]
    have g := charge_one_degree T
    exact ⟨fun _ l => g.part_zero r.rep l.ne,g.part_self r.rep⟩
  have f := (e' t e m lead).part
  rw [Nat.cast_zero,zero_add] at f
  rw [f]
  apply (Op.post_bijective (.id _) (.iso _) (Category.comp_id _)).1
  dsimp only
  rw [h.eval t i e m, ← Op.scale_post r (.id _),charge_one_post,Op.scale_coh]
  exact mul_one _

lemma Print.sample (u : Y.Map X) {a : EStamp X.gd} (h : X.Print U n α a L P)
    (inside : ∀ y, ptMap u.f y ∈ U)
    (meas : ∀ i, EPicR.cls ((L i).pull u.map) = H (x i))
    {v} (factor : -EPicR.cls (a.L.pull u.map) = H v) :
    Sample u H n α ((MvPolynomial.aeval (fun i => Dir (x i)) P) * Dir v) := by
  by_cases low : n = 0
  · rw [h.low low,map_zero,zero_mul]
    refine patch u h.stable h.clopen inside (y:=0) (fun _ => map_zero _) (by
      rw [map_zero]; exact Scales.zero) ?_
    intro T t i s e
    obtain ⟨M,m⟩ := exists_swatch L t
    obtain ⟨b,o⟩ := t.exists_sees a
    rw [map_zero,map_zero,Op.zero_part (proper (e.closed X.closed)).rep,h.eval t i e m o,
      h.low low,map_zero, ← Op.scale_def,map_zero]
    rfl
  obtain ⟨z,d,p,w⟩ := mask_slice h.stable h.clopen h.sub
  have c : Y.Scales H 1 (u.kPull z) (Dir v) := by
    rw [show u.kPull z = _ from p (u.inside inside)]
    exact Scales.slice _ factor
  obtain ⟨y,d',c',e'⟩ := diffuse u d c meas h.homogeneous
  have deg : 1+(n-1) = n := by omega
  rw [deg] at c'
  refine patch u h.stable h.clopen inside d' c' ?_
  intro T t i s e
  obtain ⟨M,m⟩ := exists_swatch L t
  obtain ⟨b,o⟩ := t.exists_sees a
  obtain ⟨g,r⟩ := w t i e o
  have lead : (t.act e (EO.charge z)).Leads (1:ℕ) (eulerOn b.stamp.sec s) := by
    rw [EO.act_charge X.closed,EO.Profile.wk,LinearMap.comp_apply,r,Nat.cast_one]
    exact StampChargeAPI.leads b (e.closed X.closed) g
  have f := (e' t e m lead).part
  rw [← Nat.cast_add,deg] at f
  rw [f,h.eval t i e m o]
  rfl

lemma sampleAPI : SampleAPI k where
  paint := fun u _ _ _ _ _ _ _ _ _ h i _ m => h.sample u i m
  imprint := fun u _ _ _ _ _ _ _ _ _ _ h i _ m _ f => h.sample u i m f

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
