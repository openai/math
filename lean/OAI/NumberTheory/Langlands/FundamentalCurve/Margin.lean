module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RectGeom
public import OAI.NumberTheory.Langlands.Profile.StrictCover

/-!
# Rectangular margin profile selection

Using roof arithmetic for the comparator construction of fc:disp:uniform.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Margin
open Profile TimeGroup Set Filter Topology
open scoped NNReal

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G]


/-- Zero-height roof. -/
def tip (z : TimeGroup G) : Set (TimeGroup G × ℝ) := {(z,0)}

def resize (z : TimeGroup G) (b : Profile G) : Profile G :=
  let c : ℝ≥0 := ⟨z.scale, z.scale_pos.le⟩
  c • b

omit [Group G] [IsTopologicalGroup G] in
theorem resize_apply (z : TimeGroup G) (b : Profile G) (x) :
    resize z b x = z.scale * b x := rfl

section
omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]

@[simp] theorem tip_one_grow (S : Set (TimeGroup G × ℝ)) : grow (tip 1) S = S := by
  simp [grow, tip]

@[simp] theorem grow_tip_one (S : Set (TimeGroup G × ℝ)) : grow S (tip 1) = S := by
  simp [grow, tip]

@[simp] theorem reflect_tip (z : TimeGroup G) : reflect '' tip z = tip z⁻¹ := by
  simp [tip, reflect]

@[simp] theorem grow_tips (z w : TimeGroup G) : grow (tip z) (tip w) = tip (z*w) := by
  simp [grow, tip, rise]
end


omit [Group G] [IsTopologicalGroup G] [MeasurableSpace G] in
theorem roof_tip (z : TimeGroup G) : IsRoof (tip z) :=
  ⟨isCompact_singleton, by simp [tip], by simp [tip]⟩

theorem conjugate (z : TimeGroup G) (b : Profile G)
    (hb : ∀ x, b (z * x * z⁻¹) = b x) :
    grow (tip z) (resize z b).shadow ⊆ grow b.shadow (tip z) := by
  let f := fun p : TimeGroup G × ℝ => (z*p.1*z⁻¹, p.2/z.scale)
  have hf : MapsTo f (resize z b).subgraph b.subgraph := by
    rintro ⟨x,y⟩ ⟨hp,hy,h⟩
    change 0 < b (z*x*z⁻¹) ∧ 0 ≤ y/z.scale ∧ y/z.scale ≤ b (z*x*z⁻¹)
    rw [hb, div_le_iff₀' z.scale_pos]
    exact ⟨pos_of_mul_pos_right hp z.scale_pos.le, div_nonneg hy z.scale_pos.le, h⟩
  rintro _ ⟨_,rfl : _ = (z,0), p,hp,rfl⟩
  refine ⟨_, hf.closure (by unfold f; fun_prop) hp, (z,0), rfl, ?_⟩
  simp [rise, f]

omit [IsTopologicalGroup G] in
theorem high (z : TimeGroup G) (b d : Profile G)
    (hd : ∀ x, d (z⁻¹ * x * z) = d x) (h : d.Covers b.shadow) :
    (resize z d).Covers (grow (tip z⁻¹) (grow b.shadow (tip z))) := by
  rintro _ ⟨_,rfl : _ = (z⁻¹,0), _,⟨p,hp,_,rfl : _ = (z,0),rfl⟩,rfl⟩
  simpa [rise, ← mul_assoc, hd, resize_apply, mul_comm p.2] using mul_lt_mul_of_pos_left (h p hp) z.scale_pos



private theorem lefte {P : Profile G → Prop} {S} {A} (h : StrictCover P S A)
    (T) (ht : IsRoof T) {b : Profile G} (hc : LowerSemicontinuous b) (cov : b.Covers (grow S T)) :
    ∀ᶠ n in atTop, b.Covers (grow (A n).shadow T) :=
  (h.shrinks.grow (.const _ _) h.roof.compact ht.compact).covers hc cov

private theorem uppere {P : Profile G → Prop} {S} {A} (h : StrictCover P S A)
    (T) (ht : IsRoof T) {b : Profile G} (hc : LowerSemicontinuous b)
    (cov : b.Covers (grow (reflect '' S) T)) :
    ∀ᶠ n in atTop, b.Covers (grow (reflect '' (A n).shadow) T) :=
  ((h.shrinks.image continuous_reflect).grow (.const _ _)
    (h.roof.compact.image continuous_reflect) ht.compact).covers hc cov

private theorem righte {P : Profile G → Prop} {S} {A} (h : StrictCover P S A)
    (z : TimeGroup G) {b : Profile G} (hc : LowerSemicontinuous b)
    (cov : b.Covers (grow (tip z) S)) :
    ∀ᶠ n in atTop, b.Covers (grow (tip z) (A n).shadow) :=
  ((ShrinksTo.const _ _).grow h.shrinks (roof_tip z).compact h.roof.compact).covers hc cov


variable [T2Space G] [BorelSpace G]

/-- Comparator pairs (A,B), (Ã,V), (Ã,U), with original,
translated-shrunk and translated-enlarged second-step respectively. -/
structure Choice (z : TimeGroup G) (b d A B C V U : Profile G) : Prop where
  pos : 0 < A 1
  low : B.Covers (grow A.shadow b.shadow)
  high : d.Covers (upper A B)
  low' : V.Covers (grow C.shadow (resize z b).shadow)
  top : (resize z d).Covers (upper C U)
  top' : (resize z d).Covers (upper C V)
  inside : B.Covers (grow V.shadow (tip z⁻¹))
  large : U.Covers (grow B.shadow (tip z))
  epi : C.Covers (grow A.shadow (tip z))

theorem exists_choice (z : TimeGroup G) (b d : Profile G)
    (hb : ∀ x, b (z * x * z⁻¹) = b x)
    (hd : ∀ x, d (z⁻¹ * x * z) = d x)
    (ct : Continuous d)
    (cov : d.Covers b.shadow)
    {P} (h : FillsRoofs P) :
    ∃ A B C V U, P A ∧ P B ∧ P C ∧ P V ∧ P U ∧ Choice z b d A B C V U := by
  have dc' : Continuous (resize z d) := ct.const_mul _
  have dc := ct.lowerSemicontinuous
  have dcz := dc'.lowerSemicontinuous
  have gap := high z b d hd cov
  obtain ⟨U,hu⟩ := h (b.isRoof_shadow.grow (roof_tip z))
  obtain ⟨i,hU⟩ := (righte hu z⁻¹ dcz gap).exists

  obtain ⟨B,hB⟩ := h b.isRoof_shadow
  obtain ⟨j,topB,large⟩ :=
    ((hB.shrinks.covers dc cov).and
      (lefte hB _ (roof_tip z) (hu.lsc i) (hu.covers i))).exists
  obtain ⟨k,topV,inside⟩ :=
    ((righte hu z⁻¹ dcz gap).and
      (lefte hu _ (roof_tip z⁻¹) (hB.lsc j) (by
        simpa [grow_assoc] using hB.covers j))).exists
  obtain ⟨C,hC⟩ := h (roof_tip z)
  obtain ⟨l,topU,topV',low'⟩ :=
    ((uppere hC _ (U i).isRoof_shadow dcz (by simpa)).and
      ((uppere hC _ (U k).isRoof_shadow dcz (by simpa)).and
      (lefte hC _ (resize z b).isRoof_shadow (hu.lsc k)
        (fun p hp => hu.covers k p (conjugate z b hb hp))))).exists
  obtain ⟨A,hA⟩ := h (roof_tip (1 : TimeGroup G))
  obtain ⟨m,high,low,epi⟩ :=
    ((uppere hA _ (B j).isRoof_shadow dc (by simpa)).and
      ((lefte hA _ b.isRoof_shadow (hB.lsc j) (by simpa using hB.covers j)).and
      (lefte hA _ (roof_tip z) (hC.lsc l) (by simpa using hC.covers l)))).exists
  refine ⟨_,_,_,_,_, hA.good m,hB.good j,hC.good l,hu.good k,hu.good i,
    hA.covers m (1,0) rfl, low, ?_, low', ?_, ?_, inside, large, epi⟩ <;>
    rwa [upper, shadow_adjoint]

omit [T2Space G] [BorelSpace G] [IsTopologicalGroup G] [Group G] in
private theorem base_shadow (A : Profile G) (x) (hx : x ∈ tsupport A) :
    (x,0) ∈ A.shadow := by
  have h : MapsTo (fun y => (y,0)) (Function.support A) A.subgraph :=
    fun y hy => ⟨(A.nonneg_apply y).lt_of_ne (Ne.symm hy),le_rfl,A.nonneg_apply y⟩
  exact h.closure (continuous_id.prodMk continuous_const) hx

omit [T2Space G] in
theorem disjoint_of_upper (A B d : Profile G) (h : d.Covers (upper A B))
    (hd : d 1 = 0) : Disjoint (tsupport A) (tsupport B) := by
  rw [upper, shadow_adjoint, covers_grow] at h
  refine disjoint_left.mpr fun {x} hx hy => ?_
  simpa [reflect, hd] using h _ (mem_image_of_mem _ (base_shadow A x hx)) _ (base_shadow B x hy)

omit [BorelSpace G] in
private theorem tube (A B : Profile G) (ct : Continuous B)
    (z : TimeGroup G) {f : TimeGroup G × ℝ → TimeGroup G × ℝ} (cf : Continuous f)
    (h : B.Covers (grow A.shadow (f '' tip z))) :
    ∃ U ∈ 𝓝 z, ∃ δ > 0, ∀ X : Profile G,
      tsupport X ⊆ U → (∀ x, X x ≤ δ) →
        B.Covers (grow A.shadow (f '' X.shadow)) := by
  let W := {p : TimeGroup G × ℝ | p.2 < B p.1}
  have ho : IsOpen W := isOpen_lt continuous_snd (ct.comp continuous_fst)

  obtain ⟨_,V,_,oV,ha,hv,hsub⟩ := generalized_tube_lemma
    A.isRoof_shadow.compact (roof_tip z).compact
    (ho.preimage (continuous_rise continuous_fst (cf.comp continuous_snd)))
    (fun pq hm => h _ ⟨_,hm.1,_, mem_image_of_mem _ hm.2,rfl⟩)
  obtain ⟨U,hU,T,hT,ht⟩ := mem_nhds_prod_iff.mp (oV.mem_nhds (hv (a := (z,0)) rfl))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hT
  have t : Icc 0 δ ⊆ T := by
    rw [Real.closedBall_eq_Icc] at hδ'
    exact (Icc_subset_Icc (by linarith : 0 - δ ≤ 0) (by linarith : δ ≤ 0 + δ)).trans hδ'
  refine ⟨U,hU,δ,hδ,?_⟩
  rintro X sX dX _ ⟨p,hp,_,⟨q,hq,rfl⟩,rfl⟩
  have hq' : q.2 ≤ δ := closure_minimal (s := X.subgraph)
    (fun r hr => hr.2.2.trans (dX _)) (isClosed_le continuous_snd continuous_const) hq
  exact hsub (a := (p,q)) ⟨ha hp, ht
    ⟨sX (X.fst_shadow hq), t ⟨X.isRoof_shadow.nonneg hq,hq'⟩⟩⟩

omit [BorelSpace G] in
private theorem second (A B : Profile G) (ct : Continuous B) (z : TimeGroup G)
    (h : B.Covers (grow A.shadow (tip z))) :
    ∃ U ∈ 𝓝 z, ∃ δ > 0, ∀ X : Profile G,
      tsupport X ⊆ U → (∀ x, X x ≤ δ) → SecondRect X A B := by
  obtain ⟨U,hU,δ,hd,t⟩ := tube A B ct z continuous_id (by simpa)
  exact ⟨U,hU,δ,hd,fun X s d => SecondRect.of_cover (by simpa using t X s d)⟩

theorem Choice.rect {z : TimeGroup G} {b d A B C V U}
    (h : Choice z b d A B C V U)
    (ctB : Continuous B) (ctC : Continuous C) (ctU : Continuous U) :
    ∃ M ∈ 𝓝 z, ∃ δ > 0, ∀ X : Profile G,
      tsupport X ⊆ M → (∀ x, X x ≤ δ) →
        SecondRect X A C ∧ FirstRect X B V ∧ SecondRect X B U := by
  obtain ⟨M,hM,r,hr,m⟩ := second _ _ ctC z h.epi
  obtain ⟨N,hN,s,hs,n⟩ := second _ _ ctU z h.large
  obtain ⟨P,hP,t,ht,p⟩ := tube V B ctB z continuous_reflect (by simpa using h.inside)

  refine ⟨_, inter_mem (inter_mem hM hN) hP,_, lt_min (lt_min hr hs) ht,
    fun X loc thin =>
      ⟨m X (fun _ e => (loc e).1.1) (fun x => ?_),
        FirstRect.of_cover ?_,
        n X (fun _ e => (loc e).1.2) (fun x => ?_)⟩⟩
  · exact (thin _).trans ((min_le_left ..).trans (min_le_left ..))
  · rw [shadow_adjoint]
    exact p X (fun _ e => (loc e).2) (fun x => (thin x).trans (min_le_right ..))
  · exact (thin _).trans ((min_le_left ..).trans (min_le_right ..))

end OAI.NumberTheory.Langlands.FundamentalCurve.Margin
