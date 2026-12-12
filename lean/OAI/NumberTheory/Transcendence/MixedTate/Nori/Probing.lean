module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurveSlice
import OAI.NumberTheory.Transcendence.Geo.Gauge.Construction
import OAI.NumberTheory.Transcendence.Geo.An.SFT
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
import OAI.NumberTheory.Transcendence.Geo.PD.Smooth

/-! # Probing marked homology by curves -/

@[expose] public section
noncomputable section

open Function Module AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

open Cell SFT

abbrev coOne (Z : Cell (SchFT qbar)) := Z.HB qfiber ℚ 1
abbrev hmOne (Z : Cell (SchFT qbar)) := Dual ℚ (coOne Z)
abbrev pullOne {Z W : Cell (SchFT qbar)} (f : Z ⟶ W) : coOne W →ₗ[ℚ] coOne Z :=
  pullB qfiber ℚ 1 f
abbrev pushOne {Z W : Cell (SchFT qbar)} (f : Z ⟶ W) : hmOne Z →ₗ[ℚ] hmOne W :=
  (pullOne f).dualMap

abbrev sections (X : SchFT qbar) := base (Sp qbar) ⟶ X

variable {U V : SchFT qbar}

def deltaClass (u : Bool → sections U) : coOne (U.markCell u) :=
  markδ qfiber ℚ (markMap u) (fun i => if i then 1 else 0)

/-- Probe: normalized homology class of a two-pointed affine curve. -/
structure Explorer where
  curve : SchFT qbar
  good : IsCurve curve
  aff : IsAffine curve.X
  pt : Bool → sections curve
  inj : Injective pt
  vec : hmOne (curve.markCell pt)
  norm : vec (deltaClass pt) = 1

lemma delta_ne (u : Bool → sections U) [PathConnectedSpace (U.pt qfiber)] :
    deltaClass u ≠ 0 := by
  intro h
  obtain ⟨r,hr⟩ := (markδ_eq_zero _ _ _ _).mp h
  have e := (congrFun hr true).trans (congrFun hr false).symm
  norm_num at e

lemma delta_eq (u : Bool → sections U) (f : Bool → ℚ) :
    markδ qfiber ℚ (markMap u) f = (f true - f false) • deltaClass u := by
  have h : f = (f true - f false) • (fun i => if i then 1 else 0) + (fun _ => f false) := by
    funext i; cases i <;> simp
  exact (congrArg _ h).trans (by rw [map_add, map_smul, markδ_const, add_zero, deltaClass])

lemma forget_eq_zero {u : Bool → sections U} (x : coOne (U.markCell u)) :
    forgetB qfiber ℚ 1 (markMap u) x = 0 ↔ ∃ c : ℚ, x = c • deltaClass u := by
  rw [exact_markδ_forgetB]
  exact ⟨by rintro ⟨f,rfl⟩; exact ⟨_, delta_eq u f⟩,
    by rintro ⟨_,rfl⟩; exact ⟨_, map_smul ..⟩⟩

lemma pullOne_delta {u : Bool → sections U} {v : Bool → sections V} {p : U ⟶ V}
    (w : ∀ i, u i ≫ p = v i) :
    pullOne (markCellMap p id w) (deltaClass v) = deltaClass u :=
  pull_markδ _ _ _ _ (r := id) rfl _

lemma pushOne_comp {X Y Z : Cell (SchFT qbar)} (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    pushOne (f ≫ g) x = pushOne g (pushOne f x) := by
  ext
  exact congrArg x (pullS_comp_apply _ _ _ f g _)

namespace Explorer

abbrev probe (a : Explorer) := a.curve.markCell a.pt

lemma lift [CurveSlice] (good : GoodTarget U) {u : Bool → sections U}
    (x : hmOne (U.markCell u)) (norm : x (deltaClass u) = 1) :
    ∃ (a : Explorer) (f : a.probe ⟶ U.markCell u), pushOne f a.vec = x := by
  obtain ⟨X,s,p,g,aff,inj,w,hi⟩ := CurveSlice.slice good u
  have := g.conn
  have he : Surjective (pushOne (markCellMap p id w)) :=
    LinearMap.dualMap_surjective_of_injective
      (injective_pull_mark _ _ _ _ rfl surjective_id hi)
  obtain ⟨v,rfl⟩ := he x
  have nv : v (deltaClass s) = 1 := by rw [← pullOne_delta w]; exact norm
  exact ⟨⟨X,g,aff,s,inj,v,nv⟩, markCellMap p id w, rfl⟩

lemma _root_.LinearMap.dualLift_pair {K X Y Z : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (f : X →ₗ[K] Z) (g : Y →ₗ[K] Z) (a : Dual K X) (b : Dual K Y)
    (h : ∀ x y, f x + g y = 0 → a x + b y = 0) :
    ∃ c, f.dualMap c = a ∧ g.dualMap c = b := by
  have hr : a.coprod b ∈ (f.coprod g).dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    rintro ⟨x,y⟩
    exact h x y
  obtain ⟨c,hc⟩ := hr
  refine ⟨c, ?_, ?_⟩
  · ext x; simpa [LinearMap.dualMap_apply] using DFunLike.congr_fun hc (x,0)
  · ext y; simpa [LinearMap.dualMap_apply] using DFunLike.congr_fun hc (0,y)

private lemma ind [Nonempty (U.pt qfiber)] [Nonempty (V.pt qfiber)]
    (x : coOne (single U)) (y : coOne (single V))
    (h : pullOne (singleMap (fst U V)) x + pullOne (singleMap (snd U V)) y = 0) :
    x = 0 ∧ y = 0 := by
  unfold pullOne at h
  obtain ⟨hx,hy⟩ := Betti.pullH_independent ℚ one_ne_zero ((fst U V).an qfiber)
    ((snd U V).an qfiber) (prodPtHomeo U V qfiber) (fun _ => rfl)
    (singleB qfiber ℚ 1 _ x) (singleB qfiber ℚ 1 _ y)
    (by rw [← singleB_pullB, ← singleB_pullB, ← map_add, h, map_zero])
  exact ⟨(map_eq_zero_iff _ (singleB ..).injective).mp hx,
    (map_eq_zero_iff _ (singleB ..).injective).mp hy⟩

lemma target (a : Explorer) : GoodTarget a.curve := by
  have := a.aff
  exact ⟨a.good.smooth, IsQuasiProjective.of_affine _, a.good.conn⟩

private lemma target_prod (a b : Explorer) : GoodTarget (a.curve.prod b.curve) := by
  have := a.aff; have := b.aff; have := a.good.conn; have := b.good.conn
  have := a.good.smooth; have := b.good.smooth
  have := prod_isAffine a.curve b.curve
  let e := (prodPtHomeo a.curve b.curve qfiber).symm
  exact ⟨inferInstance, IsQuasiProjective.of_affine _,
    e.surjective.pathConnectedSpace e.continuous⟩

lemma jointly [CurveSlice] (a b : Explorer) :
    ∃ (c : Explorer) (f : c.probe ⟶ a.probe) (g : c.probe ⟶ b.probe),
      pushOne f c.vec = a.vec ∧ pushOne g c.vec = b.vec := by
  let u := fun i => SFT.pair (a.pt i) (b.pt i)
  have wa (i) : u i ≫ fst _ _ = a.pt i := pair_fst ..
  have wb (i) : u i ≫ snd _ _ = b.pt i := pair_snd ..
  have := a.good.conn; have := b.good.conn; have := (target_prod a b).conn
  have hc (x y) (h : pullOne (markCellMap _ id wa) x + pullOne (markCellMap _ id wb) y = 0) :
      a.vec x + b.vec y = 0 := by
    have e := congrArg (forgetB qfiber ℚ 1 (markMap u)) h
    unfold pullOne markCellMap at e
    rw [map_add, forgetB_pairMap, forgetB_pairMap, map_zero] at e
    obtain ⟨xe,ye⟩ := ind _ _ e
    obtain ⟨r,rfl⟩ := (forget_eq_zero x).mp xe
    obtain ⟨s,rfl⟩ := (forget_eq_zero y).mp ye
    rw [map_smul, map_smul, pullOne_delta, pullOne_delta, ← add_smul] at h
    rw [map_smul, map_smul, a.norm, b.norm, ← add_smul,
      (smul_eq_zero.mp h).resolve_right (delta_ne u), zero_smul]
  obtain ⟨z,hza,hzb⟩ := LinearMap.dualLift_pair _ _ _ _ hc
  have hn := a.norm
  rw [← hza, LinearMap.dualMap_apply, pullOne_delta] at hn
  obtain ⟨c,w,rfl⟩ := lift (target_prod a b) z hn
  refine ⟨c, w ≫ markCellMap _ id wa, w ≫ markCellMap _ id wb, ?_, ?_⟩
  · rw [pushOne_comp]; exact hza
  · rw [pushOne_comp]; exact hzb

lemma _root_.LinearMap.eq_zero_of_test_dual {K X : Type*} [Field K] [AddCommGroup X] [Module K X]
    {d x : X} (hd : d ≠ 0) (h : ∀ f : Dual K X, f d = 1 → f x = 0) : x = 0 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one K hd
  by_contra hx
  obtain ⟨g,hg⟩ := Module.Projective.exists_dual_ne_zero K hx
  apply hg
  simpa [h f hf] using h (g + (1 - g d) • f) (by simp [hf])

lemma detect [CurveSlice] (good : GoodTarget U) {I : Type} [Finite I] [Nonempty I]
    {d : I → sections U} (x : coOne (U.markCell d))
    (h : ∀ (a : Explorer) (f : a.probe ⟶ U.markCell d), pushOne f a.vec x = 0) :
    x = 0 := by
  have := good.conn
  have w (r : Bool → I) (i) : d (r i) ≫ 𝟙 U = d (r i) := Category.comp_id _
  have kill (r : Bool → I) :
      pullOne (markCellMap (x := d ∘ r) _ r (w r)) x = 0 := by
    refine LinearMap.eq_zero_of_test_dual (K := ℚ) (delta_ne (d ∘ r)) ?_
    intro z hz
    obtain ⟨a,f,rfl⟩ := lift good z hz
    have e := h a (f ≫ markCellMap _ r (w r))
    rw [pushOne_comp] at e
    exact e
  obtain ⟨i⟩ : Nonempty I := inferInstance
  unfold pullOne markCellMap at kill
  have e := congrArg (forgetB qfiber ℚ 1 _) (kill (fun _ => i))
  rw [forgetB_pairMap, singleMap_id, pullB, pullS_id, map_zero, LinearMap.id_apply,
    exact_markδ_forgetB] at e
  obtain ⟨f,rfl⟩ := e
  rw [markδ_eq_zero]
  refine ⟨f i, ?_⟩
  funext j
  have e := kill (fun t => if t then j else i)
  rw [pull_markδ _ _ _ _ rfl, markδ_eq_zero] at e
  obtain ⟨z,hz⟩ := e
  exact (congrFun hz true).trans (congrFun hz false).symm

end Explorer

lemma GoodTarget.point (good : GoodTarget U) : Nonempty (sections U) := by
  have := good.conn
  have : Nonempty U.X := ⟨(Classical.ofNonempty : U.pt qfiber).val.support⟩
  obtain ⟨x⟩ := U.denseRange_ratPt.nonempty
  exact ⟨U.sectionEquiv x⟩

lemma good_base : GoodTarget (base (Sp qbar)) where
  smooth := inferInstanceAs (Smooth (𝟙 (Sp qbar)))
  qp := IsQuasiProjective.of_affine _
  conn := by
    refine ⟨⟨basePt _⟩, fun x y => ?_⟩
    rw [basePt_unique x, basePt_unique y]

instance [CurveSlice] : Nonempty Explorer := by
  let d : Bool → sections (base (Sp qbar)) := fun _ => 𝟙 _
  have := good_base.conn
  obtain ⟨x,hx⟩ := Module.Projective.exists_dual_eq_one ℚ (delta_ne d)
  obtain ⟨a,_⟩ := Explorer.lift good_base x hx
  exact ⟨a⟩

end OAI.NumberTheory.Transcendence.MixedTate
