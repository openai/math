module

public import OAI.NumberTheory.Transcendence.Curves.Recognition
public import OAI.NumberTheory.Transcendence.Curves.CaptureSpec
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Systems
public import OAI.NumberTheory.Transcendence.Curves.PeriodGeneration
public import OAI.NumberTheory.Transcendence.MixedTate.CurveDrive
public import OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient.Compare
import OAI.NumberTheory.Transcendence.Curves.Paths.Spread
import OAI.NumberTheory.Transcendence.Curves.PeriodBasic
import OAI.NumberTheory.Transcendence.Shared.DenseNF

/-!
# Capturing finite sets of curve periods in loop matrices

We simultaneously descend finitely many ordinary generators, each a word
on a cover by the general shrinking results. Descend covers and endpoint
pairs. Then for the base changes of frames, all word coefficients at
the pair are captured by loop matrices at the two points.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open KaehlerDifferential Drive Groups

variable {K : IntermediateField ℚ ℂ}

attribute [local instance] analyticCurve

namespace PathFrame
variable [NumberField K]
variable {A α : Type} [CommRing A] [Algebra K A] [SmoothCurve K A] [Finite α] [DecidableEq α]
  (F : PathFrame K A α) [CurveTopo] [Perfect]

theorem matrixField_iff (n : ℕ) (M : IntermediateField qbar ℂ) :
    matrixField qbar (F.vertex n).P ≤ M ↔
      ∀ γ : πpath F.xc F.yc, ∀ w : List Ω[A⁄K], w.length ≤ n → regularWord γ w ∈ M := by
  rw [matrixField_le_iff, vertex_P]
  simp_rw [F.b.compGL_row_mem F.basis]
  constructor
  · intro h γ
    refine regularWord.mem_of_spanning M
      (fun a => M.algebraMap_mem (inclQbar K (F.x a)))
      (fun a => M.algebraMap_mem (inclQbar K (F.y a)))
      γ F.basis.span n (fun w hw => h ⟨w,hw⟩ γ)
  · intro h w γ
    exact h γ _ ((List.length_map ..).trans_le w.2)

local notation "ι" => algebraMap qbar ℂ

/-- Descent along a base change of the pointed curve. -/
lemma word_mem_change (n : ℕ)
    {B : Type} [CommRing B] [Algebra qbar B] [SmoothCurve qbar B]
    {x y : Sol ι B} (hx : ∀ b, x b ∈ qbar) (hy : ∀ b, y b ∈ qbar)
    (f : A →+* B) (hf : IsChange (inclQbar K).toRingHom f)
    (xe : ∀ a, x (f a) = F.xc a) (ye : ∀ a, y (f a) = F.yc a)
    (γ : πpath x y) (w : List Ω[B⁄qbar]) (hw : w.length ≤ n) :
    regularWord γ w ∈ matrixField qbar (F.vertex n).P := by
  let := (inclQbar K).toRingHom.toAlgebra
  let := f.toAlgebra
  let := Algebra.compHom B (inclQbar K).toRingHom
  have : IsScalarTower K qbar B := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K A B := .of_algebraMap_eq fun a => (hf.commutes a).symm
  change IsChange (algebraMap K qbar) (algebraMap A B) at hf
  have : Algebra.IsPushout K qbar A B :=
    ⟨.of_equiv hf.tensorEquiv.toLinearEquiv (fun a => by simp)⟩
  let g := IsScalarTower.toAlgHom K A B
  let c : C(Sol ι B, Sol (algebraMap K ℂ) A) := ⟨_, (hf.solHomeomorph ι).continuous⟩
  let M := matrixField qbar (F.vertex n).P
  refine regularWord.mem_of_spanning M (fun a => M.algebraMap_mem ⟨_,hx a⟩)
    (fun a => M.algebraMap_mem ⟨_,hy a⟩) γ
    (F.basis.baseChange g (HdR.isBaseChange ..)).span n ?_ w hw
  intro l hl
  have e : l.map (fun i => omegaMapTo qbar g (F.ω i)) =
      (l.map F.ω).map (omegaMapTo qbar g) := (List.map_map ..).symm
  have ex : c x = F.xc := Sol.ext xe
  have ey : c y = F.yc := Sol.ext ye
  rw [e, ← regularWord.mapTo γ g c (fun _ _ => rfl), ← regularWord.cast _ ex.symm ey.symm]
  exact (F.matrixField_iff n M).mp le_rfl _ _ ((List.length_map ..).trans_le hl)

end PathFrame

namespace LoopCapture
open IntermediateField

private lemma finite_periods {s : Set ℂ} (hs : s.Finite) (h : s ⊆ periodField) :
    ∃ t : Set ℂ, t.Finite ∧ t.Nonempty ∧ t ⊆ periods ∧ s ⊆ adjoin qbar t := by
  choose u hu he using fun x : s => exists_finset_of_mem_adjoin (h x.2)
  have := hs.fintype
  refine ⟨insert 0 (⋃ x, (u x : Set ℂ)), (Set.finite_iUnion (fun _ => Finset.finite_toSet _)).insert 0,
    ⟨0,Set.mem_insert ..⟩, Set.insert_subset (log_mem_periods (by simp)) (Set.iUnion_subset hu), ?_⟩
  intro x hx
  exact adjoin.mono qbar _ _
    ((Set.subset_iUnion (fun a => (u a : Set ℂ)) ⟨x,hx⟩).trans (Set.subset_insert ..)) (he ⟨x,hx⟩)

private def Catches (K : IntermediateField ℚ ℂ) (s : Set ℂ) :=
  ∃ (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι) (V : Vertex K ι),
    Loops V ∧ s ⊆ matrixField qbar V.P

private lemma catches_union {s t} (hs : Catches K s) (ht : Catches K t) :
    Catches K (s ∪ t) := by
  obtain ⟨ι,_,_,V,hv,hs⟩ := hs
  obtain ⟨κ,_,_,W,hw,ht⟩ := ht
  refine ⟨_,_,_,V.sum W,hv.sum hw, ?_⟩
  rw [matrixField_sum]
  exact Set.union_subset (hs.trans (SetLike.coe_subset_coe.mpr le_sup_left))
    (ht.trans (SetLike.coe_subset_coe.mpr le_sup_right))

private lemma catches_finite {s : Set ℂ} (hs : s.Finite) (hne : s.Nonempty)
    (h : ∀ x ∈ s, Catches K {x}) : Catches K s := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp at hne
  | @insert x s _ _ ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs'
    · simpa using h x (Set.mem_insert ..)
    rw [← Set.singleton_union]
    exact catches_union (h x (Set.mem_insert ..)) (ih hs' (fun a ha => h a (.inr ha)))

local notation "ι" => algebraMap qbar ℂ

variable [CurveTopo] [CurveConn] [FreeCover] [FreeCurve] [Perfect]

private lemma catches_cover [NumberField K]
    {L : Line qbar} (hL : 2 ≤ (L.poles ι).card)
    {B : Cover L} (hB : GeoConn qbar B)
    {x y : Sol ι B} (hx : ∀ b, x b ∈ qbar) (hy : ∀ b, y b ∈ qbar)
    {L' : Line K} {A : Cover L'} (e : Cover.Change (inclQbar K).toRingHom A B)
    (x' y' : Sol (.id K) A) (xe : ∀ a, x (e a) = x' a) (ye : ∀ a, y (e a) = y' a)
    (p : πpath x y) (w : List Ω[B⁄qbar]) :
    Catches K {regularWord p w} := by
  classical
  have := hB.connected ι
  let g : Sol ι B ≃ₜ Sol (algebraMap K ℂ) A := e.homeo rfl
  have := g.connectedSpace_iff.mp this
  have hA := (CurveConn.iff_connected _ _).mpr this
  have hL' : 2 ≤ (L'.poles (algebraMap K ℂ)).card := by rw [e.line.poles] at hL; exact hL
  obtain ⟨β,_,⟨b⟩,-⟩ := FreeCover.basis_card B ι
  have hr : 2 ≤ Module.finrank ℂ (LoopChar x) := by
    rw [b.finrank_loopChar]; exact hL.trans b.card_poles_le
  let n := w.length + 1
  obtain ⟨α,_,F,hF,hF'⟩ := PathFrame.exists_frame x' x'
  obtain ⟨δ,_,G,hG,hG'⟩ := PathFrame.exists_frame y' y'
  have v := Loops.frame hL' A hA F (hF.trans hF'.symm) n (Nat.succ_pos _)
  have t := Loops.frame hL' A hA G (hG.trans hG'.symm) n (Nat.succ_pos _)
  refine ⟨_,_,_,_, v.sum t, Set.singleton_subset_iff.mpr ?_⟩
  rw [matrixField_sum]
  subst x' y'
  refine regularWord.mem_of_loops _ hr p w ?_ ?_
  · exact fun γ l hl => (le_sup_left (a := matrixField qbar _))
      (F.word_mem_change n hx hx _ e.isChange xe (by rw [PathFrame.yc,hF']; exact xe) γ l hl)
  · exact fun γ l hl => (le_sup_right (b := matrixField qbar _))
      (G.word_mem_change n hy hy _ e.isChange ye (by rw [PathFrame.yc,hG']; exact ye) γ l hl)

theorem assemblyStep [CurveComponents] [IteratedComparison] : LoopCapture where
  capture E _ s hs h := by
    obtain ⟨t,ht,hne,htp,hst⟩ := finite_periods hs h
    have := ht.fintype
    -- Choose one representation of each.
    choose L hL B hB x y hx hy p w hw using
      fun z : t => exists_cover_of_period (htp z.property)
    choose x' hx' using fun z => exists_extend_of_mem_range (x z)
      (fun a => ⟨⟨_,hx z a⟩,rfl⟩)
    choose y' hy' using fun z => exists_extend_of_mem_range (y z)
      (fun a => ⟨⟨_,hy z a⟩,rfl⟩)
    let i : qbar := ⟨Complex.I,IsIntegral.of_pow (n := 2) (by decide)
      (Complex.I_sq.symm ▸ isIntegral_one.neg)⟩
    obtain ⟨K,_,_,hK,hi,he⟩ := Cover.spread_qbar B (fun _ => Set.finite_empty)
      (fun z => (Set.finite_singleton (x' z)).insert (y' z)) (Set.finite_singleton i) E
    obtain ⟨u,hu⟩ := hi (Set.mem_singleton i)
    have hi : (u : ℂ) = Complex.I := congrArg Subtype.val hu
    refine ⟨K, inferInstance,hK,hi ▸ u.property, ?_⟩
    suffices Catches K t by
      obtain ⟨_,_,_,V,hV,htV⟩ := this
      exact ⟨_,_,_,V,hV,fun z hz => adjoin_le_iff.mpr htV (hst hz)⟩
    refine catches_finite ht hne ?_
    intro z hz
    lift z to t using hz
    rw [hw]
    obtain ⟨L',A,e,-,ep⟩ := he z
    obtain ⟨a,ha⟩ := ep (x' z) (.inr rfl)
    obtain ⟨b,hb⟩ := ep (y' z) (.inl rfl)
    exact catches_cover (hL z) (hB z) (hx z) (hy z) e a b
      (fun d => (hx' z _).symm.trans (congrArg Subtype.val (ha d).symm))
      (fun d => (hy' z _).symm.trans (congrArg Subtype.val (hb d).symm))
      (p z) (w z)

end LoopCapture

open IntermediateField

theorem assemblyStepNFLoop [LoopCapture] [CurveTopo] [Perfect] :
    CurvePeriods.Coefficient.NFLoopField := by
  intro M h
  have : NumberField (⊥ : IntermediateField ℚ ℂ) := NumberField.of_module_finite ℚ _
  refine LoopCapture.lower ⊥ M ?_
  intro K _ _ _ L hL A hA α _ _ F he j _
  have ex : F.xc = F.yc := by rw [PathFrame.xc, he]
  obtain ⟨β,_,ω,hω,h⟩ := h K (algebraMap K ℂ) L hL A hA F.xc
    (fun a => ⟨F.x a,rfl⟩) j
  have hx (a) : F.xc a ∈ M := M.algebraMap_mem (inclQbar K (F.x a))
  rw [F.matrixField_iff, ← ex]
  exact fun γ => regularWord.mem_of_spanning M hx hx γ hω j (h γ)

lemma Loops.ready [NumberField K] [Closure] (Q : Prop) [CoverReady Q]
    {ι : Type} [DecidableEq ι] [Fintype ι] {V : Vertex K ι}
    (h : Loops V) (hk : Dense (K : Set ℂ)) : V.Ready Q := by
  induction h with
  | frame _ A _ F _ j _ => exact CoverReady.ready hk A F j
  | sum _ _ ih jh => exact ih.sum jh

lemma Loops.continuous [NumberField K] [ProGalois]
    {ι : Type} [DecidableEq ι] [Fintype ι] {V : Vertex K ι}
    (h : Loops V) : Continuous V.gal := by
  induction h with
  | frame => exact PathFrame.continuous_gal ..
  | sum _ _ ih jh => exact Vertex.continuous_gal_sum ih jh

theorem assemblyStepCurveDrive [LoopCapture] [Closure] [CoverReadyQuant] [ProGalois] :
    MixedTate.CurveDriveSpec := by
  intro α _ x hx
  have : NumberField (⊥ : IntermediateField ℚ ℂ) := NumberField.of_module_finite ℚ _
  obtain ⟨K,_,_,hi,_,_,_,V,hv,h⟩ :=
    LoopCapture.capture ⊥ (Set.finite_range x) (Set.range_subset_iff.mpr hx)
  exact ⟨K, inferInstance, _, _, _, V, hv.ready True (dense_of_I_mem hi),
    hv.continuous, Set.range_subset_iff.mp h⟩

end OAI.NumberTheory.Transcendence.Curves

/-! ## Flexibility of generators (separated from Recognition) -/

namespace OAI.NumberTheory.Transcendence.Curves.Recognition

theorem Strict.assemblyStep [CurveTopo] [CurveConn] [CurveComponents]
    [IteratedComparison] : Strict := by
  intro z
  constructor
  · intro hz
    obtain ⟨_, -, B,hB,x,y,hx,hy,γ,w,rfl⟩ := exists_cover_of_period hz
    obtain ⟨p,rfl,h,hp⟩ := smooth γ
    obtain ⟨l,rfl⟩ : ∃ l, List.map (omegaExpr qbar) l = w := by
      clear hz
      induction w with
      | nil => exact ⟨[],rfl⟩
      | cons a w ih =>
        obtain ⟨a,rfl⟩ := exists_omegaExpr a
        obtain ⟨w,rfl⟩ := ih
        exact ⟨a::w,rfl⟩
    exact ⟨B, inferInstance, inferInstance, inferInstance, hB, p.extend, hp, h,
      by simpa using hx, by simpa using hy, l,
      IteratedComparison.word p hp (by simp) l⟩
  · rintro ⟨A,_,_,_, -, c,hc,-,h⟩
    exact ⟨A,_,_,inferInstance,c,hc,h⟩

end OAI.NumberTheory.Transcendence.Curves.Recognition
