module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lyric.LyricVector
public import OAI.NumberTheory.Langlands.AG.Eval
import OAI.NumberTheory.Langlands.AG.QC.Line.IsFrame
import OAI.NumberTheory.Langlands.AG.QC.AmpleLocus

/-! # Analytic line costs when enough sections exist -/

@[expose] public section

noncomputable section
open Filter Topology CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lyric

open AlgebraicGeometry.Langlands

open AG Berk

variable {G : Ground} (F : FieldOver G)
  (A : Type) [NormedCommRing A] [NormedAlgebra F.K A]
  [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A]

open TensorProduct

variable {F A} {X : Space G.k} (p : Bazaar F A X)

def Valid (f : (A →ₐ[F.K] F.K) → ℝ) :=
  (∃ g : Berk A → ℝ, Continuous g ∧ ∀ z, g (Berk.pt z) = f z) ∧
  (Calm p → HarmOn Set.univ f)

variable [CompactSpace X.Pt]

private theorem earnings {L : QC.Line X} (h : L.sheaf.Generated)
    (e : ∀ z, L.Frame (p.client z)) (x : Berk A)
    (v : L.sheaf.obj p.trader) (d : L.sheaf.obj p.trader →ₗ[bank F A] bank F A)
    (hd : d v ∉ Ban.lyricIdeal F.K x) :
    (∃ a > 0, Tendsto (price p L e v) (x.cn F.K) (𝓝 a)) ∧
      (Calm p → HarmAt x (fun z => Real.log (price p L e v z))) := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun a : L.sheaf.Sec => a.nonvanishing)
    (fun a => a.isOpen_nonvanishing L.isLine.isBundle)
    (fun x _ => Set.mem_iUnion.mpr ((L.generated_iff).mp h x))
  apply earns (s := fun a : s => a.val) p e v d _ x hd
  rw [QC.Line.generates_iff]
  intro y
  obtain ⟨a,ha,hay⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  exact ⟨⟨a,ha⟩,hay⟩

omit [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [CompactSpace X.Pt] in
private theorem price_mul (L M : QC.Line X) (e : ∀ z, L.Frame (p.client z))
    (f : ∀ z, M.Frame (p.client z)) (v w z) :
    price p (L.mul M) (fun z => (e z).mul (f z)) (v ⊗ₜ w) z =
    price p L e v z * price p M f w z := by
  unfold price
  have h : (L.mul M).sheaf.map _ (p.same z) (v ⊗ₜ w) =
      L.sheaf.map _ (p.same z) v ⊗ₜ M.sheaf.map _ (p.same z) w := QC.tensor_map_tmul ..
  rw [QC.Line.Frame.mul_map,h,
    QC.Line.Frame.coeff_mul,norm_mul]

private theorem salary (L M : QC.Line X) (e : ∀ z, L.Frame (p.client z))
    (f : ∀ z, M.Frame (p.client z)) (hg : M.sheaf.Generated)
    (hg' : (L.mul M).sheaf.Generated)
    (v : L.Frame p.trader) (x : Berk A) :
    (∃ a > 0, Tendsto (price p L e v.vec) (x.cn F.K) (𝓝 a)) ∧
      (Calm p → HarmAt x (fun z => Real.log (price p L e v.vec z))) := by
  obtain ⟨w,d,hd⟩ := M.exists_pair_notMem p.trader _ (Ban.lyricIdeal_prop F.K x)
  obtain ⟨⟨a,ha,la⟩,ya⟩ := earnings p hg f x w d hd
  obtain ⟨⟨b,hb,lb⟩,yb⟩ := earnings p hg' (fun z => (e z).mul (f z)) x (v.vec ⊗ₜ w)
    ((TensorProduct.lid (bank F A) (bank F A)).toLinearMap.comp (TensorProduct.map v.coeffL.toLinearMap d)) (by
      change v.coeff v.vec * d w ∉ _
      rw [v.coeff_vec,one_mul]
      exact hd)
  have lv : Tendsto (price p L e v.vec) (x.cn F.K) (𝓝 (b/a)) :=
    (lb.div la ha.ne').congr' (by
      filter_upwards [la.eventually (lt_mem_nhds ha)] with z hz
      exact (div_eq_iff hz.ne').mpr (price_mul ..))
  have hp := div_pos hb ha
  refine ⟨⟨_,hp,lv⟩,fun h => ((yb h).sub (ya h)).congr ?_⟩
  filter_upwards [la.eventually (lt_mem_nhds ha),lv.eventually (lt_mem_nhds hp)]
    with z hz hv
  rw [price_mul,Real.log_mul hv.ne' hz.ne', add_sub_cancel_right]

theorem salary_valid {L : QC.Line X} (e : ∀ z, L.Frame (p.client z))
    (M : QC.Line X) (hg : M.sheaf.Generated)
    (hg' : (L.mul M).sheaf.Generated) (v : L.Frame p.trader) :
    Valid p (fun z => -Real.log (price p L e v.vec z)) := by
  let : IsLocalRing F.ring := inferInstanceAs (IsLocalRing (F.valEnv zero_lt_one).R)
  have h := salary p L M e
    (fun _ => Classical.choice (QC.Line.Frame.nonempty ..)) hg hg' v
  refine ⟨Ban.lyric_continuous ?_,fun hc x _ => ((h x).2 hc).neg⟩
  intro x
  obtain ⟨a,ha,l⟩ := (h x).1
  exact ⟨_,(l.log ha.ne').neg⟩

theorem vline {Y : Space G.k} (f : X ⟶ Y) {H : GD Y} {t : Parameter H}
    (h : IsUnit (t.val (f.app p.trader)))
    (hx : ∀ z, t.val (f.app (p.client z)) ≠ 0)
    (L : VLine t) (M : QC.Line X) (hg : M.sheaf.Generated)
    (hg' : ((L.line.val.pull f).mul M).sheaf.Generated) :
    Valid p (fun z => L.height (F.valEnv zero_lt_one) _ (hx z)) := by
  let : IsLocalRing F.ring := inferInstanceAs (IsLocalRing (F.valEnv zero_lt_one).R)
  let e (z) : L.line.val.Frame (f.app (p.client z)) :=
    Classical.choice (QC.Line.Frame.nonempty ..)
  convert salary_valid p (fun z => (e z).pull f) M hg hg' ((L.frame _ h).pull f) using 1
  funext z
  have h1 : Y.map (spend F) (f.app (p.client z)) = f.app (X.map (spend F) (p.client z)) := by
    rw [f.naturality]
  have h2 : Y.map (cut F A z) (f.app p.trader) = f.app (X.map (spend F) (p.client z)) := by rw [← f.naturality,p.same z]
  erw [L.height_eq _ _ (e z) h1, ← L.map _ h2 h]
  exact div_one _

set_option backward.isDefEq.respectTransparency.types false in
theorem divReal {Y : Space G.k} (f : X ⟶ Y) {H : GD Y} {t : Parameter H}
    (h : IsUnit (t.val (f.app p.trader)))
    (hx : ∀ z, t.val (f.app (p.client z)) ≠ 0)
    (gen : ∀ L : QC.Line X, ∃ M : QC.Line X, M.sheaf.Generated ∧ (L.mul M).sheaf.Generated)
    (d : VDivR t) :
    Valid p (fun z => VDivR.eval (F.valEnv zero_lt_one) _ (hx z) d) := by
  induction d using RealCoeff.inductionOn with
  | of' a =>
    induction a using VDiv.inductionOn with
    | div L =>
      simp_rw [VDivR.eval_of]
      obtain ⟨M,hg,hg'⟩ := gen (L.line.val.pull f)
      exact vline p f h hx L M hg hg'
  | add a b ha hb =>
    simp_rw [map_add]
    obtain ⟨⟨g,cg,eg⟩,ya⟩ := ha
    obtain ⟨⟨G',ch,eh⟩,yb⟩ := hb
    exact ⟨⟨_,cg.add ch,fun z => congrArg₂ (· + ·) (eg z) (eh z)⟩,
      fun hc x hx => (ya hc x hx).add (yb hc x hx)⟩
  | smul r a ha =>
    simp_rw [map_smul, smul_eq_mul]
    obtain ⟨⟨g,cg,eg⟩,ya⟩ := ha
    exact ⟨⟨_,continuous_const.mul cg,fun z => congrArg (r * ·) (eg z)⟩,
      fun hc x hx => (ya hc x hx).const_mul r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lyric
