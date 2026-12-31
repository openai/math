module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Trough
public import OAI.NumberTheory.Langlands.AG.Partition
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.AG.ChartBuild.Cover
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stitch

/-!
# A single airlock chart over the special locus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space OpenPartition _root_.CategoryTheory

namespace Shape.Rattle.Trough

section
variable {k : Type} [Field k] {I : Type} {X : Space k}

private lemma fans_partition {Y : Space k} {Z : I → Space k}
    {f : ∀ i, Z i ⟶ X} (p : OpenPartition f) {g : X ⟶ Y}
    (h : ∀ i, OpenImm (f i ≫ g)) : Fans g := by
  intro V W a b c sq
  let e (i : I) := pb.isPullback (f i) c
  have hp := p.base e
  intro U hu
  apply isOpen_iff_forall_mem_open.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨i,x,rfl⟩ := hp.cover x
  let m := pb.snd (f i) c
  have hm : OpenImm (m ≫ b) := (h i).base ((e i).paste_vert sq.flip)
  refine ⟨ptMap (m ≫ b) '' (ptMap m ⁻¹' U), ?_, hm.pt.isOpenMap _
    (hu.preimage ((hp.openImm i).pt.continuous)), x,hx,ptMap_comp ..⟩
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨_,hy,(ptMap_comp ..).symm⟩

variable [Finite I] {B : I → CommAlgCat.{0} k}

private lemma glue [Zariski X] (x : ∀ i, X (B i)) :
    ∃ y, ∀ i, X.map (eval B i) y = x i := by
  obtain ⟨f,h⟩ := (specPi B).exists_desc (fun i => ofPoint (x i))
  refine ⟨f.app (𝟙 _), ?_⟩

  intro i
  erw [← f.naturality]
  change f.app (𝟙 _ ≫ _) = _
  rw [Category.id_comp]
  have e := congrArg (·.app (𝟙 (B i))) (h i)
  change f.app (_ ≫ 𝟙 _) = X.map (𝟙 _) _ at e
  simpa only [Category.comp_id,Space.map_id] using e

private lemma principal {J : Ideal (piAlg B)}
    (h : ∀ i, (J.map (eval B i).hom).IsPrincipal) : J.IsPrincipal := by
  choose a ha using fun i => (h i).principal
  refine ⟨a, ?_⟩
  apply Ideal.piOrderIso.injective
  funext i
  change J.map _ = (Ideal.span {a}).map _
  rw [Ideal.map_span,Set.image_singleton]
  exact ha i

private lemma charted_pi [AmpleAPI] (p : ℕ) [Fact p.Prime] [CharP k p]
    [PerfectRing k p] (h : ∀ i, PerfectQP (Spec (B i))) : Charted (Spec (piAlg B)) := by
  refine ChartBuild.of_charts p inferInstance
    (QcSepScheme.separated.diagonal.immersion) inferInstance ?_
  intro x
  obtain ⟨i,hx⟩ := (specPi B).cover x
  exact ⟨_,_,⟨h i,((specPi B).openImm i).etale⟩,hx⟩

end
variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S} {m : ℕ}
  {M : Model (Layer.plain S m) A.T} {h : 0 < (m:ℕ∞)} {o : r.Spark A}

lemma froths_pi {I : Type} [Finite I] {B : I → R.Alg} [PerfectRing (piAlg B) R.p]
    {x : trough M (piAlg B)} {y : r.dst.atlas ⊤ (piAlg B)}
    (hf : ∀ i, Froths M h o ((trough M).map (eval B i) x)
      ((r.dst.atlas ⊤).map (eval B i) y)) : Froths M h o x y where
  kindled z := by
    apply core.isUnit_of_proj
    apply Pi.isUnit_iff.mpr
    intro i
    let g := eval B i
    let t := o.chink z ((water M).app x) x.2
    change IsUnit (g (core.proj R.p _ t))
    have e : core.proj R.p _ (R.line.map g t) = g (core.proj R.p _ t) :=
      congrArg (fun f => f.hom t) (core.map_proj R.p g)
    rw [← e]
    unfold t
    erw [o.map_chink, ← (water M).naturality]
    exact ((hf i).kindled z).map (core.proj R.p _).hom
  pin z := principal fun i => by rw [← QIdeal.naturality]; exact (hf i).pin z
  joins := stitch (eval B) (fun _ _ => funext) fun i => by
    rw [← Hom.naturality,← Hom.naturality]
    exact (hf i).joins

variable [AmpleAPI] [ChartedAPI R.k]

lemma airlock (solve : Exchange.LocalSolve) (room : Ballroom M) (ho : o.Valid)
    (pin : ∀ z {B} (x : trough M B) (p : PrimeSpectrum B), Near p fun f =>
      ((tooth M h o z).val ((trough M).map f x)).IsPrincipal) :
    ∃ c : r.Airlock A M, c.Good o := by
  obtain ⟨n,c,Y,j,covers⟩ := finite_froths solve room ho pin
  let B i := (c i).A
  let P := piAlg B
  have hc : Charted (Spec P) :=
    charted_pi R.p (fun i => room.total.openImm (c i).openImm)
  have : PerfectRing P R.p :=
    Model.roof_perfect R hc (show IsChart (X := Spec P) (𝟙 P) from by
      erw [IsChart]
      have e : ofPoint (X := Spec P) (𝟙 P) = 𝟙 _ := by ext B g; exact Category.id_comp g
      rw [e]
      exact .of_isIso _)
  have := room.total.qcSepScheme
  have := (r.dst.atlas_affine ⊤).scheme
  obtain ⟨x,ex⟩ := glue (fun i => (c i).x)
  obtain ⟨y,ey⟩ := glue Y
  have hxy : Froths M h o x y := froths_pi (fun i => by rw [ex,ey]; exact j i)
  have ee (i) : Spec.map (eval B i) ≫ ofPoint x = (c i).ι := by
    ext C g
    change (trough M).map (_ ≫ g) x = _
    erw [Space.map_comp,ex]
    rfl
  let d : r.Airlock A M := ⟨Spec P,ofPoint x,ofPoint x ≫ root M h,ofPoint y⟩

  refine ⟨d,{
    affine := IsAffine.spec _
    charted := hc
    broad := fans_partition (specPi B) (g := ofPoint x) (fun i => by
      rw [ee]; exact (c i).openImm)
    cover := ?_
    kindled u := (hxy.map u).kindled
    pin u := (hxy.map u).pin
    left u := left M h _
    joins u := (hxy.map u).joins
  }⟩
  intro C z p hz
  obtain ⟨i,hi⟩ := covers (point z p) (mem_cap.mpr hz)
  rw [← (c i).range_ptMap] at hi
  refine ((c i).openImm.near hi).mono (fun f => ?_)
  rintro ⟨u,hu⟩
  rw [← ee] at hu
  exact ⟨(Spec.map (eval B i)).app u,hu⟩

end Shape.Rattle.Trough

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
