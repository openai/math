module

public import OAI.NumberTheory.Transcendence.Geo.QC.WindowClosed
public import OAI.NumberTheory.Transcendence.Geo.QC.AcyclicPD
public import OAI.NumberTheory.Transcendence.Geo.QC.CPBox
import OAI.NumberTheory.Transcendence.Geo.An.StalkFlat
import OAI.NumberTheory.Transcendence.Geo.Proj.VectorLine
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Smooth

/-!
# Coherent comparison: conclusion

Use the product of the parameter polydisk and absolute CP as
analytic model of projective space over the window. The standard
cover is acyclic for analytic functions by Runge vanishing; hence
for all the coherent coefficients under consideration by finite
resolutions over smooth affine rings. The model also has analytic
line frames in the sense of `CPBox`, and algebraic monomials match
the corresponding homogeneous functions relative to those frames.
Thus the analytic Laurent cover matches the algebraic one and we
conclude by comparison for projective space.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

open AlgebraicGeometry CategoryTheory Limits Analytic

namespace QC

open Window CPBox

namespace Window.Polydisk

variable {k A B τ : Type} [Field k] [CommRing A] [CommRing B] [Fintype τ]
  {s : (Sp k).pt ℂ} {g : Sp A ⟶ Sp k} {σ : A →+* B} {W : Window s g σ}
  (p : W.Polydisk τ)
  {ι : Type}

abbrev morph (g : Sp A ⟶ Sp k) (ι : Type) := Plane.π A ι ≫ g

def pair (y : Y τ ι) : (morph g ι).An s :=
  ⟨Scheme.pt.prodPair (p.point y.1).val y.2, by
    rw [morph, Scheme.pt.pt_comp]
    exact (congrArg g.pt (Scheme.pt.fst_prodPair ..)).trans (p.point y.1).prop⟩

def base : (morph g ι).An s → g.An s := (Plane.π A ι).an rfl
def snd (x : (morph g ι).An s) : CP ι := Scheme.Hom.pt prod.snd x.val

lemma base_pair (y : Y τ ι) : base (p.pair y) = p.point y.1 :=
  Subtype.ext (Scheme.pt.fst_prodPair ..)

lemma snd_pair (y : Y τ ι) : snd (p.pair y) = y.2 := Scheme.pt.snd_prodPair ..

lemma holPair (y : Y τ ι) : HolAt p.pair y := by
  have a : HolAt (fun z => p.point z.1) y := (p.embedding.holAt _).comp regAt_fst
  have b : HolAt (fun z => ((p.point z.1).val,z.2)) y :=
    (regAt_subtype_val.comp a).prodMk regAt_snd
  have c := (Scheme.pt.holPair _).comp b
  exact regAt_subtype.mpr c

variable (ι)

lemma holEmbedding_pair : HolEmbedding (p.pair (ι := ι)) := by
  refine HolEmbedding.of_comp (g := fun x => (base x,snd x))
    (fun x => (Scheme.Hom.regAt_an _ _ _).prodMk
      ((Scheme.Hom.regAt_pt _ _).comp regAt_subtype_val)) p.holPair ?_
  convert p.embedding.prodMap (HolEmbedding.id (X := CP ι)) using 1
  exact funext fun y => Prod.ext (p.base_pair y) (p.snd_pair y)

def box : C(Y τ ι, (morph g ι).An s) :=
  ⟨_, (p.holEmbedding_pair ι).continuous⟩

lemma range_box : Set.range (p.box ι) = base ⁻¹' W.target := by
  rw [← p.range]
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y.1, (p.base_pair y).symm⟩
  · rintro ⟨t,e⟩
    refine ⟨(t, snd x), Subtype.ext ?_⟩
    change Scheme.pt.prodPair (p.point t).val _ = _
    rw [e]; exact Scheme.pt.prodPair_eq _

variable {ι}

lemma isoAt (y : Y τ ι) : HolIsoAt (p.box ι) y := by
  have emb : IsOpenEmbedding (p.box ι) := by
    refine ⟨(p.holEmbedding_pair ι).isEmbedding, ?_⟩
    rw [p.range_box]
    exact W.target.isOpen.preimage ((Plane.π A ι).continuous_an rfl)
  exact .of_map_nhds ((p.holEmbedding_pair ι).holImmersion y) (emb.map_nhds_eq y).ge


open HolRing

def rho (ι : Type) :
    RingSh.Map (TopSite.map (p.box ι)) ((morph g ι).ASheaf s) (R τ ι) where
  stalk y := ((HolSheaf.map _ (show ∀ y, HolAt (p.box ι) y from p.holPair)) y).comp
    ((morph g ι).anHol s (p.box ι y))
  good := Sheets.map_pull_iff.mpr fun _ _ hv =>
    (HolSheaf.map (p.box ι) p.holPair).regAt (((morph g ι).anHol s).regAt hv)

lemma value_rho (y : Y τ ι) (t) : value (p.rho ι y t) = value t :=
  ((HolSheaf.map_isHol (p.box ι) p.holPair y).value_apply _).trans
    (((morph g ι).anHol_isHol s (p.box ι y)).value_apply t)

variable (ι)

abbrev support := ((morph g ι).anSupport s).comp (p.box ι)

abbrev phi : RingSh.Map (TopSite.map (p.support ι)) (Plane.space A ι).𝒪 (R τ ι) :=
  (p.rho ι).topComp ((morph g ι).anUnit s)

variable {ι}

lemma value_phi (t) (y : Y τ ι) :
    value ((p.phi ι).rawMap t y) = (p.pair y).val.eval t :=
  (p.value_rho y _).trans ((morph g ι).value_anRaw (p.pair y) t)

section

variable [Fintype ι]

include p in
lemma smoothPlane (ι : Type) [Fintype ι] : Smooth (morph g ι) := by
  have := p.smooth
  infer_instance

lemma model : W.Model (f := Plane.π A ι) rfl (p.rho ι) where
  emb := (p.holEmbedding_pair ι).isEmbedding
  range := p.range_box ι
  bij y := by
    have := p.smoothPlane ι
    exact (p.isoAt y).bijective_pull.comp ((morph g ι).bijective_anHol _)

lemma flat_phi (y : Y τ ι) : (p.phi ι y).Flat := by
  have := p.smoothPlane ι
  exact ((morph g ι).flat_anOs (p.pair y)).comp (.of_bijective (p.model.bij y))

lemma value_beta (b : B) (y : Y τ ι) :
    value (p.model.beta b y ()) = p.scalars b y.1 := by
  rw [p.model.beta_apply, value_rho, p.scalars_eq, ← p.base_pair]
  exact ((Plane.π A ι).mapASheaf_isHol rfl (p.pair y)).value_apply _

end

open PSpace

lemma coverOver : Cech.Over (Plane.U A) (V τ) (TopSite.map (p.support ι)) := by
  intro i y hy
  have h : InChart (snd (p.pair y)) i := (p.snd_pair y).symm ▸ hy
  exact inChart_iff.mp h

def ev (y : Y τ ι) : (Plane.space A ι).Os (p.support ι y) →+* ℂ :=
  value.toRingHom.comp (p.phi ι y)

def w (y : Y τ ι) (i : ι) :=
  p.ev y (Plane.coord A i (p.support ι y))

lemma rep (y : Y τ ι) : Rep y.2 (p.w y) := by
  suffices p.w y = fun i => y.2.eval (X i) by rw [this]; exact rep_eval_X _
  funext i
  rw [← p.snd_pair y, snd, Scheme.pt.eval_pt]
  exact p.value_phi (Plane.coord A i) y

lemma ipow_complex (z : ℂ) (d : ℤ) : ipow z d = z ^ d := by
  cases d with
  | ofNat n => rw [Int.ofNat_eq_natCast, ipow_nat, zpow_natCast]
  | negSucc n => rw [ipow, Ring.inverse_eq_inv, zpow_negSucc, inv_pow]

abbrev line (ι : Type) (d : ℤ) :=
  (p.phi ι).lineMap (twistLine A ι ^ d)

lemma frameValues (i : ι) (d : ℤ) :
    (p.line ι d).FrameValues (V τ i) (fun y => p.w y i ^ d) := by
  let t := fun x => ipow (Plane.coord A i x) d
  let v := (p.phi ι).rawMap t
  have u {y : Y τ ι} (hy : y ∈ V τ i) : IsUnit (Plane.coord A i (p.support ι y)) :=
    (isUnit_relX ..).mpr (p.coverOver i hy)
  have uv {y : Y τ ι} (hy : y ∈ V τ i) : IsUnit (v y) :=
    (isUnit_ipow (u hy) d).map (p.phi ι y)
  refine ⟨LineBundle.unitize v, fun y hy => LineBundle.RegAt.unitize
    ((p.phi ι).regAt_lineMap (regAt_ipow (reg_relX _ i _) (.inr (u hy)))) (uv hy),
    fun y hy => ?_⟩
  dsimp only
  rw [LineBundle.unitize_apply (uv hy), ← ipow_complex]
  exact map_ipow (p.ev y) _ d (.inr (u hy))

def frames (ι : Type) (d : ℤ) : Frames (p.line ι d) d :=
  ⟨_, p.rep, fun i => p.frameValues i d⟩

abbrev arrow (ι : Type) (d : ℤ) :
    ModSh.Map (p.phi ι) (twistModule A ι d) (p.line ι d).toMod :=
  (p.phi ι).mapLine (twistLine A ι ^ d)

lemma bc (ι : Type) (d : ℤ) : (p.arrow ι d).IsBC :=
  fun y => IsBC.ringHom (p.phi ι y)

open Cech

variable [Fintype ι] {d : ℤ}

def mono (e : Exp ι d) : Frames.Section (p.line ι d) Finset.univ :=
  secMap (p.arrow ι d).arrow p.coverOver _ (Plane.mono A e)

lemma val_mono (e : Exp ι d) (y : Y τ ι) (hy : y ∈ inter (V τ) Finset.univ) :
    (p.line ι d).val (p.mono e) y = Laurent.mono e (p.w y) := by
  erw [LineBundle.val_apply _ _ y hy]
  refine (map_mon (p.ev y) (fun i => Plane.coord A i (p.support ι y)) e
    (fun i => .inr (Plane.unit (p.coverOver.inter _ hy) (Finset.mem_univ i)))).trans ?_
  change mon (p.w y) e = _
  simp only [mon, ipow_complex, Laurent.mono]

variable [RungeVanishing]

lemma matching [Nonempty ι] (d : ℤ) :
    Plane.Matching (p.phi ι) p.model.beta p.coverOver d := by
  have := p.smoothPlane ι
  let := (p.line ι d).toMod.scalar p.model.beta
  refine ⟨_, p.arrow ι d, p.bc ι d,
    ((p.frames ι d).model p.scalars p.model.beta p.value_beta p.mono p.val_mono).cover
      (Plane.good_pull (morph g ι) p.flat_phi CPBox.acyclic p.coverOver (p.bc ι d)
        (twistLine A ι ^ d).fp), fun _ => rfl⟩

variable (ι)

include p in
theorem compare : W.HasComparison (Plane.π A ι) := by
  have := p.smoothPlane ι
  have := p.noetherian
  exact ⟨_, _, _, _, _, p.model,
    Plane.comparison (morph g ι) p.flat_phi p.flat p.model.liesOver CPBox.acyclic p.coverOver
      p.matching⟩

end Window.Polydisk

theorem GAGA.assemblyStep [RungeVanishing] : GAGA :=
  gaga_of_plane fun p ι _ => p.compare ι

end QC
end OAI.NumberTheory.Transcendence
