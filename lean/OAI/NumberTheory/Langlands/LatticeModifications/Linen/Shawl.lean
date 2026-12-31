module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.PlumeIntro
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Ermine
public import OAI.NumberTheory.Langlands.LatticeModifications.Writ
public import OAI.NumberTheory.Langlands.LatticeModifications.Linen.Certificate

import OAI.NumberTheory.Langlands.LatticeModifications.Linen.Thresh
import OAI.NumberTheory.Langlands.LatticeModifications.Linen.Plait
import OAI.NumberTheory.Langlands.AG.Bev.Conormal
import OAI.NumberTheory.Langlands.AG.VolumeDual.Dual
import OAI.NumberTheory.Langlands.AG.Top
import OAI.NumberTheory.Langlands.AG.DimensionExtension
import OAI.NumberTheory.Langlands.AG.UniversallyClosed
import OAI.NumberTheory.Langlands.HasRank.Spanning
import OAI.NumberTheory.Langlands.AG.Spectral
import OAI.NumberTheory.Langlands.AG.COneDet
import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.NormalLaws
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Palace

/-!
# Recognizing the maker
-/

noncomputable section

/-! ## Warp: Writ on the graph -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen
open AG Space _root_.CategoryTheory

variable {n : ℕ} {E : Type} {P : Profile n E} {a : Mosaic P.word} {ι : Type}
  (idx : P.Panel ≃ ι)

variable {k : Type} [Field k]

open Rialto

section
variable {X : Space k} {d : ℕ} {S}

private lemma k_pt (h : Palace X d S) : Nonempty (X (baseAlg k)) := by
  induction h with
  | start => exact ⟨()⟩
  | iso e _ ih => exact ih.map e.inv.app
  | @step X d r M hr S _ _ _ ih =>
    obtain ⟨x⟩ := ih
    have : IsLocalRing (baseAlg k) := inferInstanceAs (IsLocalRing k)
    obtain ⟨b⟩ := HasRank.local_basis (ι := Fin (r+1)) (by simpa using hr x :
      HasRank (baseAlg k) (M.obj x) _)
    let t := b.coord 0
    refine ⟨x,LinearMap.ker t,(HasRank.self _).equiv (t.quotKerEquivOfSurjective
      (fun a => ⟨a • b 0, by simp [t]⟩)).symm⟩

private lemma pure_dim (h : Court X d) : PureDim X d :=
  (fibersPureDim_toPt_iff h.smooth.locallyFinitePresentation.locallyFiniteType.locallyFiniteExpansion _).mp h.fibers

private lemma dim_eq [CourtAPI] (h : Palace X d S) : dim X = d := by
  have c := CourtAPI.court h
  have := c.qp
  obtain ⟨x⟩ := k_pt h
  have : Nonempty X.Pt := ⟨point x ⟨⊥,inferInstanceAs (⊥ : Ideal k).IsPrime⟩⟩
  have : QuasiSober X.Pt := pt_quasiSober _
  exact (pure_dim c).dim_eq

end

variable [CourtAPI] {idx} {z : P.Marker a k}

lemma seal_exists (cl : ClosedImm (pin z)) : Nonempty (PinSeal z) := by
  have d := CourtAPI.court (dress_palace (k := k) P)
  have := d.qp
  have := z.court.qp
  have le := dim_le_of_inducing cl.pt.isInducing
  rw [dim_eq z.palace,dim_eq (dress_palace _)] at le
  obtain ⟨r,he⟩ := Nat.exists_eq_add_of_le (show z.m ≤ ∑ i, P.dim i by exact_mod_cast le)
  obtain ⟨Q,f,hf⟩ := Bev.exists_cuts cl
  rw [he] at d
  refine ⟨Q,f,hf,r,?_,hf.rank z.court.smooth d.smooth (pure_dim z.court) (pure_dim d)⟩
  have h := z.castDim
  unfold Profile.castDim at h
  have := z.add_gap
  omega

private lemma graph_rank {N : QC (P.castSpace a k)} {f : N ⟶ QC.unit _}
    (cuts : Bev.Cuts z.ι f) :
    ((QC.pull z.ι).obj N).HasRank z.gap := by
  have d := P.cast_court a k
  have := d.qp
  have := z.court.qp
  rw [z.castDim] at d
  exact cuts.rank z.court.smooth d.smooth (pure_dim z.court) (pure_dim d)

private lemma graph_identity {N : QC (P.castSpace a k)} {f : N ⟶ QC.unit _}
    (cuts : Bev.Cuts z.ι f) (s : PinSeal z) :
    BK.cl ⟨_,(graph_rank cuts).isBundle⟩ =
      BK.cl ⟨_,s.rank.isBundle⟩ + BK.cl (pile (flags z)) := by
  have := z.court.qp
  have := (a.velvet_court k).qp
  have := (CourtAPI.court (dress_palace (k := k) P)).qp
  have eq : z.gap = s.r + a.dim := by
    have := s.expected
    have := z.add_gap
    omega
  exact graph_cl (flags z) (pin z) s.cuts cuts s.rank (eq ▸ graph_rank cuts)

open PowerSeries Finset

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k] [ProjChowAPI k]

omit [CourtAPI] [ProjChowAPI k] in
private lemma chop {Z : Space k} {M : QC Z} {r : ℕ} (h : M.HasRank r) :
    ∑ i ∈ range (r+1), C (chern M i) * (-X)^i =
      rescale (-1) (totalChern M) := by
  have e (x : A Z) (i : ℕ) : C x * (-X)^i = C ((-1)^i * x) * X^i := by
    rw [map_mul,map_pow,map_neg,map_one,mul_comm ((-1)^i),mul_assoc,← mul_pow,neg_one_mul]
  refine PowerSeries.ext fun j => ?_
  rw [coeff_rescale,coeff_totalChern,map_sum]
  simp only [e,coeff_C_mul_X_pow,sum_ite_eq,mem_range]
  split
  · rfl
  · rw [chern_above h (by omega),mul_zero]

omit [CourtAPI] in
lemma ch_dual {Z : Space k} (M : Bund Z) {r : ℕ} (h : M.obj.HasRank r) :
    ch (QC.dual M) = rescale (-1) (totalChern M.obj) :=
  left_inv_eq_right_inv ((mul_comm ..).trans (VolumeDual.mul M h)) (segreDual_mul M.property)


lemma warp {B : Regalia ι} (w : z.Writ idx B) (s : PinSeal z) :
    shuttle z idx B = ch s.normal * rescale (-1) (totalChern (pile (flags z)).obj) := by
  have := (P.cast_court a k).qp
  obtain ⟨N,f,cuts⟩ := Bev.exists_cuts z.closed
  have e : width z idx = A.pull z.ι ∘ z.high idx :=
    funext fun _ => c1_pull ..
  rw [shuttle,e,projectivize_eval w.monic w.homog z.ι (w.blow f cuts) (graph_rank cuts),
    chop (graph_rank cuts)]
  have g := congrArg BK.total (graph_identity cuts s)
  rw [map_add] at g
  have h := congrArg (fun a => a.toMul.val) g
  simp only [toMul_add,Units.val_mul,BK.total_cl] at h
  rw [PinSeal.normal,ch_dual _ s.rank,← map_mul]
  exact congrArg _ h

end OAI.NumberTheory.Langlands.LatticeModifications.Linen

/-! ## Weft: grade factors -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen
open AG Space _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChernAPI k]
  {Y : Space k}

open BK

private def wisp : BK Y →+ A Y :=
  BK.lift (fun M => chern M.obj 1) {
    iso {M _} e := chern_iso M.property e 1
    seq {M N P f g} h := by
      rw [chern_ses M.property N.property P.property f g
        (fun _ x => ⟨(h x).inj,(h x).exact,(h x).surj⟩)]
      rw [show Finset.antidiagonal (1:ℕ) = {(1,0),(0,1)} by decide]
      simp [chern_zero M.property, chern_zero P.property]
  }

private lemma wisp_cl (M : Bund Y) : wisp (cl M) = chern M.obj 1 := lift_cl ..

private lemma white : c1 (QC.Line.one Y) = 0 := Rialto.sheen.map_zero

lemma mirror (L : QC.Line Y) : c1 L.dual = -c1 L := map_neg Rialto.sheen L.cls

private lemma cap (M : Bund Y) (L : QC.Line Y) {n : ℕ}
    (h : cl M + cl L.bund = n • cl (Bund.unit Y)) :
    c1 L = -chern M.obj 1 := by
  have q : chern (Bund.unit Y).obj 1 = 0 := white
  have g := congrArg wisp h
  rw [map_add,map_nsmul,wisp_cl,wisp_cl,wisp_cl,q,smul_zero] at g
  exact eq_neg_of_add_eq_zero_right g

variable [ProjChowAPI k] {n : ℕ} {E : Type} {w : List (Step n E)}
  {a : Mosaic w} (f : Y ⟶ a.velvet k) (b : a.Block) (i j : b.val.Edge)

def glint (d : Fin w.length) : A Y := c1 ((a.ruff k d).pull f)

open Mosaic

private lemma split_grade :
    ∃ L : Bool → QC.Line Y,
      cl (grade f b i) = ∑ r, b.val.mult i r • cl (L r).bund ∧
      ∀ r, c1 (L r) = root (glint f) b.val i r := by
  classical
  suffices ∃ L : QC.Line Y,
      cl (grade f b i) =
        b.val.mult i true • cl L.bund + b.val.mult i false • cl (Bund.unit Y) ∧
      c1 L = glint f (b.val.edge i) by
    obtain ⟨L,e,c⟩ := this
    refine ⟨(fun r => if r then L else .one Y), ?_, fun | true => c | false => white⟩
    rw [Fintype.sum_bool]
    exact e

  unfold Polygon.mult glint
  have rank := rank_grade f b i
  have det : c1 ((a.velvetDet k b i).pull f) = chern (grade f b i).obj 1 := c1_det rank
  by_cases h : (b.val.step i).factor = b.val.factor
  · rw [a.ruff_edge k b i h, ite_eq_left h, ite_eq_left h]
    cases dir : (b.val.step i).down with
    | true =>
      rw [b.val.wt_down h dir,b.val.step_rank,a.rank] at rank
      refine ⟨⟨_,rank⟩,?_,det.symm⟩
      simp
    | false =>
      obtain ⟨L,e⟩ := complement_line f b i (by
        rw [b.val.wt_up h dir,b.val.step_rank,a.rank]
        have := a.two_le
        omega)
      refine ⟨L,?_,?_⟩
      · change BK.cl _ = (-1:ℤ) • _ + (n:ℤ) • _
        rw [neg_smul,one_smul, natCast_zsmul]
        exact eq_neg_add_of_add_eq ((add_comm ..).trans e)
      · exact (cap _ _ e).trans ((congrArg Neg.neg det.symm).trans (mirror _).symm)
  · rw [b.val.wt_other h] at rank
    rw [ite_eq_right h,ite_eq_right h]
    refine ⟨_,?_,rfl⟩
    rw [zero_smul,zero_smul,add_zero]
    exact BK.zero fun _ y => (rank y).subsingleton

open PowerSeries

omit [ProjChowAPI k] in
private lemma two_line (L M : QC.Line Y) :
    (total (hom (cl L.bund) (cl M.bund))).toMul = cLine (c1 M - c1 L) := by
  let Q : QC.Line Y := ⟨_, QC.HasRank.homObj (E := L.bund) L.isLine M.isLine⟩
  have c : c1 Q = _ := c1_homObj L M
  apply Units.ext
  rw [hom_cl,total_cl,coe_cLine,← c]
  exact totalChern_line Q

private lemma two :
    (total (hom (cl (grade f b i)) (cl (grade f b j)))).toMul =
      ∏ r, ∏ s, cLine (root (glint f) b.val j s - root (glint f) b.val i r) ^
        (b.val.mult i r * b.val.mult j s) := by
  obtain ⟨L,e,c⟩ := split_grade f b i
  obtain ⟨M,e',c'⟩ := split_grade f b j
  rw [e,e',map_sum BK.hom,AddMonoidHom.finsetSum_apply]
  simp only [map_zsmul,AddMonoidHom.smul_apply,map_sum,toMul_sum,toMul_zsmul,
    two_line,c,c',zpow_mul]

private lemma flip :
    rescale (-1) (ch (QC.homObj (grade f b i) (grade f b j).obj)) =
      ch (QC.homObj (grade f b j) (grade f b i).obj) := by
  let μ := Units.map (rescale (-1:A Y)).toMonoidHom
  have e (x y : A Y) : μ (cLine (x-y)) = cLine (y-x) := by
    apply Units.ext
    change rescale _ (cLine _).val = _
    have rescale_C : rescale (-1) (C (x-y)) = C (x-y) := by
      apply PowerSeries.ext; intro i
      rw [coeff_rescale,coeff_C]
      split <;> simp_all
    rw [coe_cLine,coe_cLine,map_add,map_one,map_mul,rescale_C,rescale_X,
      map_neg,map_one,neg_one_mul,mul_neg,← neg_mul,← map_neg,neg_sub]
  suffices μ (total (hom (cl (grade f b i)) (cl (grade f b j)))).toMul =
      (total (hom (cl (grade f b j)) (cl (grade f b i)))).toMul by
    have := congrArg Units.val this
    change rescale _ _ = _ at this
    rw [hom_cl,hom_cl,total_cl,total_cl] at this
    exact this
  rw [two,two]
  simp only [map_prod,map_zpow,e]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun _ _ => Finset.prod_congr rfl fun _ _ => by rw [mul_comm]

private lemma gleam :
    (total (cl (pile f))).toMul = a.series (glint f) := by
  rw [cl_pile]
  simp only [map_sum,toMul_sum,two,series,seriesBlock]

open Finset

omit [ProjChowAPI k] in
lemma halfwheel : totalChern (pile f).obj =
    ∏ b, ∏ i, ∏ j ∈ Ioi i, ch (QC.homObj (grade f b i) (grade f b j).obj) := by
  rw [← total_cl, cl_pile]
  simp only [hom_cl,map_sum,toMul_sum,Units.coe_prod,total_cl]
  rfl

lemma wheel : pinwheel f =
    totalChern (pile f).obj * rescale (-1) (totalChern (pile f).obj) := by
  rw [halfwheel]
  simp only [pinwheel,map_prod,flip,prod_mul_distrib]

lemma glitter (r : ℕ) : a.c (glint f) r = chern (pile f).obj r := by
  rw [c, ← gleam, total_cl, coeff_totalChern]

lemma weft :
    a.normal (fun i => C (glint f i) * X) (-1) =
      totalChern (pile f).obj := by
  have e : (fun i => C (glint f i) * X) =
      (X : PowerSeries (A Y)) • (C ∘ glint f) := funext fun _ => mul_comm _ X
  simp only [normal,e,neg_neg,one_pow,mul_one,c_smul,← map_c,glitter]
  apply PowerSeries.ext; intro i
  rw [map_sum,coeff_totalChern]
  simp only [mul_comm _ (C _),coeff_C_mul_X_pow,sum_ite_eq,mem_range]
  split
  · rfl
  · exact (chern_above (rank_binder ..) (by omega)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Linen

/-! ## Assembly -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Linen
open AG Space _root_.CategoryTheory PowerSeries
open Wall

variable {R : Roster} {S : Shape R} {c : S.Center}
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChernAPI R.k]
    (z : c.profile.Marker c.a R.k)

private lemma brim {Y : Space R.k} (f : Y ⟶ c.profile.castSpace c.a R.k) :
    c.lining (fun j => C (c1 ((c.profile.castLine c.a R.k (c.idx.symm j)).pull f)) * X) =
      fun i => C (glint (f ≫ c.profile.castVelvet c.a R.k) i) * X := by
  funext i
  rw [Shape.Center.lining,← c.idx_apply]
  rw [c.idx.symm_apply_apply,Profile.castLine]
  split
  · rw [← neg_mul, ← map_neg]
    change C (-c1 (((c.a.ruff R.k i).pull (f ≫ c.profile.castVelvet c.a R.k)).dual)) * X = _
    rw [mirror,neg_neg]
    rfl
  · rfl

variable [ProjChowAPI R.k] [Rialto.CourtAPI]

omit [Rialto.CourtAPI] in
lemma half {Y : Space R.k} (f : Y ⟶ c.profile.castSpace c.a R.k) :
    c.ermine.normal (fun j => C (c1 ((c.profile.castLine c.a R.k (c.idx.symm j)).pull f)) * X) (-1) =
      let g := f ≫ c.profile.castVelvet c.a R.k
      ∏ b, ∏ i, ∏ j ∈ Finset.Ioi i, ch (QC.homObj (grade g b i) (grade g b j).obj) := by
  rw [c.ermine_normal,brim,weft,halfwheel]

lemma shawl {B : Regalia S.Panel} (h : z.Writ c.idx B) :
    Exhibit z c.idx ⟨c.ermine.poly * B.poly⟩ (A.pull z.ι ∘ z.high c.idx) := by
  have e : width z c.idx = A.pull z.ι ∘ z.high c.idx := funext fun _ => c1_pull ..
  rw [← e]
  refine Fits.exhibit ⟨?_,?_,fun cl => ⟨seal_exists cl, fun s => ?_⟩⟩
  · rw [← z.add_gap]
    exact c.ermine_homog.mul h.homog
  · rw [← z.add_gap]
    unfold Regalia.Monic Regalia.normal
    rw [map_mul]
    change c.ermine.normal _ _ * B.normal _ _ = _
    rw [c.ermine_monic,h.monic,pow_add]
  · unfold shuttle Regalia.normal
    rw [map_mul]
    change c.ermine.normal _ (-1) * shuttle z c.idx B = _
    rw [c.ermine_normal,show c.lining (fun j => C (width z c.idx j) * X) = (fun i => C (glint (flags z) i) * X)
      from brim z.ι,weft,warp h s,wheel]
    ac_rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Linen
