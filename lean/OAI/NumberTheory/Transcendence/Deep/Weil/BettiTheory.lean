module

public import OAI.NumberTheory.Transcendence.Deep.Weil.Theory
public import OAI.NumberTheory.Transcendence.Deep.Weil.WeightSpec
public import OAI.NumberTheory.Transcendence.Deep.Weil.LocalPuritySpec
public import OAI.NumberTheory.Transcendence.Geo.PD.CupPD
public import OAI.NumberTheory.Transcendence.Geo.Kahler.BettiLefschetz
public import OAI.NumberTheory.Transcendence.Geo.Betti.FinitePt
public import OAI.NumberTheory.Transcendence.Geo.Betti.Excision
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.Geo.Betti.Projective
public import OAI.NumberTheory.Transcendence.Geo.Affine.WeakLefschetz
import OAI.NumberTheory.Transcendence.Geo.Betti.CupFlip
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.Deep.Weil.PencilProfile
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Geo.Deligne.Excise
import OAI.NumberTheory.Transcendence.Geo.Point.Limits
import OAI.NumberTheory.Transcendence.Geo.Betti.Coprod
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Kunneth

/-!
# Betti instance of Theory; local purity

The hard work is in the abstract result `Theory.pure` and in the geometric
and cohomological infrastructure. Here we instantiate the cohomology package,
notably with a weight operator on ordinary and relative Betti cohomology
from a weight operator on Cell Betti. This supplies compatibility with the
connecting morphisms of Mayer–Vietoris, which factor through the relative
cohomology of the pairs formed by two opposite arrows in a square; see wt_mv.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Function (Bijective)

namespace OAI.NumberTheory.Transcendence.Deep.Weil.ComplexBetti

open Cell Betti

local notation "s" => Sp.pt (RingHom.id ℂ)

public class Bounded : Prop where
  bound (X : SchFT ℂ) : ∃ d : ℤ, ∀ i > d, Subsingleton (cohom ℂ (X.pt s) i)

variable (w : WeightData)
variable {X Y Z W : SchFT ℂ}

def wt (X : SchFT ℂ) (i : ℤ) :=
  (singleB s ℂ i X).conj (w.op _ i)

def wtRel (a : Y ⟶ X) (i : ℤ) :=
  (pairB s ℂ i a).conj (w.op _ i)

lemma wt_single (X : SchFT ℂ) (i : ℤ) (x) :
    wt w X i (singleB s ℂ i X x) = singleB s ℂ i X (w.op _ i x) := by
  simp [wt]

lemma wt_pair (a : Y ⟶ X) (i : ℤ) (x) :
    wtRel w a i (pairB s ℂ i a x) = pairB s ℂ i a (w.op _ i x) := by
  simp [wtRel]

lemma wt_π (a : Y ⟶ X) (i : ℤ) (x) :
    wt w X i (πH ℂ (a.an s) i x) = πH ℂ (a.an s) i (wtRel w a i x) := by
  obtain ⟨x,rfl⟩ := (pairB s ℂ i a).surjective x
  rw [wt_pair,πH_pairB,πH_pairB,wt_single,w.pull]

lemma wt_δ (a : Y ⟶ X) {i j : ℤ} (h : i+1=j) (x) :
    wtRel w a j (δH ℂ (a.an s) h x) = δH ℂ (a.an s) h (wt w Y i x) := by
  obtain ⟨x,rfl⟩ := (singleB s ℂ i Y).surjective x
  rw [wt_single,← pairB_δB,← pairB_δB,wt_pair,w.boundary]

lemma wt_rel {a : Y ⟶ X} {b : Z ⟶ X} {c : W ⟶ Y} {d : W ⟶ Z}
    (sq : d ≫ b = c ≫ a) (i : ℤ) (x) :
    wtRel w c i (relPullH ℂ _ _ _ _ (SFT.Hom.anSquare s sq) i x) =
      relPullH ℂ _ _ _ _ (SFT.Hom.anSquare s sq) i (wtRel w b i x) := by
  obtain ⟨x,rfl⟩ := (pairB s ℂ i b).surjective x
  rw [wt_pair,← pairB_pullB s ℂ (w := sq),← pairB_pullB s ℂ (w := sq),wt_pair,w.pull]

lemma wt_mv {a : Y ⟶ X} {b : Z ⟶ X} {c : W ⟶ Y} {d : W ⟶ Z}
    (sq : d ≫ b = c ≫ a)
    (m : Cx.IsCart (Betti.pull ℂ (a.an s)) (Betti.pull ℂ (b.an s))
      (Betti.pull ℂ (c.an s)) (Betti.pull ℂ (d.an s)))
    {i j : ℤ} (h : i+1=j) (x) :
    wt w X j (m.δ h x) = m.δ h (wt w W i x) := by
  have ex : Function.Surjective (relPullH ℂ _ _ _ _ (SFT.Hom.anSquare s sq) j) :=
    (m.flip.qiso j).2
  obtain ⟨z,hz⟩ := ex (δH ℂ (c.an s) h x)
  have eq := m.δ_via_columns h x z hz
  change m.δ h x = πH ℂ (b.an s) j z at eq
  rw [eq,wt_π]
  exact (m.δ_via_columns h _ _ (show
      relPullH ℂ _ _ _ _ (SFT.Hom.anSquare s sq) j (wtRel w b j z) =
        δH ℂ (c.an s) h (wt w W i x) by rw [← wt_rel w sq,hz,wt_δ])).symm

lemma value_mul {T R : Type} [TopologicalSpace T] [CommRing R]
    (t : T) (x y : cohom R T 0) :
    value t (cupH (zero_add _) x y) = value t x * value t y := by
  let f : C(Unit,T) := ContinuousMap.const _ t
  have eq (z : cohom R T 0) : value () (pullH R f 0 z) = value t z := value_pull f z ()
  rw [← eq, pullH_cupH, ← constClass_value () (pullH R f 0 x),
    constClass_cupH, value_smul, eq, eq, smul_eq_mul]

variable [Cell.HBFinite] [Bounded]

def H (X : SchFT ℂ) : Coh where
  M i := cohom ℂ (X.pt s) i
  finite _ := finite_pt ..
  cup := cupH
  comm := cupH_comm
  assoc := cupH_assoc
  reduced x h := value_ext fun t => by
    rw [map_zero]
    apply mul_self_eq_zero.mp
    change cupH (zero_add _) x x = 0 at h
    rw [← value_mul,h,map_zero]
  low {i} hi := by cases i with
    | negSucc n => infer_instance
    | ofNat n => exact absurd hi (not_lt.mpr (Int.natCast_nonneg n))
  weight i := (wt w X i).toAddMonoidHom
  bounded := Bounded.bound X

def pull (f : X ⟶ Y) : H w Y ⟶ H w X where
  app i := pullH ℂ (f.an s) i
  map_cup := pullH_cupH _

lemma pull_app (f : X ⟶ Y) (i : ℤ) : (pull w f).app i = pullH ℂ (f.an s) i := rfl

lemma pull_id : pull w (𝟙 X) = 𝟙 _ := Coh.Hom.ext fun i => by
  rw [pull_app,SFT.id_an,pullH_id]
  rfl

lemma pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) : pull w (f ≫ g) = pull w g ≫ pull w f :=
  Coh.Hom.ext fun i => by
    rw [pull_app,SFT.comp_an,pullH_comp]
    rfl

lemma respects (f : X ⟶ Y) : (pull w f).Respects := by
  intro i x
  change pullH ℂ (f.an s) i (wt w Y i x) = wt w X i (pullH ℂ (f.an s) i x)
  obtain ⟨x,rfl⟩ := (singleB s ℂ i Y).surjective x
  rw [wt_single,← singleB_pullB,← singleB_pullB,wt_single,w.pull]

lemma weighted (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π] :
    (H w X).Weighted := by
  intro i x
  change wt w X i x = i • x
  obtain ⟨x,rfl⟩ := (singleB s ℂ i X).surjective x
  rw [wt_single,w.pure,map_zsmul]
  rfl

lemma mv [BettiExcision] {a : Y ⟶ X} {b : Z ⟶ X} {c : W ⟶ Y} {d : W ⟶ Z}
    (pb : IsPullback c.hom d.hom a.hom b.hom)
    (exc : IsProperExcision a.hom b.hom) :
    Coh.MV (pull w a) (pull w b) (pull w c) (pull w d) := by
  have m := BettiExcision.excision s ℂ a b c d (.inl exc) pb
  refine ⟨?_, ?_, respects w _, respects w _, respects w _, respects w _⟩
  · rintro i ⟨x,y⟩
    rw [Coh.diff_apply,sub_eq_zero,Set.mem_range]
    simp only [Coh.fork_apply,Prod.mk.injEq]
    exact m.mid_exact x y
  · rintro i j rfl
    have sq : d ≫ b = c ≫ a := SFT.Hom.ext pb.w.symm
    refine ⟨m.δ rfl, ?_, ?_, fun x => (wt_mv w sq m _ x).symm⟩
    · intro x
      rw [Set.mem_range,Prod.exists]
      simp only [Coh.diff_apply]
      exact m.right_exact rfl x
    · intro x
      rw [Coh.fork_apply, Prod.ext_iff]
      exact m.left_exact rfl x

lemma union {ι : Type} [Finite ι] {Y : ι → SchFT ℂ} [∀ i, IsProjective (Y i).π]
    {f : ∀ i, Y i ⟶ X} (h : Partition f) :
    Coh.DisjointUnion (fun i => pull w (f i)) := by
  intro j
  refine bijective_pull_H_of_sigma ℂ (fun i => (f i).an s) ?_ j
  have : T2Space (X.pt s) := X.π.t2Space_an s
  have hc (i) : CompactSpace ((Y i).pt s) :=
    have := IsProjective.isProper (Y i).π
    (Y i).π.compactSpace_an s
  exact isHomeomorph_iff_continuous_bijective.mpr
    ⟨continuous_sigma_iff.mpr (fun i => ((f i).an s).continuous), h s⟩

lemma point [Unique (X.pt s)] : (H w X).IsPoint where
  rank := (constEquiv (X.pt s) ℂ ℂ).symm.finrank_eq.trans (Module.finrank_self ℂ)
  van := cohom_subsingleton_contractible

def via (e : X ≅ Y) (i : ℤ) : (H w Y).M i ≃ₗ[ℂ] (H w X).M i :=
  .ofLinearMap ((pull w e.hom).app i) ((pull w e.inv).app i)
    (by rw [← Coh.comp_app,← pull_comp,e.hom_inv_id,pull_id]; rfl)
    (by rw [← Coh.comp_app,← pull_comp,e.inv_hom_id,pull_id]; rfl)

lemma prank (hr : ProjectiveRanks) (ι : Type) [Finite ι] (e : X ≅ PSpace.rel ι (Sp ℂ)) :
    (H w X).PRank (Nat.card ι - (1:ℤ)) := by
  intro i
  rw [← (via w e i).finrank_eq]
  change Module.finrank ℂ (cohom ℂ _ _) = _
  rw [(isBaseChange_extendH_pt ℚ ℂ _ s i).finrank_eq, (hr s).finrank]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨_,ev,_⟩
    refine ⟨ev, by assumption, ?_⟩
    rcases ev with ⟨_,_⟩
    omega
  · rintro ⟨ev,ln,_⟩; exact ⟨ln,ev,by omega⟩

lemma product [Cell.KunB] (X Y : SchFT ℂ) :
    Coh.Product (pull w (X.fst Y)) (pull w (X.snd Y)) := by
  intro i
  have h := (Cx.Cross.kunneth_cell_single_iff
    (cross_bilinear (SFT.anFunctor s)) X Y).mp (KunB.kunneth s ℂ _ _)
  rw [cross_app] at h
  have e : Coh.crossSum (pull w (X.fst Y)) (pull w (X.snd Y)) i =
      Cx.Pairing.kunnethMap _ h.bilinear i := by
    apply DirectSum.linearMap_ext
    intro j
    apply TensorProduct.ext'
    intro x y
    rw [LinearMap.comp_apply,Coh.crossSum_lof,Coh.cross_tmul]
    have ij : j+(i-j)=i := by omega
    refine Eq.trans ?_ (Cx.Pairing.kunnethMap_mk _ h.bilinear ij x y).symm
    exact (Cx.Pairing.pre_H_apply ..).symm
  rw [e]
  exact h.bijective i

lemma product_iso [Cell.KunB] (e : Z ≅ X.prod Y) :
    Coh.Product (pull w (e.hom ≫ X.fst Y)) (pull w (e.hom ≫ X.snd Y)) := by
  intro i
  rw [pull_comp,pull_comp]
  have h : Coh.crossSum (pull w (X.fst Y) ≫ pull w e.hom)
        (pull w (X.snd Y) ≫ pull w e.hom) i =
      (pull w e.hom).app i ∘ₗ Coh.crossSum (pull w (X.fst Y)) (pull w (X.snd Y)) i := by
    apply DirectSum.linearMap_ext
    intro j
    apply TensorProduct.ext'
    intro x y
    simp only [LinearMap.comp_apply,Coh.crossSum_lof,Coh.cross_tmul,Coh.comp_app,Coh.Hom.map_cup]
  rw [h]
  exact (via w e i).bijective.comp (product w X Y i)

lemma wl (hw : WeakLefschetz.Compact) [Smooth X.π] [IsProjective X.π]
    {d : ℕ} (hd : ∀ x, X.π.rdim x = d)
    {f : Y ⟶ X} (cut : SFT.AffineCut f) :
    WL d (pull w f) := by
  have := cut.closed
  have : IsAffine f.off.X := cut.affine
  have pd : SFT.PDPair f f.offImm d := {
    toTruePair := f.truePair_offImm
    proper := IsProjective.isProper _
    smooth := inferInstanceAs (Smooth (f.offImm.hom ≫ X.π))
    dim x := by
      change (f.offImm.hom ≫ X.π).rdim x = _
      rw [Scheme.Hom.rdim_comp,Scheme.Hom.rdim_of_etale,zero_add,hd] }
  have van (i : ℤ) (hi : i < d) : Subsingleton (relCohom ℂ (f.an s) i) := by
    have := hw (.id ℂ) f _ d pd i hi
    have := (pairB s ℚ i f).injective.subsingleton
    have := ((pair f).isBaseChange_castB s i ℚ ℂ).equiv.surjective.subsingleton
    exact (pairB s ℂ i f).surjective.subsingleton
  constructor
  · intro i hi
    have := van i hi
    erw [pull_app,injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨y,rfl⟩ := (exact_πH_pullH _ _ _ _).mp hx
    rw [Subsingleton.elim y 0, map_zero]
    rfl
  · intro i hi
    have := van _ hi
    exact fun x => (exact_pullH_δH ℂ (f.an s) rfl x).mp (Subsingleton.elim _ _)

end OAI.NumberTheory.Transcendence.Deep.Weil.ComplexBetti

namespace OAI.NumberTheory.Transcendence.Deep.Weil

lemma Partition.baseChange {T U : Scheme.{0}} {B : SFT T} {ι : Type}
    {A : ι → SFT T} {f : ∀ j, A j ⟶ B} (h : Partition f) (u : U ⟶ T) :
    Partition (fun j => (f j).baseChange u) := by
  intro K _ x
  rw [← ((B.cart u).ptEquiv x).bijective.of_comp_iff']
  convert (h (u.pt x)).comp
    (Equiv.sigmaCongrRight (fun j => ((A j).cart u).ptEquiv x)).bijective using 1
  exact funext fun x => SFT.baseChange_pt _ _ x.2

open Cell
open Betti (ProjectiveLefschetz ProjectiveRanks CupPD)

namespace ComplexBetti

variable [Cell.HBFinite] [Bounded]
variable (w : WeightData)

lemma pd (hp : CupPD) (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π]
    {d : ℕ} (hd : ∀ x, X.π.rdim x = d) : (H w X).PD (2*d) := by
  obtain ⟨v,hv⟩ := hp (.id ℂ) X d (IsProjective.isProper _) inferInstance hd
  exact ⟨⟨v,hv _ _⟩⟩

lemma hl (hh : ProjectiveLefschetz) {X Y : SchFT ℂ} [Smooth X.π]
    {ι : Type} [Finite ι] {d : ℕ} (hd : ∀ x, X.π.rdim x = d)
    (i : X ⟶ Y) [IsClosedImmersion i.hom] (e : Y ≅ PSpace.rel ι (Sp ℂ)) :
    ∃ z, (H w X).LClass d ((pull w i).app 2 z) := by
  obtain ⟨z,hz⟩ := hh (.id ℂ) (i ≫ e.hom) d inferInstance hd (by
    rw [SFT.comp_hom]
    infer_instance)
  change (H w X).LClass d ((pull w (i ≫ e.hom)).app 2 z) at hz
  erw [pull_comp,Coh.comp_app,LinearMap.comp_apply] at hz
  exact ⟨_,hz⟩

variable {S : Setting} {τ : S.O →+* ℂ} (E : Extension τ)
variable {X Y Z : SchFT S.O}

def cmp (τ : S.O →+* ℂ) (X : SchFT S.O) (i : ℤ) :
    HBC τ X i ≃ₗ[ℂ] (H w (fiber τ X)).M i := singleB stdC ℂ i _

lemma cmp_cup {i j k : ℤ} (h : i+j=k) (x y) :
    cmp w τ X k (cupSingle h x y) =
      (H w (fiber τ X)).cup h (cmp w τ X i x) (cmp w τ X j y) :=
  (singleB stdC ℂ k _).apply_symm_apply _

section
variable [Smooth X.π] [IsProjective X.π] [Smooth Y.π] [IsProjective Y.π]
  [Smooth Z.π] [IsProjective Z.π]

def spLin (f : special X ⟶ special Y) (i : ℤ) :=
  (cmp w τ X i).toLinearMap ∘ₗ E.sp f i ∘ₗ (cmp w τ Y i).symm.toLinearMap

lemma spLin_cmp (f : special X ⟶ special Y) (i : ℤ) (x) :
    spLin w E f i (cmp w τ Y i x) = cmp w τ X i (E.sp f i x) := by
  simp [spLin]

def sp (f : special X ⟶ special Y) : H w (fiber τ Y) ⟶ H w (fiber τ X) where
  app := spLin w E f
  map_cup {i j k} h x y := by
    obtain ⟨x,rfl⟩ := (cmp w τ Y i).surjective x
    obtain ⟨y,rfl⟩ := (cmp w τ Y j).surjective y
    rw [← cmp_cup,spLin_cmp,E.sp_cup,cmp_cup,spLin_cmp,spLin_cmp]

lemma sp_cmp (f : special X ⟶ special Y) (i : ℤ) (x) :
    (sp w E f).app i (cmp w τ Y i x) = cmp w τ X i (E.sp f i x) :=
  spLin_cmp w E f i x

lemma sp_red (f : X ⟶ Y) : sp w E (red f) = pull w (f.baseChange (Sp.map τ)) :=
  Coh.Hom.ext fun i => LinearMap.ext fun x => by
    obtain ⟨x,rfl⟩ := (cmp w τ Y i).surjective x
    rw [sp_cmp,E.sp_red]
    exact singleB_pullB stdC ℂ i _ x

lemma sp_comp (f : special X ⟶ special Y) (g : special Y ⟶ special Z) :
    sp w E (f ≫ g) = sp w E g ≫ sp w E f :=
  Coh.Hom.ext fun i => LinearMap.ext fun x => by
    obtain ⟨x,rfl⟩ := (cmp w τ Z i).surjective x
    rw [sp_cmp,E.sp_comp,Coh.comp_app,LinearMap.comp_apply,LinearMap.comp_apply,sp_cmp,sp_cmp]

end

local instance [Smooth X.π] : Smooth (X.baseChange (Sp.map τ)).π :=
  MorphismProperty.of_isPullback (X.cart _).pb inferInstance

local instance [IsProjective X.π] : IsProjective (X.baseChange (Sp.map τ)).π :=
  MorphismProperty.of_isPullback (X.cart _).pb inferInstance

def theory [BettiExcision] [Cell.KunB] (hp : CupPD) (hr : ProjectiveRanks)
    (hw : WeakLefschetz.Compact) (hh : ProjectiveLefschetz) : Theory S where
  H X := H w (fiber τ X)
  pull f := pull w (f.baseChange (Sp.map τ))
  pull_id _ := by rw [SFT.baseChange_id,pull_id]
  pull_comp _ _ := by rw [SFT.baseChange_comp,pull_comp]
  respects _ := respects w _
  product X Y := by
    rw [← SFT.baseChangeProdIso_hom_fst, ← SFT.baseChangeProdIso_hom_snd]
    exact product_iso w _
  mv pb exc := mv w
    (SFT.isPullback_iff.mp (SFT.isPullback_baseChange (SFT.isPullback_iff.mpr pb) _))
    (exc.baseChange (SFT.comm_baseChange _ _).pb (SFT.comm_baseChange _ _).pb)
  point := by
    let : Unique (S.bot.pt ((Sp.map τ).pt stdC)) := ⟨⟨SFT.basePt _⟩, SFT.basePt_unique⟩
    let := (S.bot.cart (Sp.map τ)).ptEquiv stdC |>.unique
    exact point w
  prank ι _ := prank w hr ι (PSpace.relBaseChangeIso ι _)
  union h := union w (h.baseChange _)
  wt _ _ _ := weighted w _
  pd h := pd w hp _ (h.cart (SFT.cart _ _))
  wl h _ cut := wl w hw (h.cart (SFT.cart _ _)) (cut.baseChange _)
  hl h _ _ i _ :=
    have : IsClosedImmersion (i.baseChange (Sp.map τ)).hom :=
      MorphismProperty.of_isPullback (SFT.comm_baseChange _ _).pb inferInstance
    hl w hh (h.cart (SFT.cart _ _)) (i.baseChange _) (PSpace.relBaseChangeIso _ _)
  sp := sp w E
  sp_comp := sp_comp w E
  sp_red := sp_red w E

end ComplexBetti

open ComplexBetti

public theorem LocalPurity.assemblyStep [TraceFormula] [Pencil.Geometry]
    [Cell.HBFinite] [Bounded] [BettiExcision] [Cell.KunB]
    (hp : CupPD) (hr : ProjectiveRanks)
    (hw : WeakLefschetz.Compact) (hh : ProjectiveLefschetz)
    (weights : Weights) : LocalPurity where
  roots {S} {τ} E {X} _ _ {f} {n} hn hf h0 i _ := by
    obtain ⟨w⟩ := weights
    have hs : Function.Injective ((sp w E f).app 0) := by
      intro x y h
      obtain ⟨x,rfl⟩ := (cmp w τ X 0).surjective x
      obtain ⟨y,rfl⟩ := (cmp w τ X 0).surjective y
      rw [sp_cmp,sp_cmp] at h
      rw [h0 ((cmp w τ X 0).injective h)]
    have pure := Theory.pure (theory w E hp hr hw hh) hn hf hs i
    rw [← (cmp w τ X i).charpoly_conj (E.sp f i)]
    exact PureCycle.polynomial (LinearMap.charpoly_monic _) pure
      (fun z => (Fields.fixed_iff ℚ z).mp)

end OAI.NumberTheory.Transcendence.Deep.Weil
