module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.Weight
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Partition
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodShift

/-!
# Purity from a partition on the associated graded

For the weight filtration of a logarithmic complex L, the associated
graded splits as a tuple of complexes on closed subspaces, each of
which satisfies a purity property. We show that to get raw opposition
for L it suffices to check conjugation on stalks, using the factorization
lemma from Weight.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CxSh.Log

open Function Topology

variable {i p q m n : ℤ}

section

variable {S : Site} {A : CxSh S} {B : CxSh S}
  {f : A.Hom B} {σ : B.Hom B}

abbrev CutH (A : CxSh S) (i p : ℤ) := (A.cut p).cx.Rsections.H i

def pieces (f : A.Hom B) (σ : B.Hom B) (i p q : ℤ)
    (x : CutH A i p × CutH A i q) : B.Rsections.H i :=
  f.rg.H i ((A.cut p).ι.rg.H i x.1) +
    σ.rg.H i (f.rg.H i ((A.cut q).ι.rg.H i x.2))

/-- A comparison between two complexes computing the same objects.
The source carries a filtration (by cut); the target carries a real
structure. They induce a pure Hodge structure on cohomology.
We package this without scalars or checking involutivity.

We include bounds for later use: locally the cohomology is concentrated
in degree m. This is not a claim about global cohomology. -/
structure Pure (m : ℤ) (f : A.Hom B) (σ : B.Hom B) : Prop where
  qi : f.Qiso
  ge : B.IsGE m
  le : B.IsHLE m
  bijective (i p q : ℤ) (hpq : p + q = m + i + 1) :
    Bijective (pieces f σ i p q)

def shiftH (A : CxSh S) (i n : ℤ) :
    (A.shift n).Rsections.H i ≃+ A.Rsections.H (i+n) :=
  (AddEquiv.ofBijective _ ((A.rgShift n).qiso_of_bijective (A.rgShift_bijective n) i)).trans
    (Cx.shift.HEquiv _ rfl)

lemma shiftH_natural (f : A.Hom B) (x) :
    shiftH B i n ((f.shift n).rg.H i x) = f.rg.H (i+n) (shiftH A i n x) := by
  have e := Cx.Hom.congr_H (f.rgShift n) x
  simp only [Cx.Hom.comp_H,AddMonoidHom.comp_apply] at e
  exact (congrArg (Cx.shift.HEquiv _ rfl) e).trans (Cx.Hom.HEquiv_shift ..)

lemma isCut_shift (A : CxSh S) (p n : ℤ) :
    IsCut ((A.cut (p+n)).ι.shift n) p where
  ge x i hi := cut.isGE x (i+n) (by omega)
  bijective x i hi :=
    Cx.cut.val_bijective (X := A.stalk x) (show p+n ≤ i+n by omega)

def shiftCut (A : CxSh S) (i p n : ℤ) :
    CutH (A.shift n) i p ≃+ CutH A (i+n) (p+n) :=
  ((isCut_shift A p n).equiv i).symm.trans (shiftH _ _ n)

lemma shiftH_cut (A : CxSh S) (x) :
    shiftH A i n (((A.shift n).cut p).ι.rg.H i x) =
      (A.cut (p+n)).ι.rg.H (i+n) (shiftCut A i p n x) := by
  obtain ⟨x,rfl⟩ := ((isCut_shift A p n).equiv i).surjective x
  rw [IsCut.ι_equiv, shiftH_natural, shiftCut, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]

lemma Pure.shift (h : Pure m f σ) (n : ℤ) :
    Pure (m-n) (f.shift n) (σ.shift n) where
  qi x := (Cx.Hom.qiso_shift _).mpr (h.qi x)
  ge := h.ge.shift n
  le x i hi :=
    ⟨fun _ _ => (Cx.shift.HEquiv (B.stalk x) (show i+n = i+n from rfl)).injective
      ((h.le x _ (by omega)).elim ..)⟩
  bijective i p q hpq := by
    rw [← (shiftH B i n).bijective.of_comp_iff']
    have eq :
        shiftH B i n ∘ pieces (f.shift n) (σ.shift n) i p q =
          pieces f σ (i+n) (p+n) (q+n) ∘ Prod.map (shiftCut A i p n) (shiftCut A i q n) := by
      funext x
      simp only [comp_apply,pieces,map_add,shiftH_natural,shiftH_cut]
      rfl
    rw [eq]
    exact (h.bijective _ _ _ (by omega)).comp
      ((shiftCut ..).bijective.prodMap (shiftCut ..).bijective)

lemma zsmul_rg (f : A.Hom B) (z : ℤ) (x) :
    (z • f).rg.H i x = z • f.rg.H i x :=
  map_zsmul (show _ →+ _ from
    { toFun := fun g : A.Hom B => g.rg.H i x
      map_zero' := by rw [Hom.rg_zero,Cx.Hom.zero_H]; rfl
      map_add' := by intros; rw [Hom.rg_add,Cx.Hom.add_H]; rfl }) z f

lemma Pure.sign (h : Pure m f σ) (n : ℤ) :
    Pure m f (Cx.sign n • σ) where
  qi := h.qi
  ge := h.ge
  le := h.le
  bijective i p q hpq := by
    have eq :
        pieces f (Cx.sign n • σ) i p q =
          pieces f σ i p q ∘ Prod.map id (Cx.sign n • ·) := by
      funext ⟨x,y⟩
      simp only [pieces,zsmul_rg,comp_apply,Prod.map_apply,id_eq,map_zsmul]
    rw [eq]
    exact (h.bijective i p q hpq).comp
      (bijective_id.prodMap (Involutive.bijective (Cx.sign_smul_sign_smul n)))

lemma Pure.twist (h : Pure 0 f σ) (m : ℤ) :
    Pure m (f.shift (-m)) ((Cx.sign m • σ).shift (-m)) := by
  simpa only [zero_sub,neg_neg] using (h.sign m).shift (-m)

end

open Arrow

abbrev cutArr {S : Site} {T : Site} {A : CxSh S} {B : CxSh T}
    (u : A.Arrow B) (p : ℤ) :=
  u.restrict (cut.mapsTo u p)

lemma cut_partition {S : Site} {J : Type*} {T : J → Site}
    {A : CxSh S} {B : ∀ j, CxSh (T j)} {u : ∀ j, A.Arrow (B j)}
    (h : Partition u) (p) :
    Partition (fun j => cutArr (u j) p) := by
  intro x i
  rcases lt_or_ge i p with hi | hi
  · exact Cx.bijective_of_subsingletons _ (cut.isGE x i hi)
      ⟨fun _ _ => funext fun k => (cut.isGE k.2.val i hi).elim ..⟩
  have a : Bijective (((A.cut p).ι.app x).f i) := Cx.cut.val_bijective hi
  have b (k : FiberIndex (fun j => cutArr (u j) p) x) :
      Bijective ((((B k.1).cut p).ι.app k.2.val).f i) := Cx.cut.val_bijective hi
  rw [← (Bijective.piMap b).of_comp_iff']
  refine Eq.mpr (congrArg Bijective ?_) ((h x i).comp a)
  refine funext fun z => funext ?_
  rintro ⟨j,y,rfl⟩
  rfl

variable {X : Type} [TopologicalSpace X] {L : CxSh (TopSite X)} {W : L.WFil}
    {R : CxSh (TopSite X)} {f : L.Hom R} {σ : R.Hom R}

/-- Identification of the graded piece with pure summands on closed subsets. -/
structure Split (W : L.WFil) (m : ℤ) where
  J : Type
  [finite : Finite J]
  Y : J → Type
  [top : ∀ j, TopologicalSpace (Y j)]
  A (j) : CxSh.{0,0} (TopSite (Y j))
  B (j) : CxSh.{0,0} (TopSite (Y j))
  res (j) : (gr W m).Arrow (A j)
  map (j) : (A j).Hom (B j)
  bar (j) : (B j).Hom (B j)
  part : Partition res
  closed (j) : IsClosedEmbedding (res j).base
  pure (j) : Pure m (map j) (bar j)

attribute [instance] Split.finite Split.top

namespace Split
variable (s : Split W m)

include s in
lemma gr_le : (gr W m).IsHLE m := by
  intro x i hi
  refine ⟨fun _ _ => (s.part.H x i).1 (funext fun k => ?_)⟩
  exact ((s.pure k.1).qi k.2.val i).1 (((s.pure k.1).le k.2.val i hi).elim ..)

abbrev arrow (j) := (s.map j).arrow.comp (s.res j)

abbrev Index (x : X) := FiberIndex s.res x

abbrev Tuple (x : X) :=
  (k : s.Index x) → ((s.B k.1).stalk k.2.val).H m

def coords (hW : Models W) (x : X) :
    (L.stalk x).H m ≃+ s.Tuple x :=
  (hW.grClass m x).trans (AddEquiv.ofBijective
    (AddMonoidHom.pi fun k : s.Index x =>
      (((s.map k.1).app k.2).H m).comp ((fiberMap s.res x k).H m))
    ((Bijective.piMap (fun k : s.Index x => (s.pure k.1).qi k.2 m)).comp
      (s.part.H x m)))

lemma coords_apply (hW : Models W) (x : X) (a) (k : s.Index x) :
    s.coords hW x a k =
      ((s.map k.1).app k.2).H m ((fiberMap s.res x k).H m (hW.grClass m x a)) :=
  rfl

def barTuple (x : X) : s.Tuple x →+ s.Tuple x where
  toFun a k := ((s.bar k.1).app k.2).H m (a k)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

def Local (hW : Models W) (f : L.Hom R) (σ : R.Hom R) (x : X) : Prop :=
  Bijective ((f.app x).H m) ∧
    ∀ a b, (σ.app x).H m ((f.app x).H m a) = (f.app x).H m b →
      s.barTuple x (s.coords hW x a) = s.coords hW x b

def cutCoords (p i : ℤ) (a : (gr (cutFil W p) m).Rsections.H i) (j) :
    CutH (s.A j) i p :=
  (cutArr (s.res j) p).rg.H i ((isCut_cutMap W p m).equiv i a)

lemma cutCoords_bijective (p i : ℤ) : Bijective (s.cutCoords p i) :=
  ((cut_partition s.part p).rgH s.closed i).comp ((isCut_cutMap W p m).equiv i).bijective

lemma arrow_cut (p i : ℤ) (a) (j) :
    (s.arrow j).rg.H i ((cutMap W p m).rg.H i a) =
      (s.map j).rg.H i (((s.A j).cut p).ι.rg.H i (s.cutCoords p i a j)) := by
  have h := congrArg Arrow.rg ((s.res j).ι_restrict (cut.mapsTo _ p))
  rw [rg_comp, rg_comp, Hom.rg_arrow, Hom.rg_arrow] at h
  rw [arrow,rg_comp,Hom.rg_arrow,Cx.Hom.comp_H,AddMonoidHom.comp_apply,
    cutCoords,cutArr,← AddMonoidHom.comp_apply (((s.A j).cut p).ι.rg.H i),
    ← Cx.Hom.comp_H,h,Cx.Hom.comp_H,AddMonoidHom.comp_apply,IsCut.ι_equiv]

lemma arrow_bijective (i : ℤ) : Bijective (fun a j => (s.arrow j).rg.H i a) := by
  simp only [arrow,rg_comp,Hom.rg_arrow,Cx.Hom.comp_H,AddMonoidHom.comp_apply]
  exact (Bijective.piMap fun j => (s.pure j).qi.rg i).comp (s.part.rgH s.closed i)

lemma coords_arrow (hW : Models W) (j : s.J) (q) (a) :
    s.coords hW ((s.arrow j).base q) a ⟨j,q,rfl⟩ =
      ((s.arrow j).app q).H m (hW.grClass m _ a) := by
  exact DFunLike.congr_fun
    (Cx.Hom.comp_H ((s.map j).app q) ((s.res j).app q) m).symm (hW.grClass m _ a)

lemma factorization (hW : Models W) (hf : f.Qiso)
    (hl : ∀ x, s.Local hW f σ x) (i : ℤ) (j) :
    ∃ d : (truncGr R m).Rsections.H i →+ (s.B j).Rsections.H i,
      (∀ a, d ((truncMap f m).rg.H i a) =
        (s.arrow j).rg.H i ((weightMap hW.le m).rg.H i a)) ∧
      (∀ a, d ((truncMap (σ.comp f) m).rg.H i a) =
        (s.bar j).rg.H i ((s.arrow j).rg.H i ((weightMap hW.le m).rg.H i a))) :=
  factor_rg hW (s.pure j).ge hf _ _ _ (by
    intro q a b hab
    rw [← s.coords_arrow hW, ← s.coords_arrow hW]
    rw [Hom.comp_app,Cx.Hom.comp_H,AddMonoidHom.comp_apply] at hab
    exact congrFun ((hl _).2 a b hab) ⟨j,q,rfl⟩) i

lemma joint (hW : Models W) (hf : f.Qiso)
    (hl : ∀ x, s.Local hW f σ x) (hpq : p + q = m + i + 1) :
    Deligne.Joint ((cutMap W p m).rg.H i) ((cutMap W q m).rg.H i)
      ((weightMap hW.le m).rg.H i) ((truncMap f m).rg.H i)
      ((truncMap (σ.comp f) m).rg.H i) := by
  choose d d1 d2 using s.factorization hW hf hl i
  have bw := (hW.weight_qiso m).rg i
  let e := AddEquiv.ofBijective _ bw
  have he a : (weightMap hW.le m).rg.H i (e.symm a) = a := e.apply_symm_apply _
  refine ⟨e.symm,he,?_⟩
  have bd : Bijective (fun a j => d j a) := by
    rw [← Bijective.of_comp_iff _ ((trunc_qiso hf m).rg i)]
    refine Eq.mpr (congrArg Bijective ?_) ((s.arrow_bijective i).comp bw)
    exact funext fun a => funext fun j => d1 j a
  rw [← bd.of_comp_iff']
  refine Eq.mpr (congrArg Bijective ?_)
    ((Bijective.piMap fun j => (s.pure j).bijective i p q hpq).comp
      ((Equiv.arrowProdEquivProdArrow ..).symm.bijective.comp
        ((s.cutCoords_bijective p i).prodMap (s.cutCoords_bijective q i))))
  funext ⟨a,b⟩ j
  simp only [comp_apply,map_add,d1,d2,he,s.arrow_cut,Prod.map_apply]
  rfl

end Split

theorem opposed_of_split (s : ∀ m, Split W m)
    (h0 : L.IsGE 0)
    (bot : ∀ x m i, m < 0 → W m x i = ⊥)
    (top : ∀ x m i, i ≤ m → W m x i = ⊤)
    (hl : ∀ hW m x, (s m).Local hW f σ x) :
    Opposed W f σ := by
  have hW := models_of_gr W h0 bot top (fun m => (s m).gr_le)
  have hf : f.Qiso := fun x m => (hl hW m x).1
  exact ⟨hW,hf,fun m _ _ _ => (s m).joint hW hf (hl hW m)⟩

namespace Split

/-- Checking the local condition by means of generators indexed by
the fiber. We allow explicit coefficients to use only additive maps. -/
lemma local_of_generators {I : Type*} [Fintype I] [DecidableEq I]
    {K : Type*} [Zero K]
    (s : Split W m) (hW : Models W) (x : X)
    (idx : s.Index x → I) (hi : Bijective idx)
    (c : ∀ k : s.Index x, K → ((s.B k.1).stalk k.2.val).H m)
    (hc : ∀ k, Bijective (c k)) (c0 : ∀ k, c k 0 = 0)
    (a : I → K → (L.stalk x).H m)
    (b : I → K → (R.stalk x).H m)
    (hb : Bijective (fun v : I → K => ∑ i, b i (v i)))
    (comp : ∀ i z, (f.app x).H m (a i z) = b i z)
    (res : ∀ i z k, s.coords hW x (a i z) k =
      c k (if idx k = i then z else 0))
    (twist : K → K)
    (conj : ∀ i z, (σ.app x).H m (b i z) = b i (twist z))
    (bar : ∀ k z, ((s.bar k.1).app k.2).H m (c k z) = c k (twist z)) :
    s.Local hW f σ x := by
  let A (v : I → K) := ∑ i, a i (v i)
  have fa (v) : (f.app x).H m (A v) = ∑ i, b i (v i) := by
    simp only [A,map_sum,comp]
  have ca (v) (k) : s.coords hW x (A v) k = c k (v (idx k)) := by
    simp only [A,map_sum,Finset.sum_apply,res,apply_ite (c k),c0]
    simp
  have ba : Bijective A := by
    rw [← (s.coords hW x).bijective.of_comp_iff']
    exact (Eq.mpr (congrArg Bijective (funext fun v => funext (ca v)))
      ((Bijective.piMap hc).comp hi.comp_right))
  have bf : Bijective ((f.app x).H m) := by
    rw [← Bijective.of_comp_iff _ ba]
    exact Eq.mpr (congrArg Bijective (funext fa)) hb
  refine ⟨bf, fun y z e => ?_⟩
  obtain ⟨v,rfl⟩ := ba.2 y
  rw [show z = A (fun i => twist (v i)) from bf.1 (by
    simp only [← e, fa,map_sum,conj])]
  funext k
  change ((s.bar k.1).app k.2).H m (s.coords hW x _ k) = _
  rw [ca, ca, bar]

end Split

end OAI.NumberTheory.Transcendence.CxSh.Log
