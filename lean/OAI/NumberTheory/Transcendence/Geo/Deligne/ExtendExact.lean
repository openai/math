module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.ValDetect
public import OAI.NumberTheory.Transcendence.Geo.Deligne.ExtendMV
public import OAI.NumberTheory.Transcendence.Geo.Deligne.AssocSum
public import OAI.NumberTheory.Transcendence.Geo.Cx.BCSum
public import OAI.NumberTheory.Transcendence.Geo.Cx.CartSum
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact

/-!
# Exactness and scalar extension

Basic short exact sequence, connectivity and quasi-isomorphism lemmas.
A local-to-global principle for extension of scalars wrt free algebras
(e.g. fields), by testing on a basis.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deligne

variable {K : Type} [Field K] {P : (SNC K)ᵒᵖ ⥤ Cx}
  {Q : (SNC K)ᵒᵖ ⥤ Cx} {T : (SNC K)ᵒᵖ ⥤ Cx}

lemma extend_isGE {b : ℤ} (h : Cx.IsGEF P b) : Cx.IsGEF (extend P) b :=
  fun X => ((valSite K).assocCx_isGE P h).cochains (valRep X.unop)

lemma extend_boundedBelow (h : Cx.BoundedBelowF P) : Cx.BoundedBelowF (extend P) :=
  h.imp fun _ => extend_isGE


variable {a : Cx.NatX P Q} {b : Cx.NatX Q T}

lemma extendMap_qiso_loc (h : (assocMap a).Qiso) :
    (extendMap a).Qiso :=
  fun X => h.onCochains (valRep X.unop)

lemma extendMap_qiso (h : a.Qiso) : (extendMap a).Qiso :=
  extendMap_qiso_loc ((valSite K).assocMap_qiso h)

lemma extendMap_shortExact (h : ∀ W, Cx.ShortExact (a.app W) (b.app W)) (X) :
    Cx.ShortExact ((extendMap a).app X) ((extendMap b).app X) :=
  ((valSite K).assocMap_shortExact h).onCochains (valRep X.unop)

lemma extendMap_bijective (i : ℤ)
    (h : ∀ W j, j ≤ i → Function.Bijective ((a.app W).f j)) (X) :
    Function.Bijective (((extendMap a).app X).f i) :=
  (assocMap a).test_onCochains (.id _) (valRep X.unop) .bij i (fun p _ j hj =>
    (valSite K).assocMap_bijective (fun W => h W j hj) p)

variable {I : Type*}

lemma MV.sum {S : Scheme.{0}} {F : I → (SFT S)ᵒᵖ ⥤ Cx}
    (h : ∀ i, MV (F i)) : MV (Cx.sumF F) where
  empty e := Cx.sum.acyclic (fun i => (h i).empty e)
  square e k := Cx.IsCart.sum (fun i => (h i).square e k)

variable [RatioBlowup] [ValDensity] [CharZero K]
  {F : (SchFT K)ᵒᵖ ⥤ Cx} {G : (SchFT K)ᵒᵖ ⥤ Cx}

lemma MV.qiso_of_square
    (hF : MV F) (hG : MV G) (hf : Cx.BoundedBelowF F) (hg : Cx.BoundedBelowF G)
    (u : Cx.NatX F G)
    (l : Cx.NatX P (restrictBasis F)) (r : Cx.NatX Q (restrictBasis G))
    (sq : r.comp a = (restrictMap u).comp l)
    (hl : (assocMap l).Qiso) (hr : (assocMap r).Qiso)
    (ha : a.Qiso) : u.Qiso := by
  apply hF.val_qiso u hG hf hg
  have h := congrArg (assocMap) sq
  unfold assocMap at h
  rw [Site.assocMap_comp,Site.assocMap_comp] at h
  intro p
  exact (Cx.qiso_iff_square (congrArg (fun g => CxSh.Hom.app g p) h.symm)
    (hl p) (hr p)).mp ((valSite K).assocMap_qiso ha p)

attribute [local instance] Cx.ScalarF.comp'
attribute [local implicit_reducible] SnPair.openF
variable {R : Type*} {S : Type*} [Field R] [Field S] {σ : R →+* S}
  [Cx.ScalarF R F] [Cx.ScalarF S G]


lemma MV.hbc_of_square
    [Cx.ScalarF R P] [Cx.ScalarF S Q]
    (hF : MV F) (hG : MV G) (hf : Cx.BoundedBelowF F) (hg : Cx.BoundedBelowF G)
    (u : Cx.NatX F G) (hu : u.Semilinear σ)
    (l : Cx.NatX P (restrictBasis F)) (r : Cx.NatX Q (restrictBasis G))
    (lin : r.Linear S)
    (sq : r.comp a = (restrictMap u).comp l)
    (hl : (assocMap l).Qiso) (hr : (assocMap r).Qiso)
    (ha : a.HBC σ) : u.HBC σ := by
  let := σ.toAlgebra
  let b := Module.Free.chooseBasis R S
  apply (Cx.NatX.hbc_iff_expand b hu).mpr
  refine (MV.sum fun _ => hF).qiso_of_square hG ?_ hg _
    (Cx.sumF.mapX fun _ => l) r ?_ ?_ hr ((Cx.NatX.hbc_iff_expand b ha.semi).mp ha)
  · obtain ⟨n,h⟩ := hf
    exact ⟨n,fun _ => Cx.sum.isGE (fun _ => h _)⟩
  · exact Cx.NatX.ext fun W => Cx.Hom.expand_square
      (congrArg (fun t => Cx.NatX.app t W) sq) (lin W) b
  · exact fun p => (valSite K).qiso_assocSum_map p (fun _ => hl p)

lemma MV.hbc_of_pairs
    (hF : MV F) (hG : MV G) (hf : Cx.BoundedBelowF F) (hg : Cx.BoundedBelowF G)
    (u : Cx.NatX F G) (hu : u.Semilinear σ)
    (ha : ∀ W : SNC K, (u.app (op W.U)).HBC σ) : u.HBC σ := by
  let := σ.toAlgebra
  let b := Module.Free.chooseBasis R S
  apply (Cx.NatX.hbc_iff_expand b hu).mpr
  refine MV.qiso_of_pairs _ (.sum fun _ => hF) hG ?_ hg ?_
  · obtain ⟨n,h⟩ := hf
    exact ⟨n,fun _ => Cx.sum.isGE (fun _ => h _)⟩
  · exact fun W => (Cx.Hom.hbc_iff_expand b (hu _)).mp (ha W)

end OAI.NumberTheory.Transcendence.Deligne
