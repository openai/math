module

public import OAI.Yamabe.Surgery.CoframePair
public import OAI.Yamabe.Surgery.CoframeLineIdentities
public import OAI.Yamabe.Surgery.BlockPointAreaProduct
import OAI.Yamabe.Surgery.CoframeWedgeCalculus

namespace OAI

/-! # Pairing of Lines: pointwise algebra -/

public section
noncomputable section
namespace Yamabe.Surgery.SurfaceCalibration

open Manifolds

variable {E F G H : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

private lemma complexWedge_smul_both {m n : ℕ} (c d : ℂ) (x : Alternating E ℂ m)
    (y : Alternating E ℂ n) :
    (c • x) ⋏ᵢ (d • y) = (c*d) • (x ⋏ᵢ y) := by
  rw [complexWedge_smul_left, complexWedge_smul_right, mul_smul]

section
variable (e f : Alternating E ℂ 1) (n m : Alternating E ℂ 2)

lemma fuse_smul (c d : ℂ) :
    fuse (c • e) (d • f) (c • n) (d • m) = (c*d) • fuse e f n m := by
  simp only [fuse, complexWedge_smul_both, smul_sub]

lemma pull_fuse (L : F →L[ℝ] E) :
    Alternating.pull L (fuse e f n m) =
      fuse (e.pull L) (f.pull L) (n.pull L) (m.pull L) := by
  simp [fuse, pull_complexWedge]

lemma conjPart_fuse :
    conjPart (fuse e f n m) =
      fuse (conjPart e) (conjPart f) (conjPart n) (conjPart m) := by
  simp [fuse, conjPart_sub, conjPart_complexWedge]

lemma fuse_swap :
    fuse f e m n = -fuse e f n m := by
  unfold fuse
  blade

@[simp] lemma fuse_zero : fuse e f 0 0 = 0 := by simp [fuse]

end

section pair
variable (a b : SurfaceCalibration E)

@[simp] lemma g_pair : (a.pair b).metric = a.metric + b.metric := rfl
@[simp] lemma q_pair : (a.pair b).weight = a.weight * b.weight := rfl
@[simp] lemma l_pair : (a.pair b).logDerivative = a.logDerivative + b.logDerivative := rfl
@[simp] lemma area_pair : (a.pair b).area = a.area + b.area := rfl

lemma pair_ofFrame (e : Alternating E ℂ 1) (q : ℝ) (l : Alternating E ℝ 1) (n : Alternating E ℂ 2)
    (f : Alternating E ℂ 1) (r : ℝ) (k : Alternating E ℝ 1) (m : Alternating E ℂ 2) :
    pair (ofFrame e q l n) (ofFrame f r k m) =
      SignedCalibration.ofFrame e f (q*r) (l+k) (fuse e f n m) := by
  refine SignedCalibration.ext rfl rfl rfl rfl ?_
  ext p : 1
  constructor
  · rintro ⟨_,⟨c,hc,rfl⟩,_,⟨d,hd,rfl⟩,hp⟩
    simpa only [fuse_smul, complexWedge_smul_both, SignedCalibration.ofFrame,
      phaseOrbit_smul _ _ (show ‖c*d‖ = 1 by simp [hc,hd])] using hp
  · intro hp
    exact ⟨_,phaseOrbit_self e n,_,phaseOrbit_self f m,hp⟩

lemma Representable.pair {a b : SurfaceCalibration E} (ha : a.Representable)
    (hb : b.Representable) : (a.pair b).Representable := by
  rcases ha with ⟨_,_,_,_,rfl⟩
  rcases hb with ⟨_,_,_,_,rfl⟩
  exact ⟨_,_,_,_,_,pair_ofFrame ..⟩

private lemma pair_subset_swap : (a.pair b).phaseClass ⊆ (b.pair a).phaseClass := by
  rintro _ ⟨u,hu,v,hv,c,hc,rfl⟩
  refine ⟨v,hv,u,hu,-c,by simpa,?_⟩
  have he : v.1 ⋏ᵢ u.1 = -(u.1 ⋏ᵢ v.1) := by blade
  rw [he, fuse_swap u.1]
  simp

lemma pair_comm : a.pair b = b.pair a :=
  SignedCalibration.ext (add_comm a.metric b.metric) (mul_comm a.weight b.weight) (add_comm a.logDerivative b.logDerivative) (add_comm a.area b.area)
    (Set.Subset.antisymm (pair_subset_swap _ _) (pair_subset_swap _ _))

lemma pull_pair (L : F →L[ℝ] E) (a b : SurfaceCalibration E) :
    SignedCalibration.pull L (a.pair b) = pair (a.pull L) (b.pull L) := by
  refine SignedCalibration.ext rfl rfl rfl rfl ?_
  ext p : 1
  constructor
  · rintro ⟨q,⟨u,hu,v,hv,hq⟩,rfl⟩
    refine ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,?_⟩
    dsimp only
    rw [← pull_complexWedge, ← pull_fuse, ← image_pull_phaseOrbit]
    exact ⟨q,hq,rfl⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,hp⟩
    dsimp only at hp
    rw [← pull_complexWedge, ← pull_fuse, ← image_pull_phaseOrbit] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    exact ⟨q,⟨u,hu,v,hv,hq⟩,rfl⟩

lemma flip_pair :
    (a.pair b).flip = pair a.flip b.flip := by
  refine SignedCalibration.ext rfl rfl rfl (neg_add _ _) ?_
  ext p : 1
  constructor
  · rintro ⟨q,⟨u,hu,v,hv,hq⟩,rfl⟩
    refine ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,?_⟩
    dsimp only
    rw [← conjPart_complexWedge, ← conjPart_fuse, ← image_conjPart_phaseOrbit]
    exact ⟨q,hq,rfl⟩
  · rintro ⟨_,⟨u,hu,rfl⟩,_,⟨v,hv,rfl⟩,hp⟩
    dsimp only at hp
    rw [← conjPart_complexWedge, ← conjPart_fuse, ← image_conjPart_phaseOrbit] at hp
    obtain ⟨q,hq,rfl⟩ := hp
    exact ⟨q,⟨u,hu,v,hv,hq⟩,rfl⟩

lemma signed_pair (s : ℤ) (a b : SurfaceCalibration E) :
    SignedCalibration.signed s (a.pair b) = pair (a.signed s) (b.signed s) := by
  unfold signed SignedCalibration.signed
  split
  · rfl
  · exact flip_pair _ _

lemma Flat.pair {a b : SurfaceCalibration E} (ha : a.Flat) (hb : b.Flat) :
    ∀ p ∈ (a.pair b).phaseClass, p.2 = 0 := by
  rintro _ ⟨u,hu,v,hv,c,hc,rfl⟩
  simp [ha u hu, hb v hv]

end pair

section prod
open ContinuousLinearMap
variable (a : SurfaceCalibration E) (b : SurfaceCalibration F)

@[simp] lemma g_prod : (a.prod b).metric = Gram.cross a.metric b.metric := rfl
@[simp] lemma q_prod : (a.prod b).weight = a.weight * b.weight := rfl
@[simp] lemma l_prod :
    (a.prod b).logDerivative = a.logDerivative.pull (fst ℝ E F) + b.logDerivative.pull (snd ℝ E F) := rfl
@[simp] lemma area_prod : (a.prod b).area = productArea a.area b.area := rfl

lemma Representable.prod {a : SurfaceCalibration E} {b : SurfaceCalibration F}
    (ha : a.Representable) (hb : b.Representable) :
    (a.prod b).Representable :=
  (ha.pull _).pair (hb.pull _)

lemma Flat.prod {a : SurfaceCalibration E} {b : SurfaceCalibration F} (ha : a.Flat) (hb : b.Flat) :
    ∀ p ∈ (a.prod b).phaseClass, p.2 = 0 :=
  (ha.pull _).pair (hb.pull _)

lemma pull_prod (L : G →L[ℝ] E) (M : G →L[ℝ] F) (a : SurfaceCalibration E)
    (b : SurfaceCalibration F) :
    SignedCalibration.pull (L.prod M) (a.prod b) = pair (a.pull L) (b.pull M) := by
  rw [SurfaceCalibration.prod, pull_pair, ← pull_comp, ← pull_comp]
  rfl

lemma pull_prodMap (L : G →L[ℝ] E) (M : H →L[ℝ] F) (a : SurfaceCalibration E)
    (b : SurfaceCalibration F) :
    SignedCalibration.pull (L.prodMap M) (a.prod b) = (a.pull L).prod (b.pull M) := by
  rw [show L.prodMap M = (L ∘L fst ℝ G H).prod (M ∘L snd ℝ G H) from rfl]
  simpa only [SurfaceCalibration.prod,pull_comp] using pull_prod (L ∘L fst ℝ G H) (M ∘L snd ℝ G H) a b

lemma pull_prod_swap :
    SignedCalibration.pull (ContinuousLinearEquiv.prodComm ℝ F E).toContinuousLinearMap
      (a.prod b) = b.prod a :=
  (pull_prod (snd ℝ F E) (fst ℝ F E) a b).trans (pair_comm _ _)

lemma flip_prod : (a.prod b).flip = a.flip.prod b.flip := by
  simp only [SurfaceCalibration.prod, flip_pair, pull_flip]

lemma signed_prod (s : ℤ) (a : SurfaceCalibration E) (b : SurfaceCalibration F) :
    SignedCalibration.signed s (a.prod b) = (a.signed s).prod (b.signed s) := by
  simp only [SurfaceCalibration.prod, signed_pair, pull_signed]

end prod

end Yamabe.Surgery.SurfaceCalibration

end

end

end OAI
