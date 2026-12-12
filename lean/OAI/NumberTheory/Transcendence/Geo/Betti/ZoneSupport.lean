module

public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneCup
public import OAI.NumberTheory.Transcendence.Geo.Betti.SupportAPI

/-!
# Support cup via zone cohomology
-/

@[expose] public section
noncomputable section

open Set

namespace OAI.NumberTheory.Transcendence.Betti

open Zone

variable {X Y D U : Type}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D] [TopologicalSpace U]
  {R : Type} [CommRing R]
  {i k l : ℤ} (h : i+k=l)
  {b : C(D, X)} {j : C(U, X)} {W : Set X}

set_option maxHeartbeats 600000 in
lemma NearSupp.read_cup (n : NearSupp W j) {r s t : Zone Y} (p : r*s ≤ t)
    (f : C(X, Y))
    (hr : ∀ u, f (j u) ∈ r.dom) (hs : ∀ x, f x ∈ s.dom) (ht : ∀ x, f x ∈ t.dom)
    (bs : ∀ x : W, f x ∈ s.bd) (bt : ∀ x : W, f x ∈ t.bd)
    (x : H R r i) (y : H R s k) :
    n.cup h (readAbs r (f.comp j) hr x) (readRel s (subVal W) f hs bs y) =
      readRel t (subVal W) f ht bt (cupZH p h x y) := by
  apply (n.bijective R _).1
  let a := subVal (j ⁻¹' W)
  let b := subVal W
  let c := subMap j (mapsTo_preimage j W)
  have e : j.comp a = b.comp c := rfl
  refine (n.cup_spec h (readAbs r (f.comp j) hr x) (readRel s b f hs bs y)).trans ?_
  have ey := relPullH_readRel (u := b) a j c e f hs bs y
  have exy := relPullH_readRel (u := b) a j c e f ht bt (cupZH p h x y)
  refine (congrArg (relCupRightH h (readAbs r (f.comp j) hr x)) ey).trans ?_
  exact (readRel_cup p a (f.comp j) hr (fun u => hs (j u)) (fun u => ht (j u))
    (fun u => bs (c u)) (fun u => bt (c u)) h x y).symm.trans exy.symm

omit [TopologicalSpace X] in
lemma Zone.mul_rel_le {r : Zone X} (cov : Wᶜ ⊆ r.dom) : r * rel W ≤ rel W := by
  refine ⟨fun x _ => ?_, subset_union_right⟩
  exact (em (x ∈ W)).imp (fun m => .inr m) (fun m => ⟨cov m,trivial⟩)

namespace SupportPair

variable (p : SupportPair b j)
include p

lemma models_bd : Models b (range b) :=
  .of_reg _ p.embedding rfl p.regular p.regular_bd

lemma models_open : Models j (range j) :=
  .of_open _ p.openEmbedding rfl

def zOrd : H R (ord (range j)) i ≃ₗ[R] cohom R U i :=
  LinearEquiv.ofBijective _ (p.models_open.bijective i)

def zRel : H R (rel (range b)) i ≃ₗ[R] relCohom R b i :=
  LinearEquiv.ofBijective _ (readRel_bijective (r := rel (range b))
    (f := .id X) b (.id X) p.models_bd i)

lemma zOrd_apply (x : H R (ord (range j)) i) :
    p.zOrd x = readAbs (ord (range j)) j (fun u => mem_range_self u) x := rfl

lemma zRel_apply (x : H R (rel (range b)) i) :
    p.zRel x = readRel (rel (range b)) b (.id X)
      (fun _ => trivial) (fun d => mem_range_self d) x := rfl

lemma zOrd_pullZH {r : Zone Y} (f : C(X, Y)) (hr : ∀ u, f (j u) ∈ r.dom)
    (m : pre f r ≤ ord (range j)) (x : H R r i) :
    p.zOrd (pullZH f m x) = readAbs r (f.comp j) hr x :=
  readAbs_pullZH f m j (fun u => mem_range_self u) x

lemma zRel_pullZH {s : Zone Y} (f : C(X, Y))
    (hs : ∀ x, f x ∈ s.dom) (bs : ∀ d, f (b d) ∈ s.bd)
    (m : pre f s ≤ rel (range b)) (x : H R s i) :
    p.zRel (pullZH f m x) = readRel s b f hs bs x :=
  readRel_pullZH ..

lemma zone_cov : ord (range j) * rel (range b) ≤ rel (range b) :=
  mul_rel_le p.cover

def zoneCup (p : SupportPair b j) (h : i+k=l) :
    cohom R U i →ₗ[R] relCohom R b k →ₗ[R] relCohom R b l :=
  LinearMap.mk₂ R (fun x y => p.zRel (cupZH p.zone_cov h (p.zOrd.symm x) (p.zRel.symm y)))
    (by simp) (by simp) (by simp) (by simp)

lemma zoneCup_cov (x : H R (ord (range j)) i) (y : H R (rel (range b)) k) :
    p.zoneCup h (p.zOrd x) (p.zRel y) = p.zRel (cupZH p.zone_cov h x y) := by
  simp [zoneCup]

lemma zoneCup_read {r s t : Zone Y} (q : r*s ≤ t)
    (f : C(X, Y))
    (hr : ∀ u, f (j u) ∈ r.dom) (hs : ∀ x, f x ∈ s.dom) (ht : ∀ x, f x ∈ t.dom)
    (bs : ∀ d, f (b d) ∈ s.bd) (bt : ∀ d, f (b d) ∈ t.bd)
    (x : H R r i) (y : H R s k) :
    p.zoneCup h (readAbs r (f.comp j) hr x) (readRel s b f hs bs y) =
      readRel t b f ht bt (cupZH q h x y) := by
  have mr : pre f r ≤ ord (range j) :=
    ⟨range_subset_iff.mpr hr, empty_subset _⟩
  have ms : pre f s ≤ rel (range b) :=
    ⟨fun x _ => hs x, range_subset_iff.mpr bs⟩
  have mt : pre f t ≤ rel (range b) :=
    ⟨fun x _ => ht x, range_subset_iff.mpr bt⟩
  rw [← p.zOrd_pullZH f hr mr, ← p.zRel_pullZH f hs bs ms, ← p.zRel_pullZH f ht bt mt,
    zoneCup_cov, pullZH_cup _ p.zone_cov f mr ms mt]

set_option maxHeartbeats 600000 in
lemma zoneCup_spec : IsSupportCup b j h (p.zoneCup (R := R) h) := by
  intro W g n x y
  obtain ⟨x,rfl⟩ := p.zOrd.surjective x
  obtain ⟨y,rfl⟩ := (bijective_readSub (.sub_open n.isOpen) _).2 y
  let f := ContinuousMap.id X
  have hr : ∀ u, f (j u) ∈ (ord (range j)).dom := fun u => mem_range_self u
  have hs : ∀ x, f x ∈ (rel W).dom := fun _ => trivial
  have bs : ∀ x : W, f x ∈ (rel W).bd := fun x => x.2
  have q : ord (range j) * rel W ≤ rel W := mul_rel_le n.cover
  change p.zoneCup h (readAbs _ (f.comp j) hr x) _ =
    fromSub R b g l (n.cup h (readAbs _ (f.comp j) hr x) (readRel _ (subVal W) f hs bs y))
  rw [n.read_cup h q f hr hs hs bs bs]
  have bs' (d : D) : f (b d) ∈ (rel W).bd := g (mem_range_self d)
  have e (m : ℤ) (v : H R (rel W) m) :
      fromSub R b g m (readRel (rel W) (subVal W) f hs bs v) =
        readRel (rel W) b f hs bs' v :=
    relPullH_readRel (u := subVal W) b f (toSub b g) rfl f hs bs v
  change p.zoneCup h (readAbs _ (f.comp j) hr x)
    (fromSub R b g k (readRel (rel W) (subVal W) f hs bs y)) = _
  rw [e, e]
  exact p.zoneCup_read h q f hr hs hs bs' bs' x y

end SupportPair

theorem SupportProducts.assemblyStep : SupportProducts where
  toTautness := Tautness.assemblyStep
  exists_cup p _ _ _ _ _ h := ⟨_,p.zoneCup_spec h⟩

namespace SupportPair

variable (p : SupportPair b j)
include p

lemma supportCup_eq : supportCup (R := R) b j h = p.zoneCup h :=
  letI := SupportProducts.assemblyStep
  (p.unique (p.zoneCup_spec h)).symm

lemma supportCup_zone (x : H R (ord (range j)) i) (y : H R (rel (range b)) k) :
    supportCup b j h (p.zOrd x) (p.zRel y) = p.zRel (cupZH p.zone_cov h x y) := by
  rw [p.supportCup_eq, zoneCup_cov]

end SupportPair

end OAI.NumberTheory.Transcendence.Betti
