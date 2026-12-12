module

public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneLocal
public import OAI.NumberTheory.Transcendence.Geo.Betti.Tautness

/-!
# Comparison of zone cohomology to singular cohomology

Zone cohomology maps canonically to singular cohomology on any pair
mapping to the domain and boundary. Comparison is an isomorphism
when this identifies domain and boundary, under regularity or openness.
-/

@[expose] public section
noncomputable section

open Set Topology Function

namespace OAI.NumberTheory.Transcendence.Betti

namespace Zone

variable {A X Y Z D E : Type} [Ring A]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [TopologicalSpace D] [TopologicalSpace E]
  {r r' : Zone X} {s : Zone Y} {i j : ℤ}

instance (f : C(Y, X)) (h : pre f r ≤ s) :
    Fact ((pullZ (A := A) f h).Linear A) := ⟨pullZ_linear A _ _⟩

lemma pre_to_one {f : C(Y, X)} (h : ∀ y, f y ∈ r.dom) : pre f r ≤ 1 :=
  ⟨fun y _ => h y,empty_subset _⟩

/-! ### Absolute -/

def allEquiv : cohom A X i ≃ₗ[A] H A (1 : Zone X) i :=
  LinearEquiv.ofBijective ((toAll A X).HLinear toAll_linear i) (qiso_toAll i)

lemma allEquiv_apply (x : cohom A X i) : allEquiv x = (toAll A X).H i x := rfl

lemma allEquiv_pullH (f : C(Y, X)) (x : cohom A X i) :
    allEquiv (pullH A f i x) = pullZH f (preOne f) (allEquiv x) := by
  rw [allEquiv_apply,pullH_apply,pullZH_apply,allEquiv_apply,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← Cx.Hom.comp_H,pull_toAll]

/-- Read a zone cohomology class on Y. -/
def readAbs (r : Zone X) (f : C(Y, X)) (h : ∀ y, f y ∈ r.dom) :
    H A r i →ₗ[A] cohom A Y i :=
  allEquiv.symm.toLinearMap ∘ₗ pullZH f (pre_to_one h)

lemma allEquiv_readAbs (f : C(Y, X)) (h : ∀ y, f y ∈ r.dom) (x : H A r i) :
    allEquiv (readAbs r f h x) = pullZH f (pre_to_one h) x :=
  LinearEquiv.apply_symm_apply _ _

lemma readAbs_pullZH (f : C(Y, X)) (h : pre f r ≤ s)
    (g : C(Z, Y)) (k : ∀ z, g z ∈ s.dom) (x : H A r i) :
    readAbs s g k (pullZH f h x) = readAbs r (f.comp g) (fun z => h.1 (k z)) x := by
  apply allEquiv.injective
  erw [allEquiv_readAbs,allEquiv_readAbs,pullZH_comp]

lemma readAbs_relax (h : r ≤ r') (f : C(Y, X)) (k : ∀ y, f y ∈ r'.dom) (x : H A r i) :
    readAbs r' f k (relaxH h x) = readAbs r f (fun y => h.1 (k y)) x :=
  readAbs_pullZH (.id X) h f k x

lemma pullH_readAbs (f : C(Y, X)) (h : ∀ y, f y ∈ r.dom) (g : C(Z, Y)) (x : H A r i) :
    pullH A g i (readAbs r f h x) = readAbs r (f.comp g) (fun z => h (g z)) x := by
  apply allEquiv.injective
  rw [allEquiv_pullH,allEquiv_readAbs,allEquiv_readAbs,pullZH_comp]

lemma readAbs_all (f : C(Y, X)) (x : cohom A X i) :
    readAbs 1 f (fun _ => trivial) (allEquiv x) = pullH A f i x := by
  apply allEquiv.injective
  erw [allEquiv_readAbs,allEquiv_pullH]

lemma readAbs_bijective (f : C(Y, X)) (h : ∀ y, f y ∈ r.dom)
    (q : (pullZ (A := A) f (pre_to_one h)).Qiso) (i : ℤ) :
    Bijective (readAbs (A := A) (i := i) r f h) :=
  allEquiv.symm.bijective.comp (q i)

/-- Sufficient conditions for ordinary zone comparison. -/
structure Models (f : C(Y, X)) (S : Set X) : Prop where
  emb : IsEmbedding f
  image : range f = S
  good : IsOpenEmbedding f ∨ BettiRegular X ∧ BettiRegular Y

namespace Models

variable {f : C(Y, X)} {S : Set X} (h : Models f S)
include h

lemma mem (y) : f y ∈ (ord S).dom := show f y ∈ S from h.image ▸ mem_range_self _

lemma qiso : (pullZ (A := A) f (pre_to_one h.mem)).Qiso := by
  have onto : S ⊆ f '' univ := by rw [image_univ,h.image]
  rcases h.good with op|⟨hX,hY⟩
  · exact qiso_pullZ_open f _ op onto (empty_subset _)
  · exact qiso_ord f (fun _ _ => h.mem _) h.emb onto hX hY

lemma bijective (i : ℤ) :
    Bijective (readAbs (A := A) (i := i) (ord S) f h.mem) :=
  readAbs_bijective f h.mem h.qiso _

omit h in
lemma id (X : Type) [TopologicalSpace X] : Models (.id X) univ :=
  ⟨.id,range_id,.inl .id⟩

omit h in
lemma of_open (f : C(Y, X)) (op : IsOpenEmbedding f) (e : range f = S) :
    Models f S := ⟨op.isEmbedding,e,.inl op⟩

omit h in
lemma of_reg (f : C(Y, X)) (hf : IsEmbedding f) (e : range f = S)
    (hX : BettiRegular X) (hY : BettiRegular Y) :
    Models f S := ⟨hf,e,.inr ⟨hX,hY⟩⟩

omit h in
lemma sub_open (op : IsOpen S) : Models (subVal S) S :=
  of_open _ op.isOpenEmbedding_subtypeVal Subtype.range_val

omit h in
lemma sub_reg (hX : BettiRegular X) (hS : BettiRegular S) :
    Models (subVal S) S :=
  of_reg _ .subtypeVal Subtype.range_val hX hS

end Models

/-! ### Relative -/

open Cx

variable (u : C(D, Y))

abbrev allRel (A : Type) [Ring A] (u : C(D, Y)) :=
  fiber (pullZ (A := A) u (preOne u))

def toAllRel : relCochain A u ⟶ₖ allRel A u :=
  fiber.map (toAll A Y) (toAll A D) (pull_toAll u)

lemma toAllRel_linear : (toAllRel (A := A) u).Linear A :=
  fiber.linear_map _ _ _ toAll_linear toAll_linear

lemma toAllRel_qiso : (toAllRel (A := A) u).Qiso :=
  fiber.qiso_map _ qiso_toAll qiso_toAll

def relEquiv : relCohom A u i ≃ₗ[A] (allRel A u).H i :=
  LinearEquiv.ofBijective ((toAllRel u).HLinear (toAllRel_linear u) i) (toAllRel_qiso u i)

lemma relEquiv_apply (x : relCohom A u i) : relEquiv u x = (toAllRel u).H i x := rfl

lemma read_square (r : Zone X) (f : C(Y, X))
    (h : ∀ y, f y ∈ r.dom) (k : ∀ d, f (u d) ∈ r.bd) :
    (pullZ (A := A) u (preOne u)).comp
      (pullZ (r := ord r.dom) f (pre_to_one h)) =
    (pullZ (r := ord r.bd) (f.comp u) (pre_to_one k)).comp
      (relax (ord_le_ord r.sub)) := by
  rw [pullZ_comp,pullZ_relax]

def readLift (r : Zone X) (u : C(D, Y)) (f : C(Y, X))
    (h : ∀ y, f y ∈ r.dom) (k : ∀ d, f (u d) ∈ r.bd) :
    cx A r ⟶ₖ allRel A u :=
  (fiber.map _ _ (read_square u r f h k)).comp (shortExact r).toFiber

lemma π_readLift (f : C(Y, X)) (h : ∀ y, f y ∈ r.dom) (k : ∀ d, f (u d) ∈ r.bd) :
    (fiber.π _).comp (readLift (A := A) r u f h k) = pullZ f (pre_to_one h) := by
  rw [readLift,← Hom.comp_assoc,fiber.π_map,Hom.comp_assoc,ShortExact.π_toFiber,pullZ_relax]

section

variable (f : C(Y, X)) (h : ∀ y, f y ∈ r.dom) (k : ∀ d, f (u d) ∈ r.bd)

@[simp] lemma fst_readLift (a : (cx A r).E i) :
    fiber.fst ((readLift r u f h k).f i a) = (pullZ f (pre_to_one h)).f i a :=
  congrArg (fun g => g.f i a) (π_readLift u f h k)

@[simp] lemma snd_readLift (a : (cx A r).E i) :
    fiber.snd ((readLift r u f h k).f i a) = 0 := by simp [readLift]

lemma readLift_linear : (readLift (A := A) r u f h k).Linear A := by
  intro i r a
  ext
  · simp only [fst_readLift,fiber.fst_smul]
    exact pullZ_linear ..
  · simp

end

/-- Read a zone class on the pair `u` via `f`. -/
def readRel (r : Zone X) (u : C(D, Y)) (f : C(Y, X))
    (h : ∀ y, f y ∈ r.dom) (k : ∀ d, f (u d) ∈ r.bd) :
    H A r i →ₗ[A] relCohom A u i :=
  (relEquiv u).symm.toLinearMap ∘ₗ (readLift r u f h k).HLinear (readLift_linear _ _ _ _) i

lemma relEquiv_readRel (f : C(Y, X)) (h : ∀ y, f y ∈ r.dom) (k : ∀ d, f (u d) ∈ r.bd)
    (x : H A r i) :
    relEquiv u (readRel r u f h k x) = (readLift r u f h k).H i x :=
  LinearEquiv.apply_symm_apply _ _

lemma readRel_bijective {f : C(Y, X)}
    (h : Models f r.dom) (k : Models (f.comp u) r.bd) (i : ℤ) :
    Bijective (readRel (A := A) (i := i) r u f h.mem k.mem) := by
  have q : (readLift (A := A) r u f h.mem k.mem).Qiso :=
    (fiber.qiso_map _ h.qiso k.qiso).comp (shortExact r).qiso_toFiber
  exact (relEquiv u).symm.bijective.comp (q i)

lemma readRel_pullZH (f : C(Y, X)) (p : pre f r ≤ s)
    (u : C(D, Z)) (g : C(Z, Y))
    (h : ∀ z, g z ∈ s.dom) (k : ∀ d, g (u d) ∈ s.bd) (x : H A r i) :
    readRel s u g h k (pullZH f p x) =
      readRel r u (f.comp g) (fun z => p.1 (h z)) (fun d => p.2 (k d)) x := by
  apply (relEquiv u).injective
  erw [relEquiv_readRel,relEquiv_readRel,pullZH_apply, ← AddMonoidHom.comp_apply,← Hom.comp_H]
  congr 2
  ext i a
  · erw [Hom.comp_f, AddMonoidHom.comp_apply, fst_readLift u g h k,
      fst_readLift u (f.comp g) (fun z => p.1 (h z)) (fun d => p.2 (k d)),
      ← AddMonoidHom.comp_apply, ← Hom.comp_f, pullZ_comp]
  · exact (snd_readLift u (f.comp g) (fun z => p.1 (h z)) (fun d => p.2 (k d)) a).symm

lemma readRel_relax (p : r ≤ r') (f : C(Y, X))
    (h : ∀ y, f y ∈ r'.dom) (k : ∀ d, f (u d) ∈ r'.bd) (x : H A r i) :
    readRel r' u f h k (relaxH p x) =
      readRel r u f (fun y => p.1 (h y)) (fun d => p.2 (k d)) x :=
  readRel_pullZH (.id X) p u f h k x

section

variable (v : C(E, Z)) (a : C(Z, Y)) (b : C(E, D)) (w : a.comp v = u.comp b)
include w

lemma allRel_square :
    (pullZ (A := A) v (preOne v)).comp (pullZ a (preOne a)) =
      (pullZ b (preOne b)).comp (pullZ u (preOne u)) := by
  rw [pullZ_comp,pullZ_comp]
  simp only [w]

lemma toAllRel_pull :
    (toAllRel v).comp (relPull A v u a b w) =
      (fiber.map _ _ (allRel_square u v a b w)).comp (toAllRel u) := by
  rw [toAllRel,relPull,toAllRel,fiber.map_comp,fiber.map_comp]
  simp only [pull_toAll]

lemma relEquiv_pull (x : relCohom A u i) :
    relEquiv v (relPullH A v u a b w i x) =
      (fiber.map _ _ (allRel_square u v a b w)).H i (relEquiv u x) := by
  rw [relEquiv_apply,relPullH_apply,← AddMonoidHom.comp_apply,← Hom.comp_H,toAllRel_pull,
      Hom.comp_H,AddMonoidHom.comp_apply,relEquiv_apply]

lemma relPullH_readRel (f : C(Y, X))
    (h : ∀ y, f y ∈ r.dom) (k : ∀ d, f (u d) ∈ r.bd) (x : H A r i) :
    relPullH A v u a b w i (readRel r u f h k x) =
      readRel r v (f.comp a) (fun z => h (a z)) (fun e => by
        change f ((a.comp v) e) ∈ _
        rw [w]
        exact k (b e)) x := by
  apply (relEquiv v).injective
  rw [relEquiv_pull,relEquiv_readRel,relEquiv_readRel,
      ← AddMonoidHom.comp_apply,← Hom.comp_H]
  congr 2
  ext j s
  · rw [Hom.comp_f,AddMonoidHom.comp_apply,fiber.fst_map,fst_readLift,fst_readLift,
      ← AddMonoidHom.comp_apply,← Hom.comp_f,pullZ_comp]
  · simp

end

lemma readRel_congr (f g : C(Y, X))
    (h : ∀ y, f y ∈ r.dom) (k : ∀ d, f (u d) ∈ r.bd)
    (h' : ∀ y, g y ∈ r.dom) (k' : ∀ d, g (u d) ∈ r.bd)
    (e : f = g) (x : H A r i) :
    readRel r u f h k x = readRel r u g h' k' x := by subst e; rfl

lemma allEquiv_πH (x : relCohom A u i) :
    allEquiv (πH A u i x) = (fiber.π _).H i (relEquiv u x) := by
  rw [allEquiv_apply,πH_apply,relEquiv_apply,toAllRel,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Hom.comp_H, ← Hom.comp_H,fiber.π_map]

lemma πH_readRel (f : C(Y, X))
    (h : ∀ y, f y ∈ r.dom) (k : ∀ d, f (u d) ∈ r.bd) (x : H A r i) :
    πH A u i (readRel r u f h k x) = readAbs r f h x := by
  apply allEquiv.injective
  rw [allEquiv_πH,relEquiv_readRel,← AddMonoidHom.comp_apply,← Hom.comp_H,
    π_readLift,allEquiv_readAbs,pullZH_apply]

lemma relEquiv_δH (e : i+1=j) (x : cohom A D i) :
    relEquiv u (δH A u e x) = fiber.δ _ e (allEquiv x) :=
  (fiber.naturality _ _ (pull_toAll u) e x).symm

lemma readRel_δ (f : C(Y, X))
    (h : ∀ y, f y ∈ r.dom) (k : ∀ d, f (u d) ∈ r.bd)
    (e : i+1=j) (x : H A (ord r.bd) i) :
    readRel r u f h k ((shortExact r).δ e x) =
      δH A u e (readAbs (ord r.bd) (f.comp u) k x) := by
  apply (relEquiv u).injective
  erw [relEquiv_δH,allEquiv_readAbs,relEquiv_readRel,readLift,Hom.comp_H,
    AddMonoidHom.comp_apply,ShortExact.toFiber_δ,← fiber.naturality,pullZH_apply]

/-! ### Primary cases -/

variable {S S' : Set X} {T : Set Y}

def readOrd : H A (ord S) i →ₗ[A] cohom A S i :=
  readAbs _ (subVal S) (fun x => x.2)

lemma bijective_readOrd (h : Models (subVal S) S) (i : ℤ) :
    Bijective (readOrd (A := A) (i := i) (S := S)) := h.bijective _

lemma pullH_readOrd (f : C(Y, X)) (h : MapsTo f T S) (x : H A (ord S) i) :
    pullH A (subMap f h) i (readOrd x) = readOrd (pullZH f (pre_ord h) x) := by
  erw [readOrd,pullH_readAbs,readOrd,readAbs_pullZH]; rfl

lemma subIncl_readOrd (h : S' ⊆ S) (x : H A (ord S) i) :
    pullH A (subIncl h) i (readOrd x) = readOrd (relaxH (ord_le_ord h) x) :=
  pullH_readOrd (.id X) h x

def readSub : H A (rel S) i →ₗ[A] subH A S i :=
  readRel _ (subVal S) (.id X) (fun _ => trivial) (fun x => x.2)

lemma bijective_readSub (h : Models (subVal S) S) (i : ℤ) :
    Bijective (readSub (A := A) (i := i) (S := S)) :=
  readRel_bijective (r := rel S) (f := .id X) (subVal S) (.id X) h _

lemma πH_readSub (x : H A (rel S) i) :
    πH A (subVal S) i (readSub x) =
      readAbs (rel S) (.id X) (fun _ => trivial) x :=
  πH_readRel ..

lemma readSub_pullZH (f : C(Y, X)) (h : pre f r ≤ rel T) (x : H A r i) :
    readSub (pullZH f h x) =
      readRel r (subVal T) f (fun _ => h.1 trivial) (fun y => h.2 y.2) x :=
  readRel_pullZH f h _ (.id Y) (fun _ => trivial) (fun y => y.2) x

lemma subPull_readSub (f : C(Y, X)) (h : MapsTo f T S) (x : H A (rel S) i) :
    subPull A f h i (readSub x) = readSub (pullZH f (pre_rel h) x) := by
  erw [readSub_pullZH,subPull_def,readSub,relPullH_readRel]; rfl

lemma subForget_readSub (h : S' ⊆ S) (x : H A (rel S) i) :
    subForget A h i (readSub x) = readSub (relaxH (rel_le_rel h) x) :=
  subPull_readSub (.id X) h x

lemma readSub_δ (e : i+1=j) (x : H A (ord S) i) :
    readSub ((shortExact (rel S)).δ e x) =
      δH A (subVal S) e (readOrd x) :=
  readRel_δ ..

lemma extends_ord (x : H A (ord S) i) :
    ∃ U : Set X, IsOpen U ∧ ∃ h : S ⊆ U, ∃ y, relaxH (ord_le_ord h) y = x :=
  let ⟨D,_,op,_,h,_,lift⟩ := extends_zone x
  ⟨D,op,h,lift _ _ Subset.rfl (empty_subset _)⟩

lemma extends_rel (x : H A (rel S) i) :
    ∃ U : Set X, IsOpen U ∧ ∃ h : S ⊆ U, ∃ y, relaxH (rel_le_rel h) y = x :=
  let ⟨_,B,_,op,hd,h,lift⟩ := extends_zone x
  ⟨B,op,h,lift _ _ hd Subset.rfl⟩

end Zone

open Zone

theorem Tautness.assemblyStep : Tautness where
  extend hX hS _ x := by
    obtain ⟨x,rfl⟩ := (bijective_readOrd (Models.sub_reg hX hS) _).2 x
    obtain ⟨U,op,h,y,rfl⟩ := extends_ord x
    exact ⟨U,op,h,readOrd y,subIncl_readOrd h y⟩
  lift hX hS _ x := by
    obtain ⟨x,rfl⟩ := (bijective_readSub (Models.sub_reg hX hS) _).2 x
    obtain ⟨U,op,h,y,rfl⟩ := extends_rel x
    exact ⟨U,op,h,readSub y,subForget_readSub h y⟩

end OAI.NumberTheory.Transcendence.Betti
