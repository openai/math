module

public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Basic
public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
public import Mathlib.AlgebraicTopology.DoldKan.HomotopyEquivalence
public import Mathlib.AlgebraicTopology.DoldKan.Degeneracies

/-!
# Normalization operator on simplicial chains

`normal` is the Dold-Kan projection on normalized (Moore) chains.
`normalHomotopy` connects it naturally to the identity. The projection kills degenerate
simplices (`normal_degenerate`). In positive degrees, any homology class
has a representative cycle with *all* faces zero (`sphere_surjective`).
-/

public section
noncomputable section
open CategoryTheory

universe u

namespace OAI.NumberTheory.Transcendence.Cx

variable {X Y : ChainComplex AddCommGrpCat.{u} ℕ}
  {i j : ℤ} {n : ℕ}

lemma reindex_ofChainPut (h : i = j) (hi : -(n:ℤ) = i) (x : X.X n) :
    (ofChain X).reindex h (ofChainPut X hi x) = ofChainPut X (hi.trans h) x := by
  subst j; rfl

variable {f g : X ⟶ Y} (H : _root_.Homotopy f g)

def ofChainHomotopyS (i : ℤ) : (ofChain X).E i →+ (ofChain Y).E (i-1) :=
  ofChainAt X fun {n} h =>
    (ofChainPut Y (by omega)).toAddMonoidHom.comp (H.hom n (n+1)).hom

lemma ofChainHomotopyS_put (hi : -(n:ℤ) = i) (x : X.X n) :
    ofChainHomotopyS H i (ofChainPut X hi x) = ofChainPut Y (by omega) (H.hom n (n+1) x) :=
  ofChainAt_put ..

def ofChainHomotopy : Homotopy (ofChainMap f) (ofChainMap g) where
  s := ofChainHomotopyS H
  s_d {p q} h c := by
    rcases neg_nat_or_pos p with ⟨m,rfl⟩|hp
    · obtain ⟨x,rfl⟩ := (ofChainPut X rfl).surjective c
      rw [ofChainMap_put, ofChainMap_put, ofChainHomotopyS_put, ofChain_d_put,
        ← map_sub, reindex_ofChainPut, ← map_sub, H.comm,
        _root_.Homotopy.prevD_chainComplex, AddCommGrpCat.hom_add_apply,
        AddCommGrpCat.hom_add_apply, ConcreteCategory.comp_apply, add_sub_cancel_right, add_sub_cancel_right]
      cases m with
      | zero =>
        have := ofChain_isLE X q (by omega)
        rw [Subsingleton.elim ((ofChain X).d _ _) 0, _root_.Homotopy.dNext_zero_chainComplex,
          AddCommGrpCat.zero_apply, map_zero, map_zero]
      | succ m =>
        rw [ofChain_d_put, ofChainHomotopyS_put, _root_.Homotopy.dNext_succ_chainComplex]
        rfl
    · have := ofChain_isLE X p hp
      rw [Subsingleton.elim c 0]; simp

lemma ofChainHomotopy_put (hi : -(n:ℤ) = i) (x : X.X n) :
    (ofChainHomotopy H).s i (ofChainPut X hi x) =
      ofChainPut Y (by omega) (H.hom n (n+1) x) :=
  ofChainHomotopyS_put H hi x

end OAI.NumberTheory.Transcendence.Cx

namespace OAI.NumberTheory.Transcendence.SC
open Cx Simplicial AlgebraicTopology DoldKan

section PNat

variable {C : Type*} [Category* C] [Preadditive C]
  {X Y : SimplicialObject C}

set_option backward.isDefEq.respectTransparency false in
lemma homotopyP_nat (f : X ⟶ Y) (q n : ℕ) :
    f.app (Opposite.op ⦋n⦌) ≫ (homotopyPToId Y q).hom n (n+1) =
      (homotopyPToId X q).hom n (n+1) ≫ f.app (Opposite.op ⦋n+1⦌) := by
  induction q with
  | zero => simp [homotopyPToId]
  | succ q ih =>
    simp only [homotopyPToId, Homotopy.trans_hom, Homotopy.ofEq_hom, Homotopy.add_hom,
      Homotopy.compLeft_hom, Pi.zero_apply, zero_add, add_zero,
      homotopyHσToZero, Homotopy.nullHomotopy'_hom, ComplexShape.down_Rel, ↓reduceDIte]
    rw [Preadditive.comp_add, Preadditive.add_comp, ih, ← Category.assoc,
      P_f_naturality, Category.assoc, hσ'_naturality, Category.assoc]

end PNat

section Normal

variable (X : SimplicialObject AddCommGrpCat.{u})
  {n : ℕ} {i : ℤ}

@[expose]
def normalAt : X _⦋n⦌ →+ X _⦋n⦌ :=
  ((PInfty (X := X)).f n).hom

/-- Normalization operator. -/
def normal : simpCx X ⟶ₖ simpCx X :=
  ofChainMap (X := alt X) PInfty

lemma normal_place (hi : -(n:ℤ) = i) (x : X _⦋n⦌) :
    (normal X).f _ (place X hi x) = place X hi (normalAt X x) :=
  ofChainMap_put (X := alt X) PInfty hi x

@[simp]
lemma normal_zero (x : (simpCx X).E 0) : (normal X).f 0 x = x := by
  obtain ⟨x,rfl⟩ := (place X (n := 0) (by decide)).surjective x
  rw [normal_place]
  rfl

lemma normal_idem : (normal X).comp (normal X) = normal X := by
  rw [normal, ← ofChainMap_comp]
  exact congrArg (ofChainMap (X := alt X)) PInfty_idem

/-- Natural homotopy to the identity. -/
def normalHomotopy : Cx.Homotopy (normal X) (Hom.id _) :=
  (ofChainHomotopy (X := alt X) (homotopyPInftyToId X)).trans (.ofEq ofChainMap_id)

@[simp] lemma normal_H (i : ℤ) : (normal X).H i = AddMonoidHom.id _ := by
  rw [(normalHomotopy X).H_eq, Hom.id_H]

lemma normalHomotopy_place (hi : -(n:ℤ) = i) (x : X _⦋n⦌) :
    (normalHomotopy X).s i (place X hi x) =
      place X (by omega) ((homotopyPInftyToId X).hom n (n+1) x) := by
  rw [normalHomotopy, Cx.Homotopy.trans_s, Cx.Homotopy.ofEq_s, add_zero]
  exact ofChainHomotopy_put (X := alt X) (homotopyPInftyToId X) hi x

variable {X} {Y : SimplicialObject AddCommGrpCat.{u}}

lemma normal_nat (f : X ⟶ Y) :
    (normal Y).comp (simpMap f) = (simpMap f).comp (normal X) := by
  simp only [normal, simpMap, ← ofChainMap_comp]
  exact congrArg (ofChainMap (X := alt X) (Y := alt Y)) ((natTransPInfty _).naturality f)

lemma normalHomotopy_nat (f : X ⟶ Y) (x : (simpCx X).E i) :
    (normalHomotopy Y).s i ((simpMap f).f _ x) =
      (simpMap f).f _ ((normalHomotopy X).s i x) := by
  rcases neg_nat_or_pos i with ⟨m,rfl⟩|hi
  · obtain ⟨x,rfl⟩ := (place X rfl).surjective x
    rw [simpMap_place, normalHomotopy_place, normalHomotopy_place, simpMap_place]
    exact congrArg _ (ConcreteCategory.congr_hom (homotopyP_nat f (m+1+1) m) x)
  · have := simpCx_isLE X i hi; rw [Subsingleton.elim x 0]; simp

variable (X)

section

variable (R : Type*) [Ring R] [SAScalar X R]

@[expose]
def simpSmul (r : R) : X ⟶ X where
  app _ := AddCommGrpCat.ofHom {
    toFun := (r • ·)
    map_zero' := smul_zero r
    map_add' := smul_add r }
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun x =>
    (SAScalar.map_smul f r x).symm

lemma simpSmul_apply (r : R) (x : (simpCx X).E i) :
    (simpMap (simpSmul X R r)).f i x = r • x := by
  rcases neg_nat_or_pos i with ⟨m,rfl⟩|hi
  · obtain ⟨x,rfl⟩ := (place X rfl).surjective x
    rw [simpMap_place, ← place_smul]
    rfl
  · exact (simpCx_isLE X i hi).allEq _ _

lemma normal_linear : (normal X).Linear R := by
  intro j r x
  rw [← simpSmul_apply, ← simpSmul_apply]
  exact congrArg (fun p => p.f j x) (normal_nat (simpSmul X R r))

lemma normalHomotopy_linear : (normalHomotopy X).Linear R := by
  intro j r x
  rw [← simpSmul_apply, ← simpSmul_apply, normalHomotopy_nat]

end

@[simp]
lemma normalAt_σ (k : Fin (n+1)) (x : X _⦋n⦌) :
    normalAt X (X.σ k x) = 0 :=
  ConcreteCategory.congr_hom (σ_comp_PInfty X k) x

lemma normalAt_degenerate {d : SimplexCategory} (θ : ⦋n⦌ ⟶ d) (h : ¬Mono θ)
    (x : X.obj (Opposite.op d)) :
    normalAt X (X.map θ.op x) = 0 :=
  ConcreteCategory.congr_hom (degeneracy_comp_PInfty X n θ h) x

@[expose]
def IsMoore : ∀ {n : ℕ}, X _⦋n⦌ → Prop
  | 0, _ => True
  | _+1, x => ∀ k, X.δ (Fin.succ k) x = 0

@[expose]
def IsSphere : ∀ {n : ℕ}, X _⦋n⦌ → Prop
  | 0, _ => True
  | _+1, x => ∀ k, X.δ k x = 0

lemma moore_normalAt (x : X _⦋n⦌) : IsMoore X (normalAt X x) := by
  cases n with
  | zero => trivial
  | succ n =>
    exact fun k => ConcreteCategory.congr_hom
      (HigherFacesVanish.of_P (X := X) (n+1) n k (by omega)) x

variable {X} {x : X _⦋n⦌}

lemma IsMoore.fixed (h : IsMoore X x) : normalAt X x = x := by
  cases n with
  | zero => rfl
  | succ n =>
    let M : AddSubgroup (X _⦋n+1⦌) := {
      carrier := { z | IsMoore X z }
      zero_mem' := fun _ => map_zero _
      add_mem' := fun ha hb k => by rw [map_add, ha k, hb k, add_zero]
      neg_mem' := fun ha k => by rw [map_neg, ha k, neg_zero] }
    let f : AddCommGrpCat.of M ⟶ X _⦋n+1⦌ := AddCommGrpCat.ofHom M.subtype
    have hf : HigherFacesVanish (n+1) f :=
      fun k _ => ConcreteCategory.hom_ext _ _ fun z => z.2 k
    exact ConcreteCategory.congr_hom hf.comp_P_eq_self ⟨x, h⟩

lemma IsSphere.moore (h : IsSphere X x) : IsMoore X x := by
  cases n with
  | zero => trivial
  | succ => exact fun _ => h _

lemma IsMoore.boundary_eq {z : X _⦋n+1⦌} (h : IsMoore X z) :
    boundary X z = X.δ 0 z := by
  rw [boundary_apply, Fin.sum_univ_succ]
  unfold IsMoore at h
  simp [h]

lemma cycle_place_iff (hi : -((n+1:ℕ):ℤ) = i) (z : X _⦋n+1⦌) :
    (simpCx X).Cycle (place X hi z) ↔ boundary X z = 0 := by
  rw [Cx.Cycle, d_place, EmbeddingLike.map_eq_zero_iff]

lemma IsSphere.cycle (h : IsSphere X x) (hi : -(n:ℤ) = i) :
    (simpCx X).Cycle (place X hi x) := by
  cases n with
  | zero => exact (simpCx_isLE X _ (by omega)).allEq _ _
  | succ => rw [cycle_place_iff, h.moore.boundary_eq]; exact h 0

lemma IsMoore.sphere (h : IsMoore X x) (hi : -(n:ℤ) = i) (hz : (simpCx X).Cycle (place X hi x)) :
    IsSphere X x := by
  cases n with
  | zero => trivial
  | succ =>
    rw [cycle_place_iff, h.boundary_eq] at hz
    exact Fin.cases hz h

variable (X)

lemma sphere_surjective (hi : -(n:ℤ) = i) (z : (simpCx X).H i) :
    ∃ y : X _⦋n⦌, IsSphere X y ∧ (simpCx X).cl (place X hi y) = z := by
  obtain ⟨c,hc,rfl⟩ := cl_surj z
  obtain ⟨y,rfl⟩ := (place X hi).surjective c
  refine ⟨normalAt X y, (moore_normalAt X y).sphere hi ?_, ?_⟩
  · rw [← normal_place]; exact hc.map _
  · rw [← normal_place, ← Hom.H_cl _ hc, normal_H]
    rfl

lemma moore_bdry_iff (hi : -(n:ℤ) = i) (z : X _⦋n⦌) (hz : IsMoore X z) :
    (simpCx X).Bdry (place X hi z) ↔
      ∃ y : X _⦋n+1⦌, IsMoore X y ∧ X.δ 0 y = z := by
  rw [bdry_iff (i := -((n+1:ℕ):ℤ)) (by omega)]
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨w,rfl⟩ := (place X rfl).surjective c
    refine ⟨normalAt X w, moore_normalAt X w, (place X hi).injective ?_⟩
    have eq := congrArg ((normal X).f i) h
    rwa [← Hom.comm, normal_place, normal_place, hz.fixed, d_place,
      (moore_normalAt X w).boundary_eq] at eq
  · rintro ⟨y,hy,rfl⟩
    exact ⟨place X rfl y, by rw [d_place, hy.boundary_eq]⟩

end Normal

section SSet

variable {S T : SSet} {A : Type*} [AddCommGroup A] {n : ℕ} {i : ℤ}

@[simp]
lemma σ_atom (k : Fin (n+1)) (x : S _⦋n⦌) (a : A) :
    (free A S).σ k (atom S x a) = atom S (S.σ k x) a :=
  map_atom _ _ _ _

lemma normal_σ (hi : -((n+1:ℕ):ℤ) = i) (k : Fin (n+1)) (x : S _⦋n⦌) (a : A) :
    (normal (free A S)).f i (single S hi (S.σ k x) a) = 0 := by
  rw [← place_atom, ← σ_atom, normal_place, normalAt_σ, map_zero]

lemma normal_degenerate (hi : -(n:ℤ) = i)
    {d : SimplexCategory} (θ : ⦋n⦌ ⟶ d) (h : ¬Mono θ)
    (x : S.obj (Opposite.op d)) (a : A) :
    (normal (free A S)).f i (single S hi (S.map θ.op x) a) = 0 := by
  rw [← place_atom, ← map_atom, normal_place, normalAt_degenerate _ _ h, map_zero]

lemma normal_chainMap (f : S ⟶ T) :
    (normal (free A T)).comp (chainMap A f) =
      (chainMap A f).comp (normal (free A S)) :=
  normal_nat (freeMap A f)

lemma normalHomotopy_chainMap (f : S ⟶ T) (x : (chain A S).E i) :
    (normalHomotopy _).s i ((chainMap A f).f _ x) =
      (chainMap A f).f _ ((normalHomotopy _).s i x) :=
  normalHomotopy_nat (freeMap A f) x

end SSet

section Coeff

variable (S : SSet) {A B : Type u} [AddCommGroup A] [AddCommGroup B]

def freeCoeff (f : A →+ B) : free A S ⟶ free B S where
  app k := AddCommGrpCat.ofHom (atomDesc S fun x => (atom S x).comp f)
  naturality k l g := ConcreteCategory.hom_ext _ _ fun c => by
    change atomDesc S _ ((free A S).map g c) = (free B S).map g (atomDesc S _ c)
    induction c using free_induction with
    | zero => simp
    | add _ _ h h' => simp [h,h']
    | atom => simp

@[simp]
lemma freeCoeff_atom (f : A →+ B) {k} (x : S.obj k) (a : A) :
    (freeCoeff S f).app k (atom S x a) = atom S x (f a) :=
  atomDesc_atom S (fun y => (atom S y).comp f) x a

lemma chainCoeff_eq (f : A →+ B) :
    chainCoeff S f = simpMap (freeCoeff S f) :=
  chain_ext fun n x a => by
    rw [chainCoeff_single, ← place_atom S _ x a, simpMap_place, freeCoeff_atom, place_atom]

lemma normal_chainCoeff (f : A →+ B) :
    (normal (free B S)).comp (chainCoeff S f) =
      (chainCoeff S f).comp (normal (free A S)) := by
  rw [chainCoeff_eq, normal_nat]

lemma normalHomotopy_chainCoeff (f : A →+ B) {i} (x : (chain A S).E i) :
    (normalHomotopy _).s i ((chainCoeff S f).f _ x) =
      (chainCoeff S f).f _ ((normalHomotopy _).s i x) := by
  rw [chainCoeff_eq, normalHomotopy_nat]

end Coeff

section Degenerate

variable {X : SimplicialObject AddCommGrpCat} {n : ℕ}

/-- A chain in the kernel of the normalization projection is a sum of degeneracies. -/
lemma degenerate_induction {p : X _⦋n+1⦌ → Prop} {x : X _⦋n+1⦌}
    (h : normalAt X x = 0)
    (zero : p 0) (add : ∀ a b, p a → p b → p (a+b))
    (degen : ∀ k y, p (X.σ k y)) : p x := by
  let evalX : (X _⦋n+1⦌ ⟶ X _⦋n+1⦌) →+ X _⦋n+1⦌ := {
    toFun := fun f => f x
    map_zero' := rfl
    map_add' := fun _ _ => rfl }
  have : normalAt X x + evalX ((QInfty (X := X)).f _) = x :=
    ConcreteCategory.congr_hom (PInfty_f_add_QInfty_f (n+1)) x
  rw [h, zero_add, QInfty_f, decomposition_Q] at this
  erw [map_sum evalX] at this
  rw [← this]
  exact Finset.sum_induction _ _ add zero fun i _ => degen _ _

lemma fixed_cochain {V : Type*} [AddCommGroup V] {i : ℤ}
    (g : (simpCx X).E i →+ V)
    (h : ∀ n (hi : -((n+1:ℕ):ℤ) = i) k y, g (place X hi (X.σ k y)) = 0)
    (c : (simpCx X).E i) :
    g ((normal X).f i c) = g c := by
  rcases neg_nat_or_pos i with ⟨m,rfl⟩|hi
  · cases m with
    | zero => exact congrArg g (normal_zero X c)
    | succ m =>
      obtain ⟨x,rfl⟩ := (place X rfl).surjective c
      rw [normal_place, ← sub_eq_zero, ← map_sub, ← map_sub]
      refine degenerate_induction (p := fun y => g (place X rfl y) = 0)
        ?_ (by simp only [map_zero])
        (by simp +contextual only [map_add, add_zero, implies_true]) (h m rfl)
      rw [map_sub, (moore_normalAt X x).fixed, sub_self]
  · exact congrArg g ((simpCx_isLE X i hi).allEq ..)

lemma fixed_chain_cochain {V : Type*} [AddCommGroup V] {S : SSet} {A : Type*} [AddCommGroup A]
    {i : ℤ} (g : (chain A S).E i →+ V)
    (h : ∀ n (hi : -((n+1:ℕ):ℤ) = i) k y a, g (single S hi (S.σ k y) a) = 0)
    (c : (chain A S).E i) : g ((normal _).f i c) = g c := by
  apply fixed_cochain
  intro m hi k y
  induction y using free_induction with
  | zero => simp
  | add _ _ h h' => simp [h,h']
  | atom => rw [σ_atom, place_atom, h]

end Degenerate

end OAI.NumberTheory.Transcendence.SC
