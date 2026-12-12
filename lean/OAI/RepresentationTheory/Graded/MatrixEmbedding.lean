import OAI.RepresentationTheory.EquivariantMatrices
import OAI.RepresentationTheory.Graded.BalancedContraction
import OAI.RepresentationTheory.Graded.EntryTests

/-!
An embedding with full equivariant image lifts coefficient maps and pairings to the underlying
complexes and identifies their cohomology.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.BigradedDG

variable {A A' B B' C C' : Cochain} {U U' V V' W W' : Cochain}
    {L M N L' M' N' : Type}

structure MatrixEmbedding (L M : Type) (A U : Cochain) where
  entry (s : L) (t : M) : A ⟶ U
  ext_entry {a b} : (∀ s t, chainMap (entry s t) a = chainMap (entry s t) b) → a = b

namespace MatrixEmbedding

def matrix (p : MatrixEmbedding L M A U) : A →ₗ[ℂ] Matrix L M U where
  toFun a := Matrix.of fun s t => chainMap (p.entry s t) a
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem injective (p : MatrixEmbedding L M A U) : Function.Injective p.matrix :=
  fun _ _ e => p.ext_entry (fun s t => congrArg (fun M => M s t) e)

theorem chainCompatible [Fintype L] [Fintype M] (p : MatrixEmbedding L M A U) :
    ChainCompatible A.cx (Entry.cx L M U.cx) p.matrix :=
  Entry.chainCompatible_iff.mpr fun s t => chainCompatible_map (p.entry s t)

def reindex (p : MatrixEmbedding L M A U) (i : L' ≃ L) (j : M' ≃ M) :
    MatrixEmbedding L' M' A U where
  entry s t := p.entry (i s) (j t)
  ext_entry h := p.ext_entry (fun s t => by simpa using h (i.symm s) (j.symm t))

def single (U : Cochain) : MatrixEmbedding Unit Unit U U :=
  ⟨fun _ _ => 𝟙 _, fun h => h () ()⟩

def tensor (p : MatrixEmbedding L M A U) (q : MatrixEmbedding L' M' B V) :
    MatrixEmbedding (L × L') (M × M') (A ⊗ B) (U ⊗ V) where
  entry s t := p.entry s.1 t.1 ⊗ₘ q.entry s.2 t.2
  ext_entry {a b} h := by
    change A ⊗[ℂ] B at a b
    have mid (s : L') (t : M') (l : Module.Dual ℂ V) :
        contractRight (l ∘ₗ chainMap (q.entry s t)) a = contractRight (l ∘ₗ chainMap (q.entry s t)) b := by
      apply p.ext_entry
      intro i j
      rw [← contractRight_map, ← contractRight_map]
      exact congrArg (contractRight l) (h (i, s) (j, t))
    refine prodL_ext (fun l => q.ext_entry (fun s t => dual_ext (fun k => ?_)))
    change (k ∘ₗ chainMap (q.entry s t)) (contractLeft l a) = (k ∘ₗ chainMap (q.entry s t))
      (contractLeft l b)
    rw [← contractions_commute, ← contractions_commute, mid]

theorem tensor_matrix (p : MatrixEmbedding L M A U) (q : MatrixEmbedding L' M' B V) (a : A) (b : B)
    (s t) :
    (p.tensor q).matrix (a ⊗ₜ[ℂ] b) s t =
      p.matrix a s.1 t.1 ⊗ₜ[ℂ] q.matrix b s.2 t.2 :=
  TensorProduct.map_tmul (chainMap (p.entry _ _)) (chainMap (q.entry _ _)) a b

def Intertwines (p : MatrixEmbedding L M A U) (q : MatrixEmbedding L M B V)
    (f : A ⟶ B) (g : U ⟶ V) : Prop :=
  ∀ s t, f ≫ q.entry s t = p.entry s t ≫ g

def IntertwinesAlong (p : MatrixEmbedding L M A U) (q : MatrixEmbedding L' M' B V)
    (f : A ⟶ B) (g : U ⟶ V) (i : L ≃ L') (j : M ≃ M') : Prop :=
  p.Intertwines (q.reindex i j) f g

theorem intertwines_iff (p : MatrixEmbedding L M A U) (q : MatrixEmbedding L M B V)
    (f : A ⟶ B) (g : U ⟶ V) :
    p.Intertwines q f g ↔
      ∀ a, q.matrix (chainMap f a) = Entry.map (chainMap g) (p.matrix a) :=
  ⟨fun h a => Matrix.ext (fun s t => congrArg (fun l => chainMap l a) (h s t)),
   fun h s t => CochainMap.eq_of_apply_eq (fun a => congrArg (fun M => M s t) (h a))⟩

namespace Intertwines
variable {p : MatrixEmbedding L M A U} {q : MatrixEmbedding L M B V} {f f' : A ⟶ B} {g g' : U ⟶ V}
    (h : p.Intertwines q f g)
include h

theorem matrix_eq (a : A) : q.matrix (chainMap f a) = Entry.map (chainMap g) (p.matrix a) :=
  (intertwines_iff ..).mp h a

theorem congr (k : p.Intertwines q f' g') (e : g = g') : f = f' :=
  CochainMap.eq_of_apply_eq fun a => q.injective ((h.matrix_eq a).trans (e ▸ (k.matrix_eq a).symm))

theorem eq_on_entries (k : p.Intertwines q f' g') (e : f = f') (a : A) :
    Entry.map (chainMap g) (p.matrix a) = Entry.map (chainMap g') (p.matrix a) :=
  (h.matrix_eq a).symm.trans (e ▸ k.matrix_eq a)

theorem intertwinesAlong : p.IntertwinesAlong q f g (Equiv.refl _) (Equiv.refl _) := h

end Intertwines

namespace IntertwinesAlong

theorem id (p : MatrixEmbedding L M A U) :
    p.IntertwinesAlong p (𝟙 _) (𝟙 _) (Equiv.refl _) (Equiv.refl _) :=
  fun _ _ => rfl

variable {p : MatrixEmbedding L M A U} {q : MatrixEmbedding L' M' B V}
    {f f' : A ⟶ B} {g g' : U ⟶ V}
    {i i' : L ≃ L'} {j j' : M ≃ M'}
    (h : p.IntertwinesAlong q f g i j)
include h

theorem intertwines : p.Intertwines (q.reindex i j) f g := h

theorem comp {L'' M'' : Type} {r : MatrixEmbedding L'' M'' C W}
    {l : B ⟶ C} {m : V ⟶ W} {s : L' ≃ L''} {t : M' ≃ M''}
    (k : q.IntertwinesAlong r l m s t) :
    p.IntertwinesAlong r (f ≫ l) (g ≫ m) (i.trans s) (j.trans t) := by
  intro a b
  rw [Category.assoc]
  exact Eq.trans (congrArg (f ≫ ·) (k (i a) (j b)))
    (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ m) (h a b))).trans (Category.assoc ..))

theorem tensor {J K J' K' : Type} {r : MatrixEmbedding J K A' U'} {t : MatrixEmbedding J' K' B' V'}
    {l : A' ⟶ B'} {m : U' ⟶ V'} {u : J ≃ J'} {v : K ≃ K'}
    (k : r.IntertwinesAlong t l m u v) :
    (p.tensor r).IntertwinesAlong (q.tensor t) (f ⊗ₘ l) (g ⊗ₘ m)
      (i.prodCongr u) (j.prodCongr v) := by
  intro a b
  change (f ⊗ₘ l) ≫ ((q.reindex i j).entry a.1 b.1 ⊗ₘ (t.reindex u v).entry a.2 b.2) =
    (p.entry a.1 b.1 ⊗ₘ r.entry a.2 b.2) ≫ _
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h _ _, k _ _]

theorem determines_maps (k : p.IntertwinesAlong q f' g' i' j') (ei : i = i') (ej : j = j') :
    (g = g' → f = f') ∧
      (f = f' → ∀ a, Entry.map (chainMap g) (p.matrix a) = Entry.map (chainMap g')
          (p.matrix a)) := by
  subst i' j'
  exact ⟨h.intertwines.congr k, h.intertwines.eq_on_entries k⟩

end IntertwinesAlong

theorem swap (p : MatrixEmbedding L M A U) (q : MatrixEmbedding L' M' B V) :
    (p.tensor q).IntertwinesAlong (q.tensor p) (β_ _ _).hom (β_ _ _).hom
      (Equiv.prodComm ..) (Equiv.prodComm ..) :=
  fun a b => (BraidedCategory.braiding_naturality
    (p.entry a.1 b.1) (q.entry a.2 b.2)).symm

theorem assoc (p : MatrixEmbedding L M A U) (q : MatrixEmbedding L' M' B V)
    (r : MatrixEmbedding N N' C W) :
    ((p.tensor q).tensor r).IntertwinesAlong (p.tensor (q.tensor r))
      (α_ _ _ _).hom (α_ _ _ _).hom
      (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) :=
  fun a b => (associator_naturality (p.entry a.1.1 b.1.1)
    (q.entry a.1.2 b.1.2) (r.entry a.2 b.2)).symm

theorem leftUnitorInv (p : MatrixEmbedding L M A U) :
    p.IntertwinesAlong ((single (𝟙_ Cochain)).tensor p)
      (λ_ _).inv (λ_ _).inv
      (Equiv.punitProd _).symm (Equiv.punitProd _).symm :=
  fun a b => (leftUnitor_inv_naturality (p.entry a b)).symm

/-- Pairing, read via coefficient pairing. -/
def RespectsPairing [Fintype M] (p : MatrixEmbedding L M A U) (q : MatrixEmbedding M N B V)
    (r : MatrixEmbedding L N C W)
    (f : Pairing A B C) (g : U →ₗ[ℂ] V →ₗ[ℂ] W) : Prop :=
  ∀ a b, r.matrix (f.e a b) = Entry.pair g (p.matrix a) (q.matrix b)

namespace RespectsPairing
variable [Fintype M] {p : MatrixEmbedding L M A U} {q : MatrixEmbedding M N B V}
  {r : MatrixEmbedding L N C W}
    {f : Pairing A B C} {g : U →ₗ[ℂ] V →ₗ[ℂ] W}
    (h : p.RespectsPairing q r f g)
include h

theorem reindex [Fintype M'] (i : L' ≃ L) (j : M' ≃ M) (k : N' ≃ N) :
    (p.reindex i j).RespectsPairing (q.reindex j k) (r.reindex i k) f g := by
  intro a b
  ext l n
  change r.matrix (f.e a b) (i l) (k n) = _
  rw [h, Entry.pair_apply, ← j.sum_comp]
  rfl

variable {p' : MatrixEmbedding L M A' U'} {q' : MatrixEmbedding M N B' V'}
  {r' : MatrixEmbedding L N C' W'}
    {f' : Pairing A' B' C'} {g' : U' →ₗ[ℂ] V' →ₗ[ℂ] W'}
    {x : A ⟶ A'} {y : B ⟶ B'} {z : C ⟶ C'}
    {u : U ⟶ U'} {v : V ⟶ V'} {w : W ⟶ W'}

/-- Read intertwining of operations backwards from coefficients. -/
theorem square (k : p'.RespectsPairing q' r' f' g') (p₁ : p.Intertwines p' x u)
    (p₂ : q.Intertwines q' y v) (p₃ : r.Intertwines r' z w)
    (he : ∀ a b, chainMap w (g a b) = g' (chainMap u a) (chainMap v b)) (a b) :
    chainMap z (f.e a b) = f'.e (chainMap x a) (chainMap y b) := by
  apply r'.injective
  rw [p₃.matrix_eq, h, k, p₁.matrix_eq, p₂.matrix_eq]
  ext
  simp [Entry.pair_apply, he]

end RespectsPairing

theorem matrix_grade (p : MatrixEmbedding L M A U) {i : Degree} {a : A} (ha : a ∈ A.G i)
    (s t) : p.matrix a s t ∈ U.cx.component i :=
  (chainCompatible_map (p.entry s t)).grade ha

theorem tensor_product (p : MatrixEmbedding L M A U) (q : MatrixEmbedding L' M' B V) (a : A) (b : B)
    (s t) :
    (p.tensor q).matrix ((product A B).e a b) s t =
      p.matrix a s.1 t.1 ⊗ₜ[ℂ] q.matrix b s.2 t.2 :=
  tensor_matrix p q a b s t

set_option backward.isDefEq.respectTransparency false in
theorem RespectsPairing.tensor [Fintype M] [Fintype M']
    {p : MatrixEmbedding L M A U} {q : MatrixEmbedding M N B V} {r : MatrixEmbedding L N C W}
    {p' : MatrixEmbedding L' M' A' U'} {q' : MatrixEmbedding M' N' B' V'}
      {r' : MatrixEmbedding L' N' C' W'}
    {f : Pairing A B C} {g : U →ₗ[ℂ] V →ₗ[ℂ] W}
    {f' : Pairing A' B' C'} {g' : U' →ₗ[ℂ] V' →ₗ[ℂ] W'}
    (h : p.RespectsPairing q r f g) (k : p'.RespectsPairing q' r' f' g') :
    (p.tensor p').RespectsPairing (q.tensor q') (r.tensor r') (Tensor.pair f f')
      (tensorPair U'.cx.toGrading V.cx.toGrading g g') := by
  intro a b
  induction a using Tensor.ind with
  | ha => simp [*]
  | hp a a' i i' ha ha' =>
    induction b using Tensor.ind with
    | ha => simp [*]
    | hp b b' j j' hb hb' =>
      erw [Tensor.pair_eq _ _ ha' hb, map_smul]
      ext s t
      rw [Matrix.smul_apply, tensor_product, h, k]
      simp only [Entry.pair_apply, Fintype.sum_prod_type, tensor_product]

      erw [TensorProduct.sum_tmul, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      erw [TensorProduct.tmul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      erw [tensor_left _ _ (p'.matrix_grade ha' _ _), scale_signElement (q.matrix_grade hb _ _),
          map_smul,
        TensorProduct.smul_tmul']

end MatrixEmbedding

end MatrixKernel

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic
open scoped Classical TensorProduct

namespace MatrixKernel

open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.BigradedDG

attribute [local irreducible] MatrixModule.hom

variable {G H : Type} [Group G] [Group H] {O : CoordinateRing G} {P : CoordinateRing H}
    {A B C U V W : Cochain} {I : Type} {X : I → MatrixModule O} {i j k : I}

namespace MatrixEmbedding

/-- Lift linear maps to the source from entry data. -/
def leftInverse {L M : Type} (p : MatrixEmbedding L M A U) : Matrix L M U →ₗ[ℂ] A :=
  (p.matrix.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr p.injective)).choose

theorem leftInverse_matrix {L M : Type} (p : MatrixEmbedding L M A U) (a) :
    p.leftInverse (p.matrix a) = a :=
  LinearMap.congr_fun ((p.matrix.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr p.injective)).choose_spec) a

structure HasFullImage (Z S : MatrixModule O) (α : RationalRep O U)
    (p : MatrixEmbedding Z.indices S.indices A U) : Prop where
  mem (a : A) : p.matrix a ∈ S.hom Z α
  onto {M : S.mats Z U} : M ∈ S.hom Z α → ∃ a, p.matrix a = M

variable {Z S : MatrixModule O} {α : RationalRep O U} {p : MatrixEmbedding Z.indices S.indices A U}

namespace HasFullImage

def matrixEquiv (h : HasFullImage Z S α p) : A ≃ₗ[ℂ] S.hom Z α :=
  LinearEquiv.ofBijective (p.matrix.codRestrict _ h.mem)
    ⟨fun _ _ e => p.injective (congrArg Subtype.val e),
     fun M => let ⟨a, ha⟩ := h.onto M.2; ⟨a, Subtype.ext ha⟩⟩

theorem chainCompatible (h : HasFullImage Z S α p) (a : EquivariantComplex U.cx α) :
    ChainCompatible A.cx (S.cx Z a) h.matrixEquiv.toLinearMap :=
  (S.into Z a).cancel_left Subtype.val_injective p.chainCompatible

theorem matrix_leftInverse (h : HasFullImage Z S α p) {M : S.mats Z U} (hM : M ∈ S.hom Z α) :
    p.matrix (p.leftInverse M) = M := by
  obtain ⟨a, rfl⟩ := h.onto hM
  rw [leftInverse_matrix]

theorem pullback (h : HasFullImage Z S α p) (s : H →* G) (hs : IsRegular P O s)
    (surj : Function.Surjective s) :
    HasFullImage (Z.restrictAlong s hs) (S.restrictAlong s hs) (α.along s hs) p where
  mem a := (pullback_mem_iff s hs surj).mpr (h.mem a)
  onto hm := h.onto ((pullback_mem_iff s hs surj).mp hm)

theorem reindex (h : HasFullImage Z S α p) {Z' S' : MatrixModule O}
    (i : Z'.indices ≃ Z.indices) (j : S'.indices ≃ S.indices)
    (hi : ∀ g s t, Z.m g (i s) (i t) = Z'.m g s t)
    (hj : ∀ g s t, S.m g (j s) (j t) = S'.m g s t) :
    HasFullImage Z' S' α (p.reindex i j) := by
  let shift := fun M : S.mats Z U => Matrix.of (fun s t => M (i s) (j t))

  have inj : Function.Injective shift := by
    intro M N e
    ext s t
    simpa [shift] using congrArg (fun M => M (i.symm s) (j.symm t)) e
  have mem (M) : shift M ∈ S'.hom Z' α ↔ M ∈ S.hom Z α := by
    rw [S'.mem_hom, S.mem_hom]
    refine forall_congr' fun g => ?_
    refine Iff.trans ?_ inj.eq_iff
    apply iff_of_eq
    congr 1
    · ext s t
      unfold shift
      rw [Entry.right_apply, Matrix.of_apply, Entry.right_apply, ← j.sum_comp]
      simp [hj]
    · ext s t
      unfold shift
      rw [Entry.left_apply, Matrix.of_apply, Entry.left_apply, ← i.sum_comp]
      simp [hi]
  refine ⟨fun a => (mem _).mpr (h.mem a), fun {M} hM => ?_⟩
  have e : shift (Matrix.of (fun s t => M (i.symm s) (j.symm t))) = M :=
    Matrix.ext (by simp [shift])
  obtain ⟨a, ha⟩ := h.onto ((mem _).mp (e ▸ hM))
  exact ⟨a, (congrArg shift ha).trans e⟩

end HasFullImage

def ofInjective {L M : Type} [Fintype L] [Fintype M]
    (F : A →ₗ[ℂ] Matrix L M U) (h : ChainCompatible A.cx (Entry.cx _ _ U.cx) F)
    (inj : Function.Injective F) : MatrixEmbedding L M A U where
  entry s t := ((Entry.entry _ s t).comp h).map
  ext_entry h := inj (Matrix.ext h)

abbrev equivariantComplex (Z S : MatrixModule O) (U : Cochain) {α : RationalRep O U}
    (a : EquivariantComplex U.cx α) :
    Cochain :=
  .bundle (S.cx Z a)

def canonicalEmbedding (Z S : MatrixModule O) (U : Cochain) {α : RationalRep O U}
    (a : EquivariantComplex U.cx α) :
    MatrixEmbedding Z.indices S.indices (equivariantComplex Z S U a) U :=
  ofInjective _ (S.into Z a) Subtype.val_injective

theorem hasFullImage (Z S : MatrixModule O) (U : Cochain) {α : RationalRep O U}
    (a : EquivariantComplex U.cx α) :
    HasFullImage Z S α (canonicalEmbedding Z S U a) where
  mem x := x.2
  onto h := ⟨⟨_, h⟩, rfl⟩

namespace HasFullImage

theorem exists_intertwiner {q : MatrixEmbedding Z.indices S.indices B V} (g : U ⟶ V)
    (falls : ∀ a, Entry.map (chainMap g) (p.matrix a) ∈ q.matrix.range) :
    ∃ f, p.Intertwines q f g := by
  let f := q.leftInverse ∘ₗ Entry.map (chainMap g) ∘ₗ p.matrix
  have e (a) : q.matrix (f a) = Entry.map (chainMap g) (p.matrix a) := by
    obtain ⟨b, hb⟩ := falls a
    change q.matrix (q.leftInverse (Entry.map (chainMap g) (p.matrix a))) = _
    rw [← hb, leftInverse_matrix]
  have l : ChainCompatible A.cx B.cx f :=
    q.chainCompatible.cancel_left q.injective ((show q.matrix ∘ₗ f = Entry.map (chainMap g) ∘ₗ p.matrix
      from LinearMap.ext e) ▸
      (Entry.chainCompatible_map (chainCompatible_map g)).comp p.chainCompatible)
  exact ⟨l.map, (intertwines_iff ..).mpr e⟩

theorem exists_intertwiner_of_equivariance (h : HasFullImage Z S α p) {β : RationalRep P V}
    (s : H →* G) (hs : IsRegular P O s)
    {q : MatrixEmbedding Z.indices S.indices B V} (k : HasFullImage (Z.restrictAlong s hs)
        (S.restrictAlong s hs) β q)
    (g : U ⟶ V) (hg : Graded.IntertwinesAlong s α β (chainMap g)) :
    ∃ f, p.Intertwines q f g := by
  apply exists_intertwiner
  intro a
  have t : (α.along s hs).Intertwines β (chainMap g) := hg
  exact k.onto ((S.restrictAlong s hs).map_mem _ t _ (pullback_mem s hs (h.mem a)))

theorem exists_intertwiner_of_actionMap (h : HasFullImage Z S α p) {β : RationalRep O V}
    {q : MatrixEmbedding Z.indices S.indices B V}
    (k : HasFullImage Z S β q) (g : U ⟶ V) (hg : α.Intertwines β (chainMap g)) :
    ∃ f, p.Intertwines q f g :=
  h.exists_intertwiner_of_equivariance (MonoidHom.id _) IsRegular.id k g hg

variable {T : MatrixModule O} {β : RationalRep O V} {γ : RationalRep O W}

theorem exists_pairing
    {p : MatrixEmbedding Z.indices T.indices A U} (h : HasFullImage Z T α p)
    {q : MatrixEmbedding T.indices S.indices B V} (k : HasFullImage T S β q)
    {r : MatrixEmbedding Z.indices S.indices C W} (w : HasFullImage Z S γ r)
    (g : U →ₗ[ℂ] V →ₗ[ℂ] W)
    (e : MatrixModule.EquiPair α β γ g) (hg : IsChainPairing U.cx V.cx W.cx g) :
    ∃ f, p.RespectsPairing q r f g := by
  let m := (Entry.pair g).compl₁₂ p.matrix q.matrix
  let f := m.compr₂ r.leftInverse

  have eq (a b) : r.matrix (f a b) = Entry.pair g (p.matrix a) (q.matrix b) :=
    w.matrix_leftInverse (S.pair_mem T Z e _ (h.mem a) _ (k.mem b))
  have hf : IsChainPairing A.cx B.cx C.cx f := by
    rw [pair_iff]
    apply r.chainCompatible.cancel_left r.injective
    have e1 : r.matrix ∘ₗ TensorProduct.lift f =
        TensorProduct.lift (Entry.pair g) ∘ₗ TensorProduct.map p.matrix q.matrix := by
      ext a b : 3
      simp [eq]
    rw [e1]
    exact (Entry.pair_ok hg).lift.comp (p.chainCompatible.tensor q.chainCompatible)
  exact ⟨hf.pair, eq⟩

end HasFullImage
end MatrixEmbedding

abbrev EmbeddingFamily (X : I → MatrixModule O) (M : I → I → Cochain) (U : Cochain) :=
  ∀ i j, MatrixEmbedding (X j).indices (X i).indices (M i j) U

variable {M : I → I → Cochain}

def imageFamily (p : EmbeddingFamily X M U) : MatrixFamily X U :=
  fun i j => Set.range (p i j).matrix

def matrixFamily (p : EmbeddingFamily X M U) : EntryFamily X (fun i j => M i j) U :=
  fun i j => (p i j).matrix

structure RealizesAction (p : EmbeddingFamily X M U) (l m : Side)
    (α : RationalRep (O.prod O) U) : Prop where
  hasFullImage (i j : I) :
    MatrixEmbedding.HasFullImage (pullbackSide X l j) (pullbackSide X m i) α (p i j)

theorem realizesAction_diagonal {p : EmbeddingFamily X M U} {κ : RationalRep O U}
    (h : ∀ i j, MatrixEmbedding.HasFullImage (X j) (X i) κ (p i j))
    (l : Side) : RealizesAction p l l (pullbackAction κ l) where
  hasFullImage i j := (h i j).pullback l.projection l.regular l.surjective

namespace RealizesAction
variable {p : EmbeddingFamily X M U} {l m : Side} {α : RationalRep (O.prod O) U}
    (h : RealizesAction p l m α)

def matrixEquiv (h : RealizesAction p l m α) (i j : I) :
    M i j ≃ₗ[ℂ] sideMatrices X l m α i j :=
  (h.hasFullImage i j).matrixEquiv

include h

theorem spansMatrices : SpansMatrices (imageFamily p) l m α :=
  SpansMatrices.of_all (fun i j _ ha => (h.hasFullImage i j).onto ha)

theorem matrix_equiv_symm (a : sideMatrices X l m α i j) :
    (p i j).matrix ((h.matrixEquiv i j).symm a) = a.val :=
  congrArg Subtype.val ((h.matrixEquiv i j).apply_symm_apply a)

end RealizesAction

theorem RealizesAction.ext_on_entries {p : EmbeddingFamily X M U} {α : RationalRep (O.prod O) U}
    (h : RealizesAction p .lhs .rhs α) (r : Reductive O) (x : SpansCoordinates X)
    {f g : U ⟶ V}
    (e : ∀ i j a, Entry.map (chainMap f) ((p i j).matrix a) =
      Entry.map (chainMap g) ((p i j).matrix a)) : f = g := by
  have eq : chainMap f = chainMap g :=
    (h.spansMatrices.entriesGenerate r x).ext (by rintro i j _ ⟨a, rfl⟩; exact e i j a)
  exact CochainMap.eq_of_apply_eq (LinearMap.congr_fun eq)

/-- Underlying flat modules. -/
abbrev ScalarActions (X : I → MatrixModule O) (M : I → I → Cochain) :=
  ScalarBimodule X (fun i j => M i j)

structure NaturalRealization (p : EmbeddingFamily X M U) (α : RationalRep (O.prod O) U)
    (m : ScalarActions X M) : Prop extends RealizesAction p .lhs .rhs α where
  natural : m.Natural (matrixFamily p)

def Realization.embeddingFamily {m : ScalarActions X M} {α : RationalRep (O.prod O) U}
    (e : Realization m α)
    (h : e.RespectsComplex (fun i j => (M i j).cx) U.cx) :
    EmbeddingFamily X M U :=
  fun i j => MatrixEmbedding.ofInjective _ (h i j) (e.injective i j)

theorem Realization.naturalRealization {m : ScalarActions X M} {α : RationalRep (O.prod O) U}
    (e : Realization m α)
    (h : e.RespectsComplex (fun i j => (M i j).cx) U.cx) :
    NaturalRealization (e.embeddingFamily h) α m where
  hasFullImage _ _ := ⟨e.mem, e.onto⟩
  natural := e.natural

namespace NaturalRealization
variable {p : EmbeddingFamily X M U} {α : RationalRep (O.prod O) U} {m : ScalarActions X M}
    (h : NaturalRealization p α m)

def realization (h : NaturalRealization p α m) : Realization m α where
  matrix := matrixFamily p
  natural := h.natural
  mem := (h.hasFullImage _ _).mem
  injective i j := (p i j).injective
  onto := (h.hasFullImage _ _).onto

theorem respectsComplex : h.realization.RespectsComplex (fun i j => (M i j).cx) U.cx :=
  fun i j => (p i j).chainCompatible

variable {N : I → I → Cochain} {q : EmbeddingFamily X N V}

include h

theorem lifts (r : Reductive O) (x : SpansCoordinates X)
    {f : ∀ i j, M i j ⟶ N i j}
    (hs : m.Natural (fun i j => (q i j).matrix ∘ₗ chainMap (f i j))) :
    ∃ g : U ⟶ V, ∀ i j, (p i j).Intertwines (q i j) (f i j) g := by
  obtain ⟨g, e⟩ := h.realization.exists_factorization r x hs
  have hg : ChainCompatible U.cx V.cx g := by
    rw [h.realization.chainCompatible_iff r x h.respectsComplex]
    intro i j
    rw [show Entry.map g ∘ₗ h.realization.matrix i j = (q i j).matrix ∘ₗ chainMap (f i j)
        from LinearMap.ext (e i j)]
    exact (q i j).chainCompatible.comp (chainCompatible_map (f i j))
  exact ⟨hg.map, fun i j => (MatrixEmbedding.intertwines_iff ..).mpr (fun a => (e i j a).symm)⟩

theorem intertwinesAlong (r : Reductive O) (x : SpansCoordinates X)
    {f : ∀ i j, M i j ⟶ N i j} {g : U ⟶ V}
    (e : ∀ i j, (p i j).Intertwines (q i j) (f i j) g)
    (s : H →* G × G) (hs : IsRegular P (O.prod O) s) {β : RationalRep P V}
    (hβ : ∀ i j, MatrixEmbedding.HasFullImage ((pullbackSide X .lhs j).restrictAlong s hs)
      ((pullbackSide X .rhs i).restrictAlong s hs) β (q i j)) :
    IntertwinesAlong s α β (chainMap g) := by
  intro z
  rw [h.realization.comm_iff r x]
  intro i j a
  rw [show h.realization.matrix i j = (p i j).matrix from rfl, ← (e i j).matrix_eq]
  rw [show (s z).1⁻¹ = (s z⁻¹).1 by rw [map_inv]; rfl]
  exact mem_hom.mp ((hβ i j).mem (chainMap (f i j) a)) z

end NaturalRealization

end MatrixKernel

end

end OAI.RepresentationTheory.Graded
