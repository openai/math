module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps
public import OAI.NumberTheory.Transcendence.Geo.Along.Ops

/-!
# Pullback on cell cochains along base change

`f.pull α`: pullback for `f : Cell.Along A B u`, given a transformation
of presheaves from `Q` to precomposition of `P` by base change along `u`.

* `pull_comp'`, `pull_cast_id`, `pull_square` use hypotheses of compatibility
  of the transformations on each object.
* `Comm.pull`, `pull_semilinear`, `pull_cartAlong`, `pull_toPost`.
* `HShift_pull`, `coneLES_pull`. For compatibility of `coh*Iso`, see
  `pull_shift`, `pull_cone`, `pull_single`, `pull_pair`. The last two use
  `pullObj` for the corresponding pullback map on a single scheme.
* `IsCart.qiso_pull_iff`: reduces quasi-isomorphism of `f.pull α` to
  quasi-isomorphism of `B.cohNat α`.
* `pull_eq_bare` for absolute cohomology.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open FreeAbelianGroup (of)

attribute [local implicit_reducible] SFT.forget SFT.baseChangeFunctor
attribute [local simp] OAI.NumberTheory.Transcendence.Cell.functor_comp_obj OAI.NumberTheory.Transcendence.Cell.functor_id_obj
attribute [local simp] SFT.forget_obj' SFT.baseChangeFunctor_obj'

universe u
namespace OAI.NumberTheory.Transcendence.Cell.Along
open Opposite
open Cx (NatX ScalarF)

attribute [local simp] Cell.functor_op_obj_op
attribute [local instance] Cx.ScalarF.comp'

open SFT (baseChangeFunctor)

variable {S T U V : Scheme.{u}}
  {A A' A'' : Cell (SFT S)} {B B' B'' : Cell (SFT T)} {C C' : Cell (SFT U)}
  {D : Cell (SFT V)}
  {u u' : S ⟶ T} {v v' : T ⟶ U} {w : S ⟶ U}
  {P : (SFT S)ᵒᵖ ⥤ Cx} {P' : (SFT S)ᵒᵖ ⥤ Cx}
  {Q : (SFT T)ᵒᵖ ⥤ Cx} {Q' : (SFT T)ᵒᵖ ⥤ Cx}
  {R : (SFT U)ᵒᵖ ⥤ Cx} {n : ℤ}

/-- Pullback on cochains. -/
def pull (f : Along A B u) (α : NatX Q ((baseChangeFunctor u).op ⋙ P)) :
    B.coh Q ⟶ₖ A.coh P :=
  (Cell.pull P f.hom).comp (B.cohAlong _ α)

section
variable (α : NatX Q ((baseChangeFunctor u).op ⋙ P))

lemma pull_eq (f : Along A B u) :
    f.pull α = (Cell.pull P f.hom).comp (B.cohAlong _ α) := rfl

lemma pull_bc (B : Cell (SFT T)) : (B.bc u).pull α = B.cohAlong _ α := by
  rw [pull, bc_hom, Cell.pull_id]; rfl

lemma pull_bc_hom (f : Along A B u) :
    (Cell.pull P f.hom).comp ((B.bc u).pull α) = f.pull α := by rw [pull_bc, pull_eq]

@[simp] lemma val_pull_bc (x : (B.coh Q).E n) (i q) :
    (((B.bc u).pull α).f n x).val i q = (α.app (op (B.X i))).f q (x.val i q) := by
  rw [pull_bc]; rfl

lemma val_pull (f : Along A B u) (x : (B.coh Q).E n) (i q) :
    ((f.pull α).f n x).val i q =
      ∑ j : B.ι, (ZArrow.act P (f.hom.f i j)).f q
        ((α.app (op (B.X j))).f q (x.val j q)) := Cell.val_pull ..

lemma val_pull_row {f : Along A B u} {i j a} (h : f.hom.Row i j a)
    (x : (B.coh Q).E n) (q) :
    ((f.pull α).f n x).val i q =
      (ZArrow.act P a).f q ((α.app (op (B.X j))).f q (x.val j q)) :=
  h.val_pull ..

lemma val_pull_row_of {f : Along A B u} {i j a} (h : f.hom.Row i j (of a))
    (x : (B.coh Q).E n) (q) :
    ((f.pull α).f n x).val i q =
      (P.map a.op).f q ((α.app (op (B.X j))).f q (x.val j q)) := by
  rw [val_pull_row α h, ZArrow.act_of]

@[simp] lemma pull_lcomp (f : Along A B u) (a : A' ⟶ A) :
    (f.lcomp a).pull α = (Cell.pull P a).comp (f.pull α) := by
  rw [pull, lcomp_hom, Cell.pull_comp]; rfl

@[simp] lemma pull_rcomp (f : Along A B u) (b : B ⟶ B') :
    (f.rcomp b).pull α = (f.pull α).comp (Cell.pull Q b) := by
  rw [pull, rcomp_hom, Cell.pull_comp, Cx.comp_eq,
    Cx.Hom.comp_assoc, cohAlong_naturality]
  rfl

lemma Comm.pull {f : Along A B u} {g : Along A' B' u}
    {a : A ⟶ A'} {b : B ⟶ B'} (h : f.Comm g a b) :
    (Cell.pull P a).comp (g.pull α) = (f.pull α).comp (Cell.pull Q b) := by
  rw [← pull_lcomp, ← pull_rcomp, h.eq]

@[simp] lemma pull_zero : (0 : Along A B u).pull α = 0 := by simp [pull]

@[simp] lemma pull_add (f g : Along A B u) :
    (f + g).pull α = f.pull α + g.pull α := by
  rw [pull, add_hom, Cell.pull_add]
  exact Cx.Hom.add_comp ..

def pullAdd : Along A B u →+ (B.coh Q ⟶ₖ A.coh P) where
  toFun f := f.pull α
  map_zero' := pull_zero α
  map_add' := pull_add α

@[simp] lemma pullAdd_apply (f : Along A B u) : pullAdd α f = f.pull α := rfl

@[simp] lemma pull_neg (f : Along A B u) : (-f).pull α = -f.pull α := map_neg (pullAdd α) f

@[simp] lemma pull_sub (f g : Along A B u) :
    (f - g).pull α = f.pull α - g.pull α := map_sub (pullAdd α) f g

@[simp] lemma pull_nsmul (f : Along A B u) (n : ℕ) :
    (n • f).pull α = n • f.pull α := map_nsmul (pullAdd α) n f

@[simp] lemma pull_zsmul (f : Along A B u) (n : ℤ) :
    (n • f).pull α = n • f.pull α := map_zsmul (pullAdd α) n f

lemma pull_sum {ι : Type*} (s : Finset ι) (f : ι → Along A B u) :
    (∑ i ∈ s, f i).pull α = ∑ i ∈ s, (f i).pull α := map_sum (pullAdd α) f s

lemma pull_congr (f : Along A B u) (β : NatX Q ((baseChangeFunctor u).op ⋙ P))
    (h : ∀ i, α.app (op (B.X i)) = β.app (op (B.X i))) :
    f.pull α = f.pull β := by ext; simp [val_pull, h]

lemma pull_pre (f : Along A B u) (δ : NatX Q' Q) :
    (f.pull α).comp (B.cohNat δ) = f.pull (α.comp δ) := rfl

lemma pull_post (f : Along A B u) (γ : NatX P P') :
    (A.cohNat γ).comp (f.pull α) = f.pull ((γ.whisker _).comp α) := by
  rw [pull, ← Cx.Hom.comp_assoc, ← cohNat_naturality]; rfl

lemma pull_square (f : Along A B u) (α' : NatX Q' ((baseChangeFunctor u).op ⋙ P'))
    (δ : NatX Q Q') (γ : NatX P P')
    (h : ∀ X : SFT T, (γ.app (op (X.baseChange u))).comp (α.app (op X)) =
      (α'.app (op X)).comp (δ.app (op X))) :
    (A.cohNat γ).comp (f.pull α) = (f.pull α').comp (B.cohNat δ) := by
  rw [pull_post, pull_pre]
  exact pull_congr _ _ _ fun _ => h _

end

/-! ## Composition -/

lemma pull_comp' (f : Along A B u) (g : Along B C v)
    (w : S ⟶ U) (e : u ≫ v = w)
    (α : NatX Q ((baseChangeFunctor u).op ⋙ P))
    (β : NatX R ((baseChangeFunctor v).op ⋙ Q))
    (γ : NatX R ((baseChangeFunctor w).op ⋙ P))
    (h : ∀ X : SFT U,
      (α.app (op (X.baseChange v))).comp (β.app (op X)) =
        (P.map (X.baseChangeCompIso u v w e).hom.op).comp (γ.app (op X))) :
    (f.comp' g w e).pull γ = (f.pull α).comp (g.pull β) := by
  have hh :
      (Cell.pull P (C.bchCompIso u v w e).hom).comp (C.cohAlong _ γ) =
        ((C.bch v).cohAlong _ α).comp (C.cohAlong _ β) := by
    ext n x i q
    simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply]
    rw [(C.bchCompIso_hom_spot u v w e i).toRow.val_pull, ZArrow.act_of]
    exact congrArg (fun m => m.f q (x.val i q)) (h _).symm
  rw [pull, comp'_hom, Cell.pull_comp, Cell.pull_comp, Cx.comp_eq, Cx.comp_eq,
    Cx.Hom.comp_assoc, Cx.Hom.comp_assoc, hh]
  rw [← Cx.Hom.comp_assoc _ _ (C.cohAlong _ β), cohAlong_naturality]
  rfl

lemma pull_comp (f : Along A B u) (g : Along B C v)
    (α : NatX Q ((baseChangeFunctor u).op ⋙ P))
    (β : NatX R ((baseChangeFunctor v).op ⋙ Q))
    (γ : NatX R ((baseChangeFunctor (u ≫ v)).op ⋙ P))
    (h : ∀ X : SFT U,
      (α.app (op (X.baseChange v))).comp (β.app (op X)) =
        (P.map (X.baseChangeCompIso u v _ rfl).hom.op).comp (γ.app (op X))) :
    (f.comp g).pull γ = (f.pull α).comp (g.pull β) :=
  f.pull_comp' g _ rfl α β γ h

lemma pull_cast (f : Along A B u) (e : u = u')
    (α : NatX Q ((baseChangeFunctor u).op ⋙ P))
    (α' : NatX Q ((baseChangeFunctor u').op ⋙ P))
    (h : ∀ X : SFT T, α'.app (op X) =
      (P.map ((X.cart u').iso ((X.cart u).cast e)).hom.op).comp (α.app (op X))) :
    (f.cast e).pull α' = f.pull α := by
  cases e
  rw [cast_rfl]
  apply pull_congr
  intro i
  have hr (X : SFT T) :
      ((X.cart u).iso ((X.cart u).cast rfl)).hom = 𝟙 _ := by
    apply ((X.cart u).cast rfl).hom_ext
    rw [SFT.Cart.iso_hom]; simp
  rw [h, hr, op_id, P.map_id]; rfl

lemma pull_vert (a : A ⟶ A') (α : NatX P ((baseChangeFunctor (𝟙 S)).op ⋙ P))
    (h : ∀ X : SFT S, α.app (op X) = P.map X.baseChangeIdIso.hom.op) :
    (vert a).pull α = Cell.pull P a := by
  have hh : A'.cohAlong _ α = Cell.pull P A'.bchIdIso.hom := by
    ext n x i q
    rw [(A'.bchIdIso_hom_spot i).toRow.val_pull, ZArrow.act_of, val_cohAlong, h]
  rw [pull, hh, vert_hom]
  rw [← Cx.comp_eq, ← Cell.pull_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

lemma pull_id (A : Cell (SFT S)) (α : NatX P ((baseChangeFunctor (𝟙 S)).op ⋙ P))
    (h : ∀ X : SFT S, α.app (op X) = P.map X.baseChangeIdIso.hom.op) :
    (id A).pull α = Cx.Hom.id _ :=
  (pull_vert (𝟙 A) α h).trans (Cell.pull_id ..)

lemma pull_cast_vert (a : A ⟶ A') {u : S ⟶ S} (e : 𝟙 S = u)
    (α : NatX P ((baseChangeFunctor u).op ⋙ P))
    (h : ∀ X : SFT S, α.app (op X) =
      P.map ((X.cart u).iso ((SFT.Cart.id X).cast e)).hom.op) :
    ((vert a).cast e).pull α = Cell.pull P a := by
  subst u; exact pull_vert a α h

lemma pull_cast_id (A : Cell (SFT S)) {u : S ⟶ S} (e : 𝟙 S = u)
    (α : NatX P ((baseChangeFunctor u).op ⋙ P))
    (h : ∀ X : SFT S, α.app (op X) =
      P.map ((X.cart u).iso ((SFT.Cart.id X).cast e)).hom.op) :
    ((id A).cast e).pull α = Cx.Hom.id _ := by
  subst u; exact pull_id A α h

/-! ## Linearity -/

section
variable {K L : Type*} [Ring K] [Ring L] [ScalarF K Q]
  {α : NatX Q ((baseChangeFunctor u).op ⋙ P)}

lemma pull_semilinear (f : Along A B u) [ScalarF L P] {σ : K →+* L}
    (h : α.Semilinear σ) : (f.pull α).Semilinear σ :=
  (Cell.pull_linear P L f.hom).semi.comp (B.cohAlong_semilinear _ h)

lemma pull_linear (f : Along A B u) [ScalarF K P]
    (h : α.Linear K) : (f.pull α).Linear K :=
  f.pull_semilinear (σ := RingHom.id K) h
end

/-! ## Naturality under diagrams -/

section
variable (α : NatX Q ((baseChangeFunctor u).op ⋙ P)) {J : Type*} [Category* J]
  {F : J ⥤ SFT S} {G : J ⥤ SFT T}
  (M : Cell J) (τ : F ⟶ G ⋙ baseChangeFunctor u) (c : SFT.CartNat u F G)

lemma val_pull_mapAlong (x : ((M.map G).coh Q).E n) (i q) :
    (((M.mapAlong τ).pull α).f n x).val i q =
      (P.map (τ.app (M.X i)).op).f q
        ((α.app (op (G.obj (M.X i)))).f q (x.val i q)) :=
  val_pull_row_of α (M.mapAlong_hom_spot τ i).toRow x q

lemma pull_mapAlong (β : NatX (G.op ⋙ Q) (F.op ⋙ P))
    (h : ∀ j : J, (P.map (τ.app j).op).comp (α.app (op (G.obj j))) = β.app (op j)) :
    (M.cohMapIso F P).hom.comp ((M.mapAlong τ).pull α) =
      (M.cohNat β).comp (M.cohMapIso G Q).hom := by
  ext; simp [val_pull_mapAlong, ← h]

lemma val_pull_cartAlong (x : ((M.map G).coh Q).E n) (i q) :
    (((M.cartAlong c).pull α).f n x).val i q =
      (P.map ((c.app (M.X i)).iso ((G.obj (M.X i)).cart u)).hom.op).f q
        ((α.app (op (G.obj (M.X i)))).f q (x.val i q)) :=
  val_pull_row_of α (M.cartAlong_hom_spot c i).toRow x q

lemma pull_cartAlong (β : NatX (G.op ⋙ Q) (F.op ⋙ P))
    (h : ∀ j : J, (P.map ((c.app j).iso ((G.obj j).cart u)).hom.op).comp
      (α.app (op (G.obj j))) = β.app (op j)) :
    (M.cohMapIso F P).hom.comp ((M.cartAlong c).pull α) =
      (M.cohNat β).comp (M.cohMapIso G Q).hom := by
  ext; simp [val_pull_cartAlong, ← h]
end

section
variable [IsSFT u] (A) (α : NatX Q ((baseChangeFunctor u).op ⋙ P))

lemma val_pull_toPost (x : ((A.post u).coh Q).E n) (i q) :
    (((A.toPost u).pull α).f n x).val i q =
      (P.map ((SFT.postUnit u).app (A.X i)).op).f q
        ((α.app (op ((SFT.postFunctor u).obj (A.X i)))).f q (x.val i q)) :=
  val_pull_row_of α (A.toPost_hom_spot u i).toRow x q

lemma pull_toPost (β : NatX ((SFT.postFunctor u).op ⋙ Q) P)
    (h : ∀ X : SFT S,
      (P.map ((SFT.postUnit u).app X).op).comp (α.app (op ((SFT.postFunctor u).obj X))) =
        β.app (op X)) :
    (A.toPost u).pull α = (A.cohNat β).comp (A.cohMapIso (SFT.postFunctor u) Q).hom := by
  ext
  simp only [val_pull_toPost, Cx.Hom.comp_f, AddMonoidHom.comp_apply, val_cohNat, ← h]
  rfl
end

/-! ## Operations -/

variable (α : NatX Q ((baseChangeFunctor u).op ⋙ P))

lemma pull_shift (f : Along A B u) (s : ℤ) :
    (A.cohShiftIso P s).hom.comp ((f.shift s).pull α) =
      ((f.pull α).shift (-s)).comp (B.cohShiftIso Q s).hom := by
  apply Cx.Hom.ext
  intro i x
  apply Cx.shift.ext
  ext; simp [val_pull]

lemma HShift_pull (f : Along A B u) {s i j : ℤ} (h : s + j = i)
    (x : ((B.shift s).coh Q).H i) :
    A.HShift P h (((f.shift s).pull α).H i x) =
      (f.pull α).H j (B.HShift Q h x) := by
  rw [HShift_apply, Cx.square_H_apply (pull_shift α f s), Cx.Hom.HEquiv_shift, HShift_apply]

lemma pull_cone {a : A ⟶ A'} {b : B ⟶ B'}
    {f : Along A B u} {g : Along A' B' u} (h : f.Comm g a b) :
    (cohConeIso P a).hom.comp ((cone a b f g h).pull α) =
      (Cx.fiber.map (g.pull α) (f.pull α) (h.pull α)).comp (cohConeIso Q b).hom := by
  ext <;> simp [val_pull, Fintype.sum_sum_type]

lemma coneLES_pull {a : A ⟶ A'} {b : B ⟶ B'}
    {f : Along A B u} {g : Along A' B' u} (h : f.Comm g a b) :
    (coneLES Q b).Maps (coneLES P a)
      ((cone a b f g h).pull α).H (g.pull α).H (f.pull α).H :=
  coneLES_maps _ _ _ _ _ _ _ (pull_cone α h)

variable {X X' : SFT S} {Y Y' : SFT T}

/-- Pullback for a single morphism above `u`. -/
def pullObj (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u) :
    Q.obj (op Y) ⟶ₖ P.obj (op X) :=
  (P.map (SFT.liftBC u f hf).op).comp (α.app (op Y))

lemma pullObj_cart (c : SFT.Cart u X Y) :
    pullObj α c.hom c.over = (P.map (c.iso (Y.cart u)).hom.op).comp (α.app (op Y)) := by
  rw [pullObj, c.liftBC_eq]

lemma pullObj_bc (Y : SFT T) :
    pullObj α (Y.cart u).hom (Y.cart u).over = α.app (op Y) := by
  rw [pullObj, show SFT.liftBC u _ (Y.cart u).over = 𝟙 _ from
    (Y.cart u).hom_ext (by simp), op_id, P.map_id]
  rfl

lemma pull_single (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ u) :
    (cohSingleIso P X).hom.comp ((single u f hf).pull α) =
      (pullObj α f hf).comp (cohSingleIso Q Y).hom := by
  ext; simp [val_pull, pullObj]

lemma pull_singleCart (c : SFT.Cart u X Y) :
    (cohSingleIso P X).hom.comp ((singleCart c).pull α) =
      ((P.map (c.iso (Y.cart u)).hom.op).comp (α.app (op Y))).comp
        (cohSingleIso Q Y).hom := by
  rw [← pullObj_cart]; exact pull_single α _ _

lemma pullObj_naturality (a : X ⟶ X') (b : Y ⟶ Y')
    (f : X.X ⟶ Y.X) (g : X'.X ⟶ Y'.X)
    (hf : f ≫ Y.π = X.π ≫ u) (hg : g ≫ Y'.π = X'.π ≫ u)
    (h : a.hom ≫ g = f ≫ b.hom) :
    (P.map a.op).comp (pullObj α g hg) = (pullObj α f hf).comp (Q.map b.op) := by
  have hm : a ≫ SFT.liftBC u g hg = SFT.liftBC u f hf ≫ b.baseChange u :=
    (Y'.cart u).hom_ext (by simp [h])
  rw [pullObj, pullObj, ← Cx.Hom.comp_assoc, ← Cx.comp_eq,
    ← P.map_comp, ← op_comp, hm, op_comp, P.map_comp, Cx.comp_eq,
    Cx.Hom.comp_assoc]
  rw [Cx.Hom.comp_assoc _ (α.app _), ← α.naturality]; rfl

lemma pull_pair (a : X ⟶ X') (b : Y ⟶ Y')
    (f : X.X ⟶ Y.X) (g : X'.X ⟶ Y'.X)
    (hf : f ≫ Y.π = X.π ≫ u) (hg : g ≫ Y'.π = X'.π ≫ u)
    (h : a.hom ≫ g = f ≫ b.hom) :
    (cohPairIso P a).hom.comp ((pair u a b f g hf hg h).pull α) =
      (Cx.fiber.map (pullObj α g hg) (pullObj α f hf)
        (pullObj_naturality α a b f g hf hg h)).comp (cohPairIso Q b).hom := by
  ext <;> simp [val_pull, pullObj, pair, Cell.pair, Fintype.sum_sum_type]

/-- Convenient for rewriting `pullObj` to a specific map. -/
lemma pull_pair_eq (a : X ⟶ X') (b : Y ⟶ Y')
    (f : X.X ⟶ Y.X) (g : X'.X ⟶ Y'.X)
    (hf : f ≫ Y.π = X.π ≫ u) (hg : g ≫ Y'.π = X'.π ≫ u)
    (h : a.hom ≫ g = f ≫ b.hom)
    (p : Q.obj (op Y) ⟶ₖ P.obj (op X)) (q : Q.obj (op Y') ⟶ₖ P.obj (op X'))
    (hp : pullObj α f hf = p) (hq : pullObj α g hg = q) :
    (cohPairIso P a).hom.comp ((pair u a b f g hf hg h).pull α) =
      (Cx.fiber.map q p (by rw [← hp, ← hq]; exact pullObj_naturality α a b f g hf hg h)).comp
        (cohPairIso Q b).hom := by
  subst p q; exact pull_pair ..

lemma pull_pairCart (a : X ⟶ X') (b : Y ⟶ Y')
    (x : SFT.Cart u X Y) (x' : SFT.Cart u X' Y') (h : x.Comm x' a b) :
    (cohPairIso P a).hom.comp ((pairCart a b x x' h).pull α) =
      (Cx.fiber.map (pullObj α x'.hom x'.over) (pullObj α x.hom x.over)
        (pullObj_naturality α a b _ _ _ _ h.eq)).comp (cohPairIso Q b).hom :=
  pull_pair ..

/-! ## Quasi-isomorphisms -/

lemma qiso_pull_shift (f : Along A B u) (s : ℤ) :
    ((f.shift s).pull α).Qiso ↔ (f.pull α).Qiso := by
  rw [← Cx.Hom.qiso_shift (n := -s) (f.pull α)]
  constructor
  · intro h
    apply (Cx.iso_qiso (B.cohShiftIso Q s)).cancel_right
    rw [← pull_shift]
    exact (Cx.iso_qiso _).comp h
  · intro h
    apply (Cx.iso_qiso (A.cohShiftIso P s)).cancel_left
    rw [pull_shift]
    exact h.comp (Cx.iso_qiso _)

lemma qiso_pull_cone {a : A ⟶ A'} {b : B ⟶ B'}
    {f : Along A B u} {g : Along A' B' u} (h : f.Comm g a b)
    (hf : (f.pull α).Qiso) (hg : (g.pull α).Qiso) :
    ((cone a b f g h).pull α).Qiso := (coneLES_pull α h).left hg hf

lemma IsCart.qiso_pull_iff {f : Along A B u} (hf : f.IsCart) :
    (f.pull α).Qiso ↔ (B.cohNat α).Qiso := by
  have h := (Cx.iso_qiso (pullIso P hf.isoBC)).comp
    (Cx.iso_qiso (B.cohMapIso (baseChangeFunctor u) P).symm)
  exact ⟨h.cancel_left, h.comp⟩

lemma IsCart.bijective_pull {f : Along A B u} (hf : f.IsCart)
    (h : ∀ (i : B.ι) (n : ℤ), Function.Bijective ((α.app (op (B.X i))).f n))
    (n : ℤ) : Function.Bijective ((f.pull α).f n) := by
  have hc : Function.Bijective ((B.cohNat α).f n) := by
    apply ((B.cohEEquiv ((baseChangeFunctor u).op ⋙ P) n).bijective.of_comp_iff' _).mp
    exact (Function.Bijective.piMap (fun i => h i (n - B.deg i))).comp
      (B.cohEEquiv Q n).bijective
  exact (Cx.iso_bijective (pullIso P hf.isoBC) n).comp
    ((Cx.iso_bijective (B.cohMapIso (baseChangeFunctor u) P).symm n).comp hc)

lemma IsCart.qiso_pull_of_bijective {f : Along A B u} (hf : f.IsCart)
    (h : ∀ (i : B.ι) (n : ℤ), Function.Bijective ((α.app (op (B.X i))).f n)) :
    (f.pull α).Qiso :=
  Cx.Hom.qiso_of_bijective _ (hf.bijective_pull α h)

/-! ## Forgetful -/

/-- Comparison into an absolute theory. -/
lemma cohAlong_bare_pull (f : Along A B u)
    {K : Scheme.{u}ᵒᵖ ⥤ Cx}
    (p : NatX P ((SFT.forget S).op ⋙ K)) (q : NatX Q ((SFT.forget T).op ⋙ K))
    (h : ∀ Y : SFT T,
      (p.app (op (Y.baseChange u))).comp (α.app (op Y)) =
        (K.map (Y.cart u).hom.op).comp (q.app (op Y))) :
    (A.cohAlong _ p).comp (f.pull α) = (Cell.pull K f.base).comp (B.cohAlong _ q) := by
  have hh : ((B.bch u).cohAlong _ p).comp (B.cohAlong _ α) =
      (Cell.pull K (B.bchπ u)).comp (B.cohAlong _ q) := by
    ext n x i k
    simp only [Cx.Hom.comp_f, AddMonoidHom.comp_apply]
    rw [(B.bchπ_spot u i).toRow.val_pull, ZArrow.act_of]
    exact congrArg (fun m => m.f k (x.val i k)) (h _)
  rw [pull, ← Cx.Hom.comp_assoc, ← cohAlong_naturality, base,
    Cell.pull_comp, Cx.Hom.comp_assoc, hh]; rfl

/-- In case of absolute cohomology pulled back to each base, the comparison map is
given by pulling back along the underlying bare map `f.base`. -/
lemma pull_eq_bare (f : Along A B u)
    {K : Scheme.{u}ᵒᵖ ⥤ Cx}
    (a : NatX ((SFT.forget T).op ⋙ K)
      ((baseChangeFunctor u).op ⋙ (SFT.forget S).op ⋙ K))
    (h : ∀ Y : SFT T, a.app (op Y) = K.map (Y.cart u).hom.op) :
    (A.cohMapIso (SFT.forget S) K).inv.comp (f.pull a) =
      (Cell.pull K f.base).comp (B.cohMapIso (SFT.forget T) K).inv :=
  cohAlong_bare_pull a f (.id _) (.id _) h

end OAI.NumberTheory.Transcendence.Cell.Along
