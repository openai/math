module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Scalar
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat

/-!
# Chains on cells

`SS.cellFrame A K` for a cell A evaluated via a diagram K of simplicial sets.
Thus cochains are definitionally `A.coh (SS.via K R)`, and we now have
chains and evaluation pairings by the Frame API.

Here we use positive indexing on chains, i.e. chains are
`(SS.cellFrame A K).gen n →₀ R`. The generator type is
definitionally `SS.CellGen A K n`.
`SS.cellMk A K n i q s a` is the chain made from a single simplex s
in simplicial degree q at index i, with coefficient a. Zero unless
the degree matches. See formulas `boundary_cellMk_zero` and
`boundary_cellMk_succ`. Naturalities `SS.cellMap` (in cell),
`SS.cellNat` (in K), `SS.cellIso` (vs `Cell.map`).
For ordinary singular chains of cells use
`SS.cellFrame A (singDiagram F)` (`F : C ⥤ TopCat`).
Then cochains are definitionally `A.CS F R`.
For working with frame operations and simplification, try
`simp -proj` or individual `rw`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.Betti

variable {C D : Type*} [Category* C] [Category* D]
  (A : Cell C) (K : C ⥤ SSet.{0})
  {R S T : Type} [AddCommGroup R] [AddCommGroup S] [AddCommGroup T]
  {P : Type*} [Ring P] {m n : ℤ} {q : ℕ}

namespace SS

structure CellGen (n : ℤ) where
  i : A.ι
  q : ℕ
  h : A.deg i + q = n
  s : (K.obj (A.X i)) _⦋q⦌

variable {A K}

/-- Evaluation at a simplex. -/
def evalCell (x : (A.coh (via K R)).E n) (i : A.ι) (q : ℕ) (s : K.obj (A.X i) _⦋q⦌) : R :=
  eval q rfl (x.val i q) s

lemma evalCell_ext {x y : (A.coh (via K R)).E n}
    (h : ∀ i (q : ℕ), A.deg i + q = n → ∀ s, evalCell x i q s = evalCell y i q s) :
    x = y := by
  refine Cell.coh_ext fun i k => ?_
  cases k with
  | negSucc k => exact (neg_subsingleton k).allEq ..
  | ofNat q =>
    by_cases hn : A.deg i + q = n
    · exact SS.ext q rfl (h i q hn)
    · rw [x.supp i (.ofNat q) hn, y.supp i (.ofNat q) hn]

def ofCellFunPart (f : CellGen A K n → R) (i : A.ι) : (k : ℤ) →
    A.deg i + k = n → (cochain R (K.obj (A.X i))).E k
  | .ofNat q, h => (eval q rfl).symm fun s => f ⟨i, q, h, s⟩
  | .negSucc _, _ => 0

def ofCellFun (f : CellGen A K n → R) : (A.coh (via K R)).E n :=
  ⟨fun i k => if h : A.deg i + k = n then ofCellFunPart f i k h else 0,
    fun _ _ h => dite_eq_right h⟩

lemma evalCell_ofCellFun (f : CellGen A K n → R) (i : A.ι)
    (h : A.deg i + q = n) (s : K.obj (A.X i) _⦋q⦌) :
    evalCell (ofCellFun f) i q s = f ⟨i, q, h, s⟩ := by
  simp only [evalCell, ofCellFun, dite_eq_left h]
  rfl

def cellGenEval : (A.coh (via K R)).E n ≃+ (CellGen A K n → R) where
  toFun x g := evalCell x g.i g.q g.s
  map_add' _ _ := rfl
  invFun := ofCellFun
  left_inv _ := evalCell_ext fun i _ h => evalCell_ofCellFun _ i h
  right_inv f := funext fun g => evalCell_ofCellFun f g.i g.h g.s

variable (A K)

/-- The frame for cell cochains. -/
abbrev cellFrame : Frame where
  cochain _ _ := A.coh (via K _)
  post f := A.cohNat (viaPost K f)
  gen := CellGen A K
  eval := cellGenEval
  eval_post _ _ _ := rfl

variable {A K}

instance [Module P R] : (cellFrame A K).Compatible P R where
  eval_smul _ _ := rfl

/-! ## Evaluation -/

section

variable (x y : (A.coh (via K R)).E n) (i : A.ι) (s : K.obj (A.X i) _⦋q⦌)

@[simp] lemma evalCell_zero : evalCell (0 : (A.coh (via K R)).E n) i q s = 0 := rfl

@[simp] lemma evalCell_add :
    evalCell (x + y) i q s = evalCell x i q s + evalCell y i q s := rfl

@[simp] lemma evalCell_neg :
    evalCell (-x) i q s = -evalCell x i q s := rfl

@[simp] lemma evalCell_sub :
    evalCell (x - y) i q s = evalCell x i q s - evalCell y i q s := rfl

@[simp] lemma evalCell_smul [Module P R] (a : P) :
    evalCell (a • x) i q s = a • evalCell x i q s := rfl

@[simp] lemma evalCell_post (f : R →+ S) :
    evalCell ((A.cohNat (viaPost K f)).f n x) i q s = f (evalCell x i q s) := rfl

lemma evalCell_of_ne (h : A.deg i + q ≠ n) :
    evalCell x i q s = 0 := by simp [evalCell, x.supp i q h]

lemma eval_cellFrame (g : CellGen A K n) :
    (cellFrame A K).eval x g = evalCell x g.i g.q g.s := rfl

end

/-! ## Generator chains -/

variable (A K)

/-- Chain corresponding to a simplex. Zero unless the degree matches. -/
def cellMk (n : ℤ) (i : A.ι) (q : ℕ) (s : K.obj (A.X i) _⦋q⦌) :
    R →+ (cellFrame A K).gen n →₀ R :=
  if h : A.deg i + q = n then Finsupp.singleAddHom ⟨i, q, h, s⟩ else 0

variable {A K}

section

variable (i : A.ι) (s : K.obj (A.X i) _⦋q⦌)

lemma cellMk_eq_single (a : R) (h : A.deg i + q = n) :
    cellMk A K n i q s a = .single ⟨i, q, h, s⟩ a := by
  rw [cellMk, dite_eq_left h]; rfl

lemma cellMk_of_ne (a : R) (h : A.deg i + q ≠ n) :
    cellMk A K n i q s a = 0 := by simp [cellMk, h]

@[simp] lemma coeff_cellMk (a : R) (f : R →+ S) :
    (cellFrame A K).coeff f (cellMk A K n i q s a) =
      cellMk A K n i q s (f a) := by
  unfold cellMk
  split
  · exact Frame.coeff_single ..
  · simp

@[simp] lemma cellMk_smul [Module P R] (a : P) (b : R) :
    cellMk A K n i q s (a • b) = a • cellMk A K n i q s b := by
  rw [← Frame.coeff_smul, coeff_cellMk]
  rfl

@[simp] lemma adj_cellMk (a : R) (x : (A.coh (via K (R →+ S))).E n) :
    (cellFrame A K).adj x (cellMk A K n i q s a) = evalCell x i q s a := by
  by_cases h : A.deg i + q = n
  · rw [cellMk_eq_single _ _ _ h, Frame.adj_single]; rfl
  · rw [cellMk_of_ne _ _ _ h, map_zero, evalCell_of_ne _ _ _ h]; rfl

@[simp] lemma evalCell_universal (a : R) :
    evalCell ((cellFrame A K).universal R n) i q s a = cellMk A K n i q s a := by
  rw [← adj_cellMk, Frame.adj_universal]; rfl

@[simp] lemma pair_cellMk (a : S) (p : R →+ S →+ T) (x : (A.coh (via K R)).E n) :
    (cellFrame A K).pair p x (cellMk A K n i q s a) = p (evalCell x i q s) a := by
  rw [Frame.pair, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, adj_cellMk]
  rfl

@[simp] lemma evalL_cellMk {k : Type} [CommRing k] [Module k R]
    (a : k) (x : (A.coh (via K R)).E n) :
    (cellFrame A K).evalL k x (cellMk A K n i q s a) = a • evalCell x i q s :=
  pair_cellMk ..

end

@[elab_as_elim]
lemma cellInduction {motive : ((cellFrame A K).gen n →₀ R) → Prop}
    (c : (cellFrame A K).gen n →₀ R)
    (zero : motive 0)
    (add : ∀ c d, motive c → motive d → motive (c + d))
    (mk : ∀ i (q : ℕ), A.deg i + q = n → ∀ s a, motive (cellMk A K n i q s a)) :
    motive c := by
  refine Finsupp.induction_linear c zero add ?_
  rintro ⟨i,q,h,s⟩ a
  rw [← cellMk_eq_single]
  exact mk _ _ h _ _

/-! ## Differential formulas -/

open FreeAbelianGroup renaming lift → zlift

section

variable (x : (A.coh (via K R)).E m) (i : A.ι)

lemma eval_act {X : C} (f : X ⟶ℤ A.X i) (s : K.obj X _⦋q⦌) :
    eval q rfl ((ZArrow.act (via K R) f).f q (x.val i q)) s =
      zlift (fun g => evalCell x i q ((K.map g).app _ s)) f := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*] <;> rfl

lemma evalCell_d_zero (h : m + 1 = n) (s : K.obj (A.X i) _⦋0⦌) :
    evalCell ((A.coh (via K R)).d h x) i 0 s =
      ∑ j, zlift (fun g => evalCell x j 0 ((K.map g).app _ s)) (A.d i j) := by
  rw [evalCell, Cell.val_d' _ _ _ (q := .negSucc 0) (by rfl)]
  rw [(neg_subsingleton 0).allEq (x.val i _) 0, map_zero, smul_zero, add_zero]
  simp only [map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => eval_act x _ _ s

lemma evalCell_d_succ (h : m + 1 = n) (s : K.obj (A.X i) _⦋q+1⦌) :
    evalCell ((A.coh (via K R)).d h x) i (q+1) s =
      ∑ j, zlift (fun g => evalCell x j (q+1) ((K.map g).app _ s)) (A.d i j) +
      Cx.sign (A.deg i) • altSum (fun l => evalCell x i q ((K.obj (A.X i)).δ l s)) := by
  rw [evalCell, Cell.val_d' _ _ _ (q := q) (by rfl)]
  simp only [map_add, map_sum, map_zsmul, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun _ _ => eval_act x _ _ s) rfl

end

lemma lift_apply {α : Type*} (f : α → R →+ S) (x : FreeAbelianGroup α) (a : R) :
    zlift f x a = zlift (fun i => f i a) x := by
  induction x using FreeAbelianGroup.induction_on <;> simp [*]

lemma altSum_apply (f : Fin q → R →+ S) (a : R) :
    altSum f a = altSum (fun i => f i a) := map_altSum (AddMonoidHom.eval a) f

lemma boundary_cellMk_zero (h : m + 1 = n) (i : A.ι) (s : K.obj (A.X i) _⦋0⦌) (a : R) :
    (cellFrame A K).boundary h (cellMk A K n i 0 s a) =
      ∑ j, zlift (fun g => cellMk A K m j 0 ((K.map g).app _ s) a) (A.d i j) := by
  rw [Frame.boundary, adj_cellMk, evalCell_d_zero]
  simp -proj [lift_apply]

lemma boundary_cellMk_succ (h : m + 1 = n) (i : A.ι)
    (s : K.obj (A.X i) _⦋q+1⦌) (a : R) :
    (cellFrame A K).boundary h (cellMk A K n i (q+1) s a) =
      ∑ j, zlift (fun g => cellMk A K m j (q+1) ((K.map g).app _ s) a) (A.d i j) +
      Cx.sign (A.deg i) • altSum (fun l => cellMk A K m i q ((K.obj (A.X i)).δ l s) a) := by
  rw [Frame.boundary, adj_cellMk, evalCell_d_succ]
  simp -proj [lift_apply, altSum_apply]

/-! ## Naturality in cells -/

variable {B E : Cell C} (K)

/-- Frame map for a cell map. -/
def cellMap (f : A ⟶ B) : cellFrame A K ⟶ cellFrame B K where
  pull _ _ := Cell.pull _ f
  naturality φ := (Cell.cohNat_naturality (viaPost K φ) f).symm

@[simp] lemma cellMap_pull (f : A ⟶ B) : (cellMap K f).pull R = Cell.pull _ f := rfl

@[simp] lemma cellMap_id : cellMap K (𝟙 A) = 𝟙 _ :=
  Frame.hom_ext fun _ _ => Cell.pull_id ..

@[simp] lemma cellMap_comp (f : A ⟶ B) (g : B ⟶ E) :
    cellMap K (f ≫ g) = cellMap K f ≫ cellMap K g :=
  Frame.hom_ext fun _ _ => Cell.pull_comp ..

variable {K}

lemma evalCell_pull (f : A ⟶ B) (x : (B.coh (via K R)).E n)
    (i : A.ι) (s : K.obj (A.X i) _⦋q⦌) :
    evalCell ((Cell.pull _ f).f n x) i q s =
      ∑ j, zlift (fun g => evalCell x j q ((K.map g).app _ s)) (f.f i j) := by
  rw [evalCell, Cell.val_pull, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => eval_act x _ _ s

lemma cellMap_push_cellMk (f : A ⟶ B) (i : A.ι) (s : K.obj (A.X i) _⦋q⦌) (a : R) :
    (cellMap K f).push (cellMk A K n i q s a) =
      ∑ j, zlift (fun g => cellMk B K n j q ((K.map g).app _ s) a) (f.f i j) := by
  rw [Frame.Hom.push, cellMap_pull, adj_cellMk, evalCell_pull]
  simp -proj [lift_apply]

lemma cellMap_push_cellMk_row {f : A ⟶ B} {i : A.ι} {j : B.ι} {g : A.X i ⟶ B.X j}
    (h : f.Row i j (FreeAbelianGroup.of g))
    (s : K.obj (A.X i) _⦋q⦌) (a : R) :
    (cellMap K f).push (cellMk A K n i q s a) =
      cellMk B K n j q ((K.map g).app _ s) a := by
  rw [cellMap_push_cellMk, Fintype.sum_eq_single j, h.eq, FreeAbelianGroup.lift_apply_of]
  intro k hk
  rw [h.off _ hk, map_zero]

/-! ## Maps of diagrams -/

variable (A) {L M : C ⥤ SSet.{0}}

/-- Frame map for a map of diagrams. -/
def cellNat (f : K ⟶ L) : cellFrame A K ⟶ cellFrame A L where
  pull _ _ := A.cohNat (viaPull _ f)
  naturality _ := rfl

@[simp] lemma cellNat_pull (f : K ⟶ L) :
    (cellNat A f).pull R = A.cohNat (viaPull _ f) := rfl

@[simp] lemma cellNat_id : cellNat A (𝟙 K) = 𝟙 _ := by
  apply Frame.hom_ext; simp

@[simp] lemma cellNat_comp (f : K ⟶ L) (g : L ⟶ M) :
    cellNat A (f ≫ g) = cellNat A f ≫ cellNat A g := by
  apply Frame.hom_ext; simp

variable {A}

@[reassoc] lemma cellMap_cellNat (f : A ⟶ B) (g : K ⟶ L) :
    cellMap K f ≫ cellNat B g = cellNat A g ≫ cellMap L f :=
  Frame.hom_ext fun _ _ => Cell.cohNat_naturality (viaPull _ g) f

@[simp] lemma evalCell_nat (f : K ⟶ L) (x : (A.coh (via L R)).E n)
    (i : A.ι) (s : K.obj (A.X i) _⦋q⦌) :
    evalCell ((A.cohNat (viaPull _ f)).f n x) i q s =
      evalCell x i q ((f.app _).app _ s) := rfl

@[simp] lemma cellNat_push_cellMk (f : K ⟶ L) (i : A.ι) (s : K.obj (A.X i) _⦋q⦌) (a : R) :
    (cellNat A f).push (cellMk A K n i q s a) =
      cellMk A L n i q ((f.app _).app _ s) a := by
  rw [Frame.Hom.push, cellNat_pull, adj_cellMk, evalCell_nat, evalCell_universal]

/-- Map on generators. -/
def CellGen.map (f : K ⟶ L) (g : CellGen A K n) : CellGen A L n :=
  ⟨g.i, g.q, g.h, (f.app _).app _ g.s⟩

@[simp] lemma cellNat_push_single (f : K ⟶ L) (g : CellGen A K n) (a : R) :
    (cellNat A f).push (.single g a) = .single (g.map f) a := by
  rw [Frame.Hom.push_single]
  exact (cellFrame A L).eval_universal (g.map f) a

lemma cellNat_push (f : K ⟶ L) (c : (cellFrame A K).gen n →₀ R) :
    (cellNat A f).push c = Finsupp.mapDomain (CellGen.map f) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h g => rw [map_add, h, g, Finsupp.mapDomain_add]
  | single => rw [cellNat_push_single, Finsupp.mapDomain_single]

lemma CellGen.map_injective (f : K ⟶ L)
    (h : ∀ i q, Function.Injective ((f.app (A.X i)).app q)) :
    Function.Injective (CellGen.map f : CellGen A K n → _) := by
  rintro ⟨⟩ ⟨⟩ e
  simp only [CellGen.map, CellGen.mk.injEq] at e
  obtain ⟨rfl, rfl, e⟩ := e
  cases h _ _ (eq_of_heq e); rfl

lemma cellNat_push_injective (f : K ⟶ L)
    (h : ∀ i q, Function.Injective ((f.app (A.X i)).app q)) :
    Function.Injective ((cellNat A f).push (i := n) (A := R)) := by
  intro c d e
  rw [cellNat_push, cellNat_push] at e
  exact Finsupp.mapDomain_injective (CellGen.map_injective f h) e

/-! ## Reindexing -/

variable (A) (F : C ⥤ D) (J : D ⥤ SSet.{0})

/-- Frame compatibility with mapping cells along F. -/
def cellIso : cellFrame A (F ⋙ J) ≅ cellFrame (A.map F) J where
  hom :=
    { pull := fun _ _ => (A.cohMapIso F (via J _)).hom
      naturality := fun _ => rfl }
  inv :=
    { pull := fun _ _ => (A.cohMapIso F (via J _)).inv
      naturality := fun _ => rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

lemma cellIso_hom_pull :
    (cellIso A F J).hom.pull R = (A.cohMapIso F (via J _)).hom := rfl

lemma cellIso_inv_pull :
    (cellIso A F J).inv.pull R = (A.cohMapIso F (via J _)).inv := rfl

@[simp] lemma cellIso_hom_push_cellMk (i : A.ι) (s : (F ⋙ J).obj (A.X i) _⦋q⦌) (a : R) :
    (cellIso A F J).hom.push (cellMk A (F ⋙ J) n i q s a) =
      cellMk (A.map F) J n i q s a := by
  rw [Frame.Hom.push, adj_cellMk]
  exact evalCell_universal (A := A.map F) (K := J) (n := n) i s a

@[simp] lemma cellIso_inv_push_cellMk (i : A.ι) (s : (F ⋙ J).obj (A.X i) _⦋q⦌) (a : R) :
    (cellIso A F J).inv.push (cellMk (A.map F) J n i q s a) =
      cellMk A (F ⋙ J) n i q s a := by
  rw [Frame.Hom.push, adj_cellMk]
  exact evalCell_universal (n := n) i s a

variable {A}

@[reassoc] lemma cellMap_cellIso (f : A ⟶ B) :
    cellMap _ f ≫ (cellIso B F J).hom =
      (cellIso A F J).hom ≫ cellMap J (Cell.mapMap F f) :=
  Frame.hom_ext fun _ _ => (Cell.cohMapIso_naturality F (via J _) f).symm

@[reassoc] lemma cellNat_cellIso {J J' : D ⥤ SSet.{0}} (g : J ⟶ J') :
    cellNat A (Functor.whiskerLeft F g) ≫ (cellIso A F J').hom =
      (cellIso A F J).hom ≫ cellNat _ g := rfl

@[reassoc] lemma cellIso_mapTrans {F G : C ⥤ D} (τ : F ⟶ G) :
    (cellIso A F J).hom ≫ cellMap J (A.mapTrans τ) =
      cellNat A (Functor.whiskerRight τ J) ≫ (cellIso A G J).hom :=
  Frame.hom_ext fun _ _ => Cell.cohMapIso_trans (via J _) τ

end SS
end OAI.NumberTheory.Transcendence.Betti
