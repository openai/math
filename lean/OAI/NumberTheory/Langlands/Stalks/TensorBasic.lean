module

public import OAI.NumberTheory.Langlands.ETFun

/-!
# Germs of categories
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stalks

open scoped Ac
open Filter

variable {I : Type} {l : Filter I} {C D : I → Ac.{0}}


variable {α β γ : I → Type}

def equiv (l : Filter I) (α : I → Type) : Setoid (∀ i, α i) where
  r x y := ∀ᶠ i in l, x i = y i
  iseqv := ⟨fun _ => Eventually.of_forall fun _ => rfl, fun h => h.mono fun _ => Eq.symm,
    fun h j => (h.and j).mono fun _ a => a.1.trans a.2⟩

def G (l : Filter I) (α : I → Type) : Type := Quotient (equiv l α)

namespace G

def mk (x : ∀ i, α i) : G l α := Quotient.mk _ x

theorem eq {x y : ∀ i, α i} :
    mk (l := l) x = mk y ↔ ∀ᶠ i in l, x i = y i := Quotient.eq

theorem all {x y : ∀ i, α i} (h : ∀ i, x i = y i) : mk (l := l) x = mk y :=
  congrArg _ (funext h)

@[elab_as_elim, cases_eliminator, induction_eliminator]
theorem elim {motive : G l α → Prop} (x : G l α) (mk : ∀ x, motive (mk x)) : motive x :=
  Quotient.inductionOn x mk

def op (f : ∀ i, α i → β i) : G l α → G l β :=
  Quotient.lift (fun x => mk fun i => f i (x i)) fun _ _ h =>
    eq.mpr <| Eventually.mono h fun _ => congrArg _

def op₂ (f : ∀ i, α i → β i → γ i) : G l α → G l β → G l γ :=
  Quotient.lift₂ (fun x y => mk fun i => f i (x i) (y i)) fun _ _ _ _ h k =>

    eq.mpr <| (Eventually.and h k).mono fun _ a => congrArg₂ _ a.1 a.2

variable [∀ i, AddCommGroup (α i)]

instance : Zero (G l α) := ⟨mk fun _ => 0⟩
instance : Add (G l α) := ⟨op₂ fun _ => (· + ·)⟩
instance : Neg (G l α) := ⟨op fun _ => (-·)⟩

instance : AddCommGroup (G l α) where
  zero_add x := by cases x; exact all fun _ => zero_add _
  add_zero x := by cases x; exact all fun _ => add_zero _
  add_assoc x y z := by cases x; cases y; cases z; exact all fun _ => add_assoc ..
  neg_add_cancel x := by cases x; exact all fun _ => neg_add_cancel _
  add_comm x y := by cases x; cases y; exact all fun _ => add_comm ..
  nsmul := nsmulRec
  zsmul := zsmulRec

end G

@[instance_reducible] def Cat (l : Filter I) (C : I → Ac.{0}) : Ac.{0} where
  Carrier := ∀ i, C i
  Hom X Y := G l (fun i => Mor (X i) (Y i))
  id _ := G.mk fun _ => aid _
  seq := G.op₂ fun _ => (· ≫ₐ ·)
  id_seq f := by cases f; exact G.all fun _ => Mor.aid_seq _
  seq_id f := by cases f; exact G.all fun _ => Mor.seq_aid _
  seq_assoc f g h := by cases f; cases g; cases h; exact G.all fun _ => Mor.seq_assoc ..
  add_seq f g h := by cases f; cases g; cases h; exact G.all fun _ => Mor.add_seq ..
  seq_add f g h := by cases f; cases g; cases h; exact G.all fun _ => Mor.seq_add ..
  zero := fun _ => 0
  id_zero := G.all fun _ => Mor.aid_zero _

  plus X Y := fun i => bip (X i) (Y i)
  fst := G.mk fun _ => bip.fst
  snd := G.mk fun _ => bip.snd
  inl := G.mk fun _ => bip.inl
  inr := G.mk fun _ => bip.inr
  inl_fst _ _ := G.all fun _ => bip.inl_fst ..
  inr_fst _ _ := G.all fun _ => bip.inr_fst ..
  inl_snd _ _ := G.all fun _ => bip.inl_snd ..
  inr_snd _ _ := G.all fun _ => bip.inr_snd ..
  total _ _ := G.all fun _ => bip.total ..

variable {X Y Z : Cat l C}

def mk (f : ∀ i, Mor (X i) (Y i)) : Mor X Y := G.mk f

@[elab_as_elim]
theorem morElim {motive : Mor X Y → Prop} (f : Mor X Y) (mk : ∀ f, motive (mk f)) : motive f :=
  G.elim f mk

def rep (f : Mor X Y) (i) : Mor (X i) (Y i) := Quotient.out f i

@[simp] theorem mk_rep (f : Mor X Y) : mk (rep f) = f := Quotient.out_eq f

theorem mk_eq {f g : ∀ i, Mor (X i) (Y i)} : mk (X := X) f = mk g ↔ ∀ᶠ i in l, f i = g i := G.eq

def iso (e : ∀ i, IsoA (X i) (Y i)) : IsoA X Y :=
  ⟨mk fun i => (e i).hom, mk fun i => (e i).inv,
    G.all fun i => (e i).hom_inv, G.all fun i => (e i).inv_hom⟩
variable {p q : ∀ i, α i → Prop}

theorem exists_ae (d : ∀ i, α i) (h : ∀ᶠ i in l, ∃ x, p i x) :
    ∃ x : ∀ i, α i, ∀ᶠ i in l, p i (x i) := by
  classical
  refine ⟨fun i => if h : ∃ x, p i x then h.choose else d i, h.mono fun i hi => ?_⟩
  simpa only [dite_eq_left hi] using hi.choose_spec

theorem ae_all_guarded (d : ∀ i, α i) (hd : ∀ i, p i (d i))
    (h : ∀ x : ∀ i, α i, (∀ᶠ i in l, p i (x i)) → ∀ᶠ i in l, q i (x i)) :
    ∀ᶠ i in l, ∀ x, p i x → q i x := by
  classical
  let x i := if h : ∃ x, p i x ∧ ¬ q i x then h.choose else d i
  have hx i : p i (x i) := by
    unfold x
    split
    · rename_i h; exact h.choose_spec.1
    · exact hd _
  refine (h x (.of_forall hx)).mono fun i hi y hy => ?_
  by_contra hn
  have hb : ∃ x, p i x ∧ ¬ q i x := ⟨y, hy, hn⟩
  rw [show x i = hb.choose from dite_eq_left hb] at hi
  exact hb.choose_spec.2 hi

theorem ae_all (d : ∀ i, α i) (h : ∀ x : ∀ i, α i, ∀ᶠ i in l, p i (x i)) :
    ∀ᶠ i in l, ∀ x, p i x := by
  simpa using ae_all_guarded (l := l) (p := fun _ _ => True) (q := p) d (by simp)
    (fun x _ => h x)

theorem isIso_mk {f : ∀ i, Mor (X i) (Y i)} :
    (mk (X := X) f).IsIso ↔ ∀ᶠ i in l, (f i).IsIso := by
  constructor
  · rintro ⟨g, h, k⟩
    induction g using morElim with | mk g =>
      exact ((G.eq.mp h).and (G.eq.mp k)).mono fun i a => ⟨_, a⟩
  · intro h
    obtain ⟨g,hg⟩ := exists_ae (fun _ => 0) h
    exact ⟨mk g, G.eq.mpr (hg.mono fun _ => And.left), G.eq.mpr (hg.mono fun _ => And.right)⟩

theorem iso_ae (e : IsoA X Y) : ∀ᶠ i in l, Nonempty (IsoA (X i) (Y i)) :=
  (isIso_mk.mp (show (mk (rep e.hom)).IsIso by rw [mk_rep]; exact e.hom_isIso)).mono
    fun _ h => ⟨h.iso⟩

variable [∀ i, Tensor (C i)]

instance : Tensor (Cat l C) where
  tObj X Y i := X i ⊗ₒ Y i
  tMap := G.op₂ fun _ => (· ⊗ₐ ·)
  tMap_aid _ _ := G.all fun _ => tMap_aid ..

  tAssoc _ _ _ := iso fun _ => tAssoc ..
  tBraid _ _ := iso fun _ => tBraid ..
  tPentagon _ _ _ _ := G.all fun _ => tPentagon ..
  tSymmetry _ _ := G.all fun _ => tSymmetry ..
  tHexagon _ _ _ := G.all fun _ => tHexagon ..
  tUnit _ := tUnit _
  tLUnit _ := iso fun _ => tLUnit ..
  tRUnit _ := iso fun _ => tRUnit ..
  tTriangle _ _ := G.all fun _ => tTriangle ..
  tMap_seq f g h j := by
    cases f using morElim
    cases g using morElim
    cases h using morElim
    cases j using morElim
    exact G.all fun _ => tMap_seq ..
  add_tMap f g h := by
    cases f using morElim
    cases g using morElim
    cases h using morElim
    exact G.all fun _ => add_tMap ..
  tMap_add f g h := by
    cases f using morElim
    cases g using morElim
    cases h using morElim
    exact G.all fun _ => tMap_add ..
  tAssoc_nat f g h := by
    cases f using morElim
    cases g using morElim
    cases h using morElim
    exact G.all fun _ => tAssoc_nat ..
  tBraid_nat f g := by
    cases f using morElim
    cases g using morElim
    exact G.all fun _ => tBraid_nat ..
  tLUnit_nat f := by
    cases f using morElim
    exact G.all fun _ => tLUnit_nat ..
  tRUnit_nat f := by
    cases f using morElim
    exact G.all fun _ => tRUnit_nat ..

/-- Family of functors. -/
@[instance_reducible] def point {A : Ac.{0}} [Tensor A]
    (F : ∀ i, TFun A (C i)) : TFun A (Cat l C) where
  obj X i := F i X
  map f := mk fun i => (F i).map f
  map_aid _ := G.all fun _ => AF.map_aid ..
  map_add _ _ := G.all fun _ => AF.map_add ..
  map_seq _ _ := G.all fun _ => AF.map_seq ..
  mul _ _ := iso fun _ => STFun.mul ..
  unit := iso fun _ => TFun.unit ..
  mul_nat f g := G.all fun i => (F i).mul_nat f g
  assoc _ _ _ := G.all fun i => (F i).assoc ..
  braid _ _ := G.all fun i => (F i).braid ..
  lunit _ := G.all fun i => (F i).lunit ..
  runit _ := G.all fun i => (F i).runit ..

variable [∀ i, Tensor (D i)]

@[instance_reducible] def map (F : ∀ i, TFun (C i) (D i)) :
    TFun (Cat l C) (Cat l D) where
  obj X i := F i (X i)
  map := G.op fun i => (F i).map
  map_aid _ := G.all fun _ => AF.map_aid ..
  map_add f g := by
    cases f using morElim; cases g using morElim
    exact G.all fun _ => AF.map_add ..
  map_seq f g := by
    cases f using morElim; cases g using morElim
    exact G.all fun _ => AF.map_seq ..
  mul _ _ := iso fun i => (F i).mul ..
  unit := iso fun i => (F i).unit
  mul_nat f g := by
    cases f using morElim; cases g using morElim
    exact G.all fun i => (F i).mul_nat ..

  assoc _ _ _ := G.all fun i => (F i).assoc ..
  braid _ _ := G.all fun i => (F i).braid ..
  lunit _ := G.all fun i => (F i).lunit ..
  runit _ := G.all fun i => (F i).runit ..

theorem faithful {F : ∀ i, TFun (C i) (D i)} (h : ∀ i, (F i).Faithful) :
    (map (l := l) F).Faithful := by
  intro X Y f g he
  cases f using morElim; cases g using morElim
  exact G.eq.mpr <| (G.eq.mp he).mono fun i e => h i e

end OAI.NumberTheory.Langlands.Stalks
