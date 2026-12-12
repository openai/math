module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.Pattern
public import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.Exactness
public import OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.Products
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Digits

/-!
# Constructing residue patterns; abstraction of straightening

Composition, products, elementary gradings and relabelings as single patterns. The
syntax constructors are **microscopic** (e.g., can be applied to an entry on an
arithmetic menu before knowing the scale). The identities are **macroscopic**:
at the level of label-calculus objects, where base change for a fiber product applies.
No general claim of literal equality on states.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows

open LimitStates Function

section

variable {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]

lemma exists_inChart (i : K →+ X) (hi : Injective i) :
    ∃ (e : X ≃ (X ⧸ i.range) × K) (g : GoodChart e), g.incl = i := by
  obtain ⟨e, g, h, -⟩ := exists_goodChart_of_exact i (QuotientAddGroup.mk' _)
    hi (QuotientAddGroup.mk'_surjective i.range) (fun x => QuotientAddGroup.eq_zero_iff _)
  exact ⟨e, g, h⟩

lemma exists_outChart (q : X →+ Q) (hq : Surjective q) :
    ∃ (e : X ≃ Q × q.ker) (g : GoodChart e), g.proj = q := by
  obtain ⟨e, g, -, h⟩ := exists_goodChart_of_exact q.ker.subtype q
    Subtype.val_injective hq (AddMonoidHom.exact_iff.mpr (AddSubgroup.range_subtype _).symm)
  exact ⟨e, g, h⟩

end

variable [Digit]
namespace Pattern

section

variable {X Y W : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup W]

abbrev inc (p : Pattern X Y) : p.B →+ X := p.good_left.incl
abbrev quo (p : Pattern X Y) : p.B →+ Y := p.good_right.proj

variable [Alphabet X] [Alphabet W] (i : W →+ X) (q : W →+ Y)
  (hi : Injective i) (hq : Surjective q)

/-- Any mono-epi span. -/
abbrev legs (i : W →+ X) (q : W →+ Y) (hi : Injective i) (hq : Surjective q) :
    Pattern X Y where
  L := X ⧸ i.range
  B := W
  R := q.ker
  left := (exists_inChart _ hi).choose
  right := (exists_outChart _ hq).choose
  good_left := (exists_inChart _ hi).choose_spec.choose
  good_right := (exists_outChart _ hq).choose_spec.choose

lemma legs_inc : (legs i q hi hq).inc = i :=
  (exists_inChart _ hi).choose_spec.choose_spec

lemma legs_quo : (legs i q hi hq).quo = q :=
  (exists_outChart _ hq).choose_spec.choose_spec

end

section

variable {X Y Z W : Type} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

/-- Quotient grade on labels. -/
def quotient [Alphabet X] [Alphabet Z] {e : X ≃ Y × Z} (g : GoodChart e) :
    Pattern X Y :=
  ⟨Unit, X, Z, allK _, e, .allK, g⟩

/-- Kernel grade on labels. -/
def kernel [Alphabet Y] [Alphabet Z] {e : X ≃ Y × Z} (g : GoodChart e) :
    Pattern X Z :=
  ⟨Y, Z, Unit, e, allQ _, g, .allQ⟩

def iso [Alphabet X] (f : X ≃+ Y) : Pattern X Y :=
  legs (.id _) f.toAddMonoidHom injective_id f.surjective

def prod (p : Pattern X Y) (r : Pattern Z W) : Pattern (X × Z) (Y × W) :=
  ⟨p.L × r.L, p.B × r.B, p.R × r.R,
    zipChart p.left r.left, zipChart p.right r.right,
    p.good_left.zip r.good_left, p.good_right.zip r.good_right⟩

end

def pi {J : Type} [Finite J] {X Y : J → Type}
    [∀ j, AddCommGroup (X j)] [∀ j, AddCommGroup (Y j)]
    (p : ∀ j, Pattern (X j) (Y j)) : Pattern (∀ j, X j) (∀ j, Y j) :=
  ⟨_, _, _, OAI.NumberTheory.Transcendence.Schanuel.piChart (fun j => (p j).left),
    OAI.NumberTheory.Transcendence.Schanuel.piChart (fun j => (p j).right),
    OAI.NumberTheory.Transcendence.Schanuel.good_piChart _ (fun j => (p j).good_left),
    OAI.NumberTheory.Transcendence.Schanuel.good_piChart _ (fun j => (p j).good_right)⟩

section
/-! ### Splicing two patterns -/

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
  (r : Pattern Y Z) (p : Pattern X Y)

abbrev bridge (r : Pattern Y Z) (p : Pattern X Y) : AddSubgroup (p.B × r.B) :=
  (p.quo.coprod (-r.inc)).ker

def bridgeFst (r : Pattern Y Z) (p : Pattern X Y) : r.bridge p →+ p.B :=
  (AddMonoidHom.fst _ _).comp (r.bridge p).subtype

def bridgeSnd (r : Pattern Y Z) (p : Pattern X Y) : r.bridge p →+ r.B :=
  (AddMonoidHom.snd _ _).comp (r.bridge p).subtype

lemma bridgeExact : Exact ((r.bridgeFst p).prod (r.bridgeSnd p)) (p.quo.coprod (-r.inc)) :=
  show Exact (r.bridge p).subtype _ from
    AddMonoidHom.exact_iff.mpr (AddSubgroup.range_subtype _).symm

lemma bridgeFst_injective : Injective (r.bridgeFst p) := by
  have aux (a : r.bridge p) : r.inc a.val.2 = p.quo a.val.1 :=
    (sub_eq_zero.mp (by
      rw [sub_eq_add_neg]
      exact a.property)).symm
  intro a b h
  exact Subtype.ext (Prod.ext h (r.good_left.injective <|
    (aux a).trans ((congrArg p.quo h).trans (aux b).symm)))

lemma bridgeSnd_surjective : Surjective (r.bridgeSnd p) := by
  intro b
  obtain ⟨a,h⟩ := p.good_right.surjective (r.inc b)
  refine ⟨⟨(a,b), ?_⟩, rfl⟩
  change p.good_right.proj a + -r.inc b = 0
  rw [h, add_neg_cancel]

/-- Compose patterns by fiber product. -/
def comp [Alphabet X] (r : Pattern Y Z) (p : Pattern X Y) : Pattern X Z :=
  legs (p.inc.comp (r.bridgeFst p)) (r.quo.comp (r.bridgeSnd p))
    (p.good_left.injective.comp (r.bridgeFst_injective p))
    (r.good_right.surjective.comp (r.bridgeSnd_surjective p))

end

/-! ### Interpretation -/

variable {ι : Type} {S : Scale ι} (C : LabelOperators S)
variable {X Y Z W : ι → Type}
  [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
  [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]
  [∀ i, Alphabet (Z i)] [∀ i, AddCommGroup (Z i)] [S.Narrow Z]
  [∀ i, Alphabet (W i)] [∀ i, AddCommGroup (W i)] [S.Narrow W]

lemma lift_eq (p : ∀ i, Pattern (X i) (Y i)) (a : C.Obj X) :
    lift C p a = C.forward (fun i => (p i).quo)
      (C.back (fun i => (p i).inc) a) := by
  rw [lift, C.gradeQ_eq, C.gradeK_eq]

lemma lift_legs (k : ∀ i, W i →+ X i) (q : ∀ i, W i →+ Y i)
    (hk : ∀ i, Injective (k i)) (hq : ∀ i, Surjective (q i)) (a : C.Obj X) :
    lift C (fun i => legs (k i) (q i) (hk i) (hq i)) a =
      C.forward q (C.back k a) := by
  rw [lift_eq, funext fun i => legs_inc (k i) (q i) (hk i) (hq i),
    funext fun i => legs_quo (k i) (q i) (hk i) (hq i)]

lemma lift_quotient (e : ∀ i, X i ≃ Y i × Z i) (h : ∀ i, GoodChart (e i)) (a : C.Obj X) :
    lift C (fun i => quotient (h i)) a = C.gradeQ e h a := by
  rw [lift_eq, C.gradeQ_eq]
  change C.forward (fun i => (h i).proj) (C.back (fun _ => .id _) a) = _
  rw [C.back_id]

lemma lift_kernel (e : ∀ i, X i ≃ Y i × Z i) (h : ∀ i, GoodChart (e i)) (a : C.Obj X) :
    lift C (fun i => kernel (h i)) a = C.gradeK e h a := by
  rw [lift_eq, C.gradeK_eq]
  exact C.forward_id _

lemma _root_.OAI.NumberTheory.Transcendence.PeriodBounds.LabelOperators.run_eq_forward
    (e : ∀ i, X i ≃+ Y i) (a : C.Obj X) :
    C.run e a = C.forward (fun i => (e i).toAddMonoidHom) a := by
  apply le_antisymm (C.le_forward_iff.mpr (C.arrow_run ..))
  apply C.arrow_id_iff.mp
  apply ((C.arrow_forward (fun i => (e i).toAddMonoidHom) a).comp
    (C.arrow_run_symm e a)).congr
  exact fun i => AddMonoidHom.ext fun y => (e i).apply_symm_apply y

lemma lift_iso (e : ∀ i, X i ≃+ Y i) (a : C.Obj X) :
    lift C (fun i => iso (e i)) a = C.run e a := by
  unfold iso
  rw [lift_legs, C.back_id, C.run_eq_forward]
  · exact fun _ => Function.injective_id
  · exact fun i => (e i).surjective

lemma lift_comp (r : ∀ i, Pattern (Y i) (Z i)) (p : ∀ i, Pattern (X i) (Y i))
    (a : C.Obj X) :
    lift C (fun i => (r i).comp (p i)) a = lift C r (lift C p a) := by
  unfold comp
  rw [lift_legs, C.forward_comp, C.back_comp, lift_eq, lift_eq,
    C.beck (Filter.Eventually.of_forall (fun i => (r i).bridgeExact (p i)))]

lemma lift_prod (p : ∀ i, Pattern (X i) (Y i)) (r : ∀ i, Pattern (Z i) (W i))
    (a : C.Obj X) (b : C.Obj Z) :
    lift C (fun i => (p i).prod (r i)) (C.pack a b) = C.pack (lift C p a) (lift C r b) := by
  rw [lift_eq, lift_eq, lift_eq, ← C.forward_pack, ← C.back_pack]
  rfl

variable {J : Type} [Finite J]
variable {U V : J → ι → Type}
  [∀ j i, Alphabet (U j i)] [∀ j i, AddCommGroup (U j i)] [∀ j, S.Narrow (U j)]
  [∀ j i, Alphabet (V j i)] [∀ j i, AddCommGroup (V j i)] [∀ j, S.Narrow (V j)]

lemma lift_pi (p : ∀ j i, Pattern (U j i) (V j i)) (a : ∀ j, C.Obj (U j)) :
    lift C (fun i => pi (fun j => p j i)) (C.packPi a) =
      C.packPi (fun j => lift C (p j) (a j)) := by
  simp only [lift_eq, ← C.forward_packPi, ← C.back_packPi]
  rfl

end Pattern

/-! ## Lists -/

section

def unSum {J K : Type} (T : J ⊕ K → Type) [∀ j, AddCommGroup (T j)] :
    (∀ j, T j) ≃+ (∀ j, T (.inl j)) × (∀ k, T (.inr k)) :=
  (LinearEquiv.sumPiEquivProdPi ℤ _ _ T).toAddEquiv

def nest {J : Type} {K : J → Type} (T : Sigma K → Type) [∀ j, AddCommGroup (T j)] :
    (∀ j, T j) ≃+ (∀ j k, T ⟨j,k⟩) :=
  (LinearEquiv.piCurry ℤ (fun j k => T ⟨j,k⟩)).toAddEquiv

end

namespace Pattern

def single (X : Type) [Alphabet X] [AddCommGroup X] : Pattern (Unit → X) X :=
  iso (AddEquiv.piUnique _)

def append {J K : Type} [Finite J] [Finite K] {X Y : Type}
    [AddCommGroup X] [AddCommGroup Y]
    (T : J ⊕ K → Type) [∀ j, Alphabet (T j)] [∀ j, AddCommGroup (T j)]
    (p : Pattern (∀ j, T (.inl j)) X) (r : Pattern (∀ k, T (.inr k)) Y) :
    Pattern (∀ j, T j) (X × Y) :=
  (p.prod r).comp (iso (unSum T))

def gather {J : Type} [Finite J] {K : J → Type} [∀ j, Finite (K j)]
    {X : J → Type} [∀ j, AddCommGroup (X j)]
    (T : Sigma K → Type) [∀ j, Alphabet (T j)] [∀ j, AddCommGroup (T j)]
    (p : ∀ j, Pattern (∀ k, T ⟨j,k⟩) (X j)) :
    Pattern (∀ j, T j) (∀ j, X j) :=
  (pi p).comp (iso (nest T))

end Pattern

variable {ι : Type} {S : Scale ι} (C : LabelOperators S)

open Pattern

section
variable {X : ι → Type}
  [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]

lemma Pattern.lift_single (a : C.Obj X) :
    Pattern.lift C (fun i => single (X i)) (C.packPi fun _ : Unit => a) = a := by
  unfold Pattern.single
  rw [lift_iso]
  symm
  apply C.eq_of_size_le
  · rw [C.run_eq_forward, C.le_forward_iff]
    exact C.arrow_eval (fun _ : Unit => a) ()
  rw [C.size_run, C.size_packPi]
  simp

end

section

variable {J K : Type} [Finite J] [Finite K] (T : J ⊕ K → ι → Type)
  [∀ j i, Alphabet (T j i)] [∀ j i, AddCommGroup (T j i)] [∀ j, S.Narrow (T j)]

lemma run_unSum (a : ∀ j, C.Obj (T j)) :
    C.run (fun i => unSum (fun j => T j i)) (C.packPi a) =
      C.pack (C.packPi fun j => a (.inl j)) (C.packPi fun k => a (.inr k)) := by
  symm
  apply C.eq_of_size_le
  · rw [C.run_eq_forward, C.le_forward_iff, C.arrow_to_pack, C.arrow_to_packPi, C.arrow_to_packPi]
    exact ⟨fun j => C.arrow_eval a (.inl j), fun k => C.arrow_eval a (.inr k)⟩
  · let := Fintype.ofFinite J
    let := Fintype.ofFinite K
    rw [C.size_run, C.size_packPi, C.size_pack, C.size_packPi, C.size_packPi,
      Fintype.sum_sum_type]

variable {X Y : ι → Type}
  [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)] [S.Narrow X]
  [∀ i, Alphabet (Y i)] [∀ i, AddCommGroup (Y i)] [S.Narrow Y]

lemma Pattern.lift_append (p : ∀ i, Pattern (∀ j, T (.inl j) i) (X i))
    (r : ∀ i, Pattern (∀ k, T (.inr k) i) (Y i))
    (a : ∀ j, C.Obj (T j)) :
    lift C (fun i => append (fun j => T j i) (p i) (r i)) (C.packPi a) =
      C.pack (lift C p (C.packPi fun j => a (.inl j)))
        (lift C r (C.packPi fun k => a (.inr k))) := by
  unfold append
  rw [lift_comp, lift_iso, run_unSum, lift_prod]

end

section

variable {J : Type} [Finite J] {K : J → Type} [∀ j, Finite (K j)]
  (T : Sigma K → ι → Type)
  [∀ j i, Alphabet (T j i)] [∀ j i, AddCommGroup (T j i)] [∀ j, S.Narrow (T j)]

lemma run_nest (a : ∀ j, C.Obj (T j)) :
    C.run (fun i => nest (fun j => T j i)) (C.packPi a) =
      C.packPi (fun j => C.packPi fun k => a ⟨j,k⟩) := by
  symm
  apply C.eq_of_size_le
  · rw [C.run_eq_forward, C.le_forward_iff, C.arrow_to_packPi]
    intro j
    rw [C.arrow_to_packPi]
    exact fun k => C.arrow_eval a ⟨j,k⟩
  · let := Fintype.ofFinite J
    let := fun j => Fintype.ofFinite (K j)
    simp only [C.size_run, C.size_packPi, Fintype.sum_sigma, le_refl]

variable {X : J → ι → Type}
  [∀ j i, Alphabet (X j i)] [∀ j i, AddCommGroup (X j i)] [∀ j, S.Narrow (X j)]

lemma Pattern.lift_gather (p : ∀ j i, Pattern (∀ k, T ⟨j,k⟩ i) (X j i))
    (a : ∀ j, C.Obj (T j)) :
    lift C (fun i => gather (fun j => T j i) (fun j => p j i)) (C.packPi a) =
      C.packPi (fun j => lift C (p j) (C.packPi fun k => a ⟨j,k⟩)) := by
  unfold gather
  rw [lift_comp, lift_iso, run_nest, lift_pi]

end

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows
