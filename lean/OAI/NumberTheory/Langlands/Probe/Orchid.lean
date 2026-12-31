module

public import OAI.NumberTheory.Langlands.TriCat.TriBiprod
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option
public import OAI.NumberTheory.Langlands.Probe.Shape
public import OAI.NumberTheory.Langlands.Probe.Meshes
public import OAI.NumberTheory.Langlands.Probe.Monom.Count
import Mathlib.Data.Finset.Max
import Mathlib.Data.Pi.Interval
import Mathlib.Data.Int.Interval

/-!
# Copowers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory Limits

variable {I C : Type*} [Category* C] {X Y X' Y' : C}

/-- A copower. -/
def Petals (j : I → (X ⟶ Y)) : Prop :=
  ∀ Z : C, Function.Bijective (fun f : Y ⟶ Z => fun i => j i ≫ f)

/-- Y is the sum of copies of X. -/
def Copies (I : Type*) (X Y : C) : Prop := ∃ j : I → (X ⟶ Y), Petals j

variable {j : I → (X ⟶ Y)}

namespace Petals

theorem copies (h : Petals j) : Copies I X Y := ⟨_,h⟩

lemma desc (h : Petals j) {Z} (g : I → (X ⟶ Z)) : ∃ f, ∀ i, j i ≫ f = g i :=
  (h Z).2 g |>.imp fun _ => congrFun

lemma ext (h : Petals j) {Z} {f g : Y ⟶ Z} (e : ∀ i, j i ≫ f = j i ≫ g) : f = g :=
  (h Z).1 (funext e)

lemma retract (h : Petals j) (i : I) : ∃ p, j i ≫ p = 𝟙 X :=
  h.desc (fun _ => 𝟙 X) |>.imp fun _ a => a i

lemma of_iso (h : Petals j) (a : X ⟶ X') (b : Y ⟶ Y') [IsIso a] [IsIso b]
    {k : I → (X' ⟶ Y')} (e : ∀ i, j i ≫ b = a ≫ k i) : Petals k := by
  intro Z
  constructor

  · intro f g eq
    exact (cancel_epi b).mp (h.ext fun i => by
      rw [← Category.assoc,e,← Category.assoc (j i),e,Category.assoc,
        Category.assoc]
      exact congrArg (a ≫ ·) (congrFun eq i))
  · intro g
    obtain ⟨f,p⟩ := h.desc (fun i => a ≫ g i)
    refine ⟨inv b ≫ f,funext fun i => (cancel_epi a).mp ?_⟩
    rw [← Category.assoc,← e,Category.assoc,IsIso.hom_inv_id_assoc,p]

theorem iso (h : Petals j) {k : I → (X ⟶ Y')} (h' : Petals k) : Nonempty (Y ≅ Y') := by
  obtain ⟨f,p⟩ := h.desc k
  obtain ⟨g,q⟩ := h'.desc j
  exact ⟨⟨f,g,h.ext (fun i => by rw [← Category.assoc,p,q,Category.comp_id]),
    h'.ext (fun i => by rw [← Category.assoc,q,p,Category.comp_id])⟩⟩

theorem reindex (h : Petals j) {J : Type*} (e : J ≃ I) : Petals (j ∘ e) := by
  intro Z
  constructor
  · intro f g eq
    refine h.ext fun i => ?_
    obtain ⟨i,rfl⟩ := e.surjective i
    exact congrFun eq i
  · intro f
    obtain ⟨g,t⟩ := h.desc (f ∘ e.symm)
    exact ⟨g,funext fun i => (t (e i)).trans (congrArg f (e.left_inv i))⟩

variable [Preadditive C]

lemma matrix_iff [Fintype I] [DecidableEq I] :
    Petals j ↔ ∃ p : I → (Y ⟶ X),
      (∀ i k, j i ≫ p k = if k = i then 𝟙 X else 0) ∧ ∑ i, p i ≫ j i = 𝟙 Y := by
  constructor
  · intro h
    choose p e using fun k => h.desc (fun i => if k = i then 𝟙 X else 0)
    refine ⟨p, fun _ _ => e _ _, h.ext fun i => ?_⟩
    simp [Preadditive.comp_sum,← Category.assoc,e,ite_comp]
  · rintro ⟨p,e,t⟩ Z
    constructor
    · intro f g eq
      rw [← Category.id_comp f,← Category.id_comp g,← t,
        Preadditive.sum_comp,Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Category.assoc,Category.assoc]
      exact congrArg (p i ≫ ·) (congrFun eq i)
    · intro f
      exact ⟨∑ i, p i ≫ f i, funext fun i => by
        simp [Preadditive.comp_sum,← Category.assoc,e,ite_comp]⟩

lemma map [Finite I] (h : Petals j) {D : Type*} [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] : Petals (fun i => F.map (j i)) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨p,e,t⟩ := matrix_iff.mp h
  refine matrix_iff.mpr ⟨fun i => F.map (p i),fun i k => ?_,?_⟩
  · rw [← F.map_comp,e]; split <;> simp
  · simp_rw [← F.map_comp]
    rw [← F.map_sum,t,F.map_id]

end Petals

namespace Copies

open scoped ZeroObject

lemma retract [Nonempty I] (h : Copies I X Y) : Nonempty (Retract X Y) := by
  obtain ⟨_,k⟩ := h
  obtain ⟨_,e⟩ := k.retract (Classical.ofNonempty : I)
  exact ⟨⟨_,_,e⟩⟩

lemma zero [Preadditive C] [IsEmpty I] (h : Copies I X Y) : IsZero Y := by
  obtain ⟨_,k⟩ := h
  exact (IsZero.iff_id_eq_zero _).mpr (k.ext fun i => isEmptyElim i)

variable {C : TriCat} {X Y : C}

lemma option (h : Copies I X Y) : Copies (Option I) X (Y ⊞ X) := by
  obtain ⟨j,k⟩ := h
  refine ⟨fun i => i.elim biprod.inr (fun a => j a ≫ biprod.inl), fun Z => ⟨?_,?_⟩⟩
  · intro f g eq
    refine biprod.hom_ext' _ _ (k.ext fun i => ?_) (congrFun eq none)
    rw [← Category.assoc,← Category.assoc]
    exact congrFun eq (some i)
  · intro f
    obtain ⟨g,e⟩ := k.desc (fun i => f (some i))
    refine ⟨biprod.desc g (f none), funext fun i => ?_⟩
    cases i <;> simp [e]

lemma build [Finite I]
    (P : ℕ → C → Prop) (z : P 0 0)
    (s : ∀ n Y, P n Y → P (n+1) (Y ⊞ X)) :
    ∃ Y, Copies I X Y ∧ P (Nat.card I) Y := by
  let := Fintype.ofFinite I

  refine Fintype.induction_empty_option (P := fun I => ∃ Y, Copies I X Y ∧ P (Nat.card I) Y)
    ?_ ?_ ?_ I
  · rintro A B _ e ⟨Y,⟨j,h⟩,t⟩
    exact ⟨Y,(h.reindex e.symm).copies,Nat.card_congr e ▸ t⟩
  · exact ⟨0,⟨fun _ => 0,fun _ =>
      ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩⟩,by simpa⟩
  · rintro A _ ⟨Y,h,t⟩
    exact ⟨_,h.option,by simpa only [Nat.card_eq_fintype_card,Fintype.card_option] using s _ Y t⟩

lemma induct [Finite I] (h : Copies I X Y)
    (P : ℕ → C → Prop) (z : P 0 0)
    (s : ∀ n Z, P n Z → P (n+1) (Z ⊞ X))
    (iso : ∀ n U V, (U ≅ V) → P n U → P n V) :
    P (Nat.card I) Y := by
  obtain ⟨Z,⟨_,k⟩,t⟩ := build (I := I) P z s
  obtain ⟨_,v⟩ := h
  exact iso _ _ _ (k.iso v).some t

lemma sum [Finite I] (h : Copies I X Y) {M : Type*} [AddMonoid M] (w : C → M)
    (z : w 0 = 0) (s : ∀ U V, w (U ⊞ V) = w U + w V)
    (iso : ∀ {U V}, (U ≅ V) → w U = w V) :
    w Y = Nat.card I • w X :=
  h.induct (fun n Y => w Y = n • w X) (by rw [z,zero_smul])
    (fun _ _ t => by rw [s,t,succ_nsmul])
    (fun _ _ _ e t => (iso e.symm).trans t)

lemma build_of_ext [Finite I] (h : Copies I X Y)
    {P : C → Prop} (z : P 0) (mid : ∀ {A B D}, C.ext A B D → P A → P D → P B)
    (x : P X) : P Y :=
  h.induct (fun _ => P) z (fun _ _ t => mid (C.biprod_tri ..).ext t x)
    (fun _ _ _ e t => mid ((C.id₁ _).ext.of_iso (.refl _) e (.refl _)) t z)

end Copies
end OAI.NumberTheory.Langlands.Probe

/-!
# Lines in the integral probe
-/

namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory Limits

section

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {X : C} {A : D}

/-- Left unit. -/
def Stem (η : A ⟶ F.obj X) : Prop :=
  ∀ Y : C, Function.Bijective (fun f : X ⟶ Y => η ≫ F.map f)

namespace Stem

variable {F} {η : A ⟶ F.obj X}

lemma comp {E : Type*} [Category* E] (G : D ⥤ E)
    {B} {j : B ⟶ G.obj A} (h : Stem F η) (k : Stem G j) :
    Stem (F ⋙ G) (j ≫ G.map η) := by
  intro Y
  simpa only [Functor.comp_map,Category.assoc,Function.comp_def,G.map_comp] using!
    (k (F.obj Y)).comp (h Y)

lemma of_iso (h : Stem F η) {X' A'} {η' : A' ⟶ F.obj X'} (e : A ≅ A') (u : X ≅ X')
    (eq : η ≫ F.map u.hom = e.hom ≫ η') : Stem F η' := by
  intro Y
  have step (f : X' ⟶ Y) :
      η ≫ F.map (u.hom ≫ f) = e.hom ≫ η' ≫ F.map f := by
    rw [F.map_comp,← Category.assoc,eq,Category.assoc]
  constructor
  · intro f g a
    exact (cancel_epi u.hom).mp ((h Y).1 ((step f).trans
      ((congrArg (e.hom ≫ ·) a).trans (step g).symm)))

  · intro f
    obtain ⟨g,b⟩ := (h Y).2 (e.hom ≫ f)
    refine ⟨u.inv ≫ g,(cancel_epi e.hom).mp ((step _).symm.trans ?_)⟩
    rwa [Iso.hom_inv_id_assoc]

lemma unique (h : Stem F η) {X'} {η' : A ⟶ F.obj X'} (k : Stem F η') :
    ∃ e : X ≅ X', η ≫ F.map e.hom = η' := by
  obtain ⟨f,eq⟩ := (h _).2 η'
  obtain ⟨g,eq'⟩ := (k _).2 η
  dsimp only at eq eq'
  refine ⟨⟨f,g,(h _).1 ?_,(k _).1 ?_⟩,eq⟩ <;> dsimp only
  · rw [F.map_comp,← Category.assoc,eq,eq',F.map_id,Category.comp_id]
  · rw [F.map_comp,← Category.assoc,eq',eq,F.map_id,Category.comp_id]

end Stem
end

open DG

universe u
variable {ι : Type} {d : ι → ℕ} {T : DGCat.{u}}

abbrev see (x) := eval ℤ d T x

/-- Evaluation at a corner. -/
abbrev cell (X : (cat ℤ d T).Obj) (x) := (see x).obj X

/-- Monomial multiplication. -/
abbrev bud {x y} (X : (cat ℤ d T).Obj) (m : Monom d x y) :
    cell X x ⟶ cell X y :=
  ((panel ℤ d T).map m.edge).app X

lemma bud_nat {x y} {X Y : (cat ℤ d T).Obj} (f : X ⟶ Y) (m : Monom d x y) :
    bud X m ≫ (see y).map f = (see x).map f ≫ bud Y m :=
  ((panel ℤ d T).map m.edge).naturality f |>.symm

/-- A left line on a given coefficient. -/
abbrev Orchid {X : (cat ℤ d T).Obj} {x A} (η : A ⟶ cell X x) :=
  Stem (see x) η

structure Garden (d : ι → ℕ) (T : DGCat) : Prop where
  some (x) (A : T.Obj) : ∃ (X : (cat ℤ d T).Obj) (η : A ⟶ cell X x), Orchid η
  iso {x A X} {η : A ⟶ cell (T := T) (d := d) X x} : Orchid η → IsIso η
  petals {x y A X} {η : A ⟶ cell (T := T) (d := d) X x}
    (v : Orchid η) (le : ∀ i, x i ≤ y i + d i) :
    Petals (fun m : Monom d x y => η ≫ bud X m)
  detects (a) (X : (cat ℤ d T).Obj) :
    (∀ x ∈ box d a, IsZero (cell X x)) → IsZero X

class OrchidAPI : Prop where
  garden {ι : Type} [Finite ι] (d : ι → ℕ) (T : DGCat.{u}) [Stable T] : Garden d T

export OrchidAPI (garden)

variable [Finite ι] [OrchidAPI.{u}] [Stable T]
  {X : (cat ℤ d T).Obj} {a x y : ι → ℤ} {A : T.Obj} {η : A ⟶ cell X x}

namespace Orchid

lemma exists_line (x) (A : T.Obj) :
    ∃ (X : (cat ℤ d T).Obj) (η : A ⟶ cell X x), Orchid η :=
  (garden d T).some x A

lemma iso (v : Orchid η) : IsIso η := (garden d T).iso v

lemma petals (v : Orchid η) (le : ∀ i, x i ≤ y i + d i) :
    Petals (fun m : Monom d x y => η ≫ bud X m) :=
  (garden d T).petals v le

lemma copies (v : Orchid η) (le : ∀ i, x i ≤ y i + d i) :
    Copies (Monom d x y) A (cell X y) := (v.petals le).copies

lemma zero (v : Orchid η) (le : ∀ i, x i ≤ y i + d i) (ne : ¬ x ≤ y) :
    IsZero (cell X y) :=
  have : IsEmpty (Monom d x y) := ⟨fun m => ne m.le⟩
  (v.copies le).zero

end Orchid

omit [Finite ι] [OrchidAPI] in
lemma in_bounds (hx : x ∈ box d a) (hy : y ∈ box d a) (i) :
    x i ≤ y i + d i :=
  (hx i).2.trans (by gcongr; exact (hy i).1)

omit [Finite ι] [OrchidAPI] in
lemma sees_exact (x) :
    TriCat.Exact (C := (cat ℤ d T).triCat) (D := T.triCat) (see x) :=
  eval_exact ..

lemma box_detects (a) {X : (cat ℤ d T).Obj} (z : ∀ x ∈ box d a, IsZero (cell X x)) :
    IsZero X := (garden d T).detects a X z

omit [OrchidAPI] in
lemma finite_box (d : ι → ℕ) (a) : (box d a).Finite := by
  classical
  let := Fintype.ofFinite ι
  exact (Set.finite_Icc a (fun i => a i + (d i : ℤ))).subset
    (fun _ hy => ⟨fun i => (hy i).1,fun i => (hy i).2⟩)

omit [Stable T] [OrchidAPI] in
/-- Improve one point, at the cost of disturbing only later points. -/
lemma box_sweep
    (a) (W : (ι → ℤ) → (cat ℤ d T).Obj → Prop)
    (P : (cat ℤ d T).Obj → Prop)
    (finish : ∀ Y, (∀ x ∈ box d a, W x Y) → P Y)
    (step : ∀ Y, ∀ x ∈ box d a, ∃ Z, W x Z ∧
      (∀ y ∈ box d a, ¬ x ≤ y → W y Y → W y Z) ∧ (P Z → P Y)) :
    ∀ Y, P Y := by
  classical
  suffices ∀ s : Finset (ι → ℤ), ↑s ⊆ box d a →
      (∀ x ∈ s, ∀ y ∈ box d a, x ≤ y → y ∈ s) →
      ∀ Y, (∀ x ∈ box d a, x ∉ s → W x Y) → P Y from
    fun Y => this (finite_box d a).toFinset (by simp) (fun _ _ _ hy _ => by simpa) Y
      (fun _ hx n => (n (by simpa)).elim)
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro sub up Y h
    obtain rfl|ne := Finset.eq_empty_or_nonempty s
    · exact finish Y fun x hx => h x hx (by simp)
    obtain ⟨x,hx,min⟩ := Finset.exists_minimal ne
    obtain ⟨Z,z,stay,p⟩ := step Y x (sub hx)

    refine p (ih (s.erase x) (Finset.erase_ssubset hx)
      (fun _ hy => sub (Finset.mem_of_mem_erase hy)) ?_ Z ?_)
    · intro y hy w hw le
      obtain ⟨n,hys⟩ := Finset.mem_erase.mp hy
      refine Finset.mem_erase.mpr ⟨?_,up y hys w hw le⟩
      rintro rfl
      exact n (le.antisymm (min hys le))
    · intro y hy hn
      obtain rfl|n := eq_or_ne y x
      · exact z
      have hns : y ∉ s := fun e => hn (Finset.mem_erase.mpr ⟨n,e⟩)
      exact stay y hy (fun le => hns (up x hx y hy le)) (h y hy hns)

lemma peel (X : (cat ℤ d T).Obj) (x) :
    ∃ (L : (cat ℤ d T).Obj) (η : cell X x ⟶ cell L x) (f : L ⟶ X),
      Orchid η ∧ η ≫ (see x).map f = 𝟙 _ ∧ IsIso ((see x).map f) := by
  obtain ⟨L,η,o⟩ := (garden d T).some x (cell X x)
  obtain ⟨f,h⟩ := (o X).2 (𝟙 _)
  have := o.iso
  exact ⟨L,η,f,o,h,isIso_of_hom_comp_eq_id _ h⟩

lemma box_peel
    (a) (P : (cat ℤ d T).Obj → Prop) (zero : ∀ Y, IsZero Y → P Y)
    (step : ∀ Y, ∀ x ∈ box d a, ∀ {L} {η : cell Y x ⟶ cell L x}, Orchid η →
      ∀ Z, (cat ℤ d T).triCat.ext L Y Z → P Z → P Y) :
    ∀ Y, P Y := by
  refine box_sweep a (fun x Y => IsZero (cell Y x)) P
    (fun Y h => zero Y (box_detects a h)) (fun Y x hx => ?_)
  obtain ⟨L,η,f,o,_,e⟩ := peel Y x
  obtain ⟨Z,_,t⟩ := (cat ℤ d T).triCat.cone f
  refine ⟨Z,(sees_exact x t).iso₁_iff.mp e,fun y hy n z => ?_,step Y x hx o Z t.ext⟩
  exact (sees_exact y t).iso₁_iff.mp ((o.zero (in_bounds hx hy) n).isIso z _)

end OAI.NumberTheory.Langlands.Probe
