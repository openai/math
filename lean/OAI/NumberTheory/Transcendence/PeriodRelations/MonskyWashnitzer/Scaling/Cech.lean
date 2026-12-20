module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import OAI.NumberTheory.Transcendence.Geo.QC.Cech
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage

/-!
# Nonempty-face Čech API

Wrappers for the finite Čech complex of Geo.QC.Cech to take as
input a punctured diagram. Also:
* `hinge`: to kill an endomorphism on cohomology by factoring through
  the chart at one index. Uses the acyclic-axis lemma as in QC.
* `finite_support`: cohomology elements are finitely supported if
  cochains in each face are.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling

open CategoryTheory Opposite Cx

variable {ι : Type}

abbrev Face (ι : Type) := {s : Finset ι // s.Nonempty}

/-- Diagram on the punctured cube. -/
structure Box (ι : Type) where
  obj : Face ι → Cx.{0}
  map {s t : Face ι} (h : s ≤ t) : obj s ⟶ₖ obj t
  id (s) : map (le_refl s) = .id _
  comp {s t v} (h : s ≤ t) (g : t ≤ v) : (map g).comp (map h) = map (h.trans g)

namespace Box

@[ext] structure Hom (X Y : Box ι) where
  app (s) : X.obj s ⟶ₖ Y.obj s
  nat {s t : Face ι} (h : s ≤ t) : (Y.map h).comp (app s) = (app t).comp (X.map h)

variable {X Y Z : Box ι}

def Hom.comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z where
  app s := (g.app s).comp (f.app s)
  nat h := by rw [← Cx.Hom.comp_assoc, g.nat, Cx.Hom.comp_assoc, f.nat]; rfl

variable (X)

-- Extend by zero
abbrev pad (s : Finset ι) :=
  pi (fun h : PLift s.Nonempty => X.obj ⟨s,h.down⟩)

def ins {s : Finset ι} (h : s.Nonempty) : X.obj ⟨s,h⟩ ⟶ₖ X.pad s :=
  pi.lift (fun _ => .id _)

lemma lift_ins {s : Finset ι} (i) (x : (X.pad s).E i) :
    x = 0 ∨ ∃ h y, (X.ins h).f i y = x := by
  by_cases h : s.Nonempty
  · right; exact ⟨h,pi.eval ⟨h⟩ x,rfl⟩
  · exact .inl (pi.ext (fun e => (h e.down).elim))

lemma ins_bij {s : Finset ι} (h : s.Nonempty) (i) :
    Function.Bijective ((X.ins h).f i) :=
  ⟨fun _ _ e => congrArg (pi.eval ⟨h⟩) e, fun x => ⟨pi.eval ⟨h⟩ x,rfl⟩⟩

variable {s t : Finset ι} {T : Cx.{0}}

lemma only {f g : X.pad s ⟶ₖ T} (e : ∀ h, f.comp (X.ins h) = g.comp (X.ins h)) : f = g := by
  ext i x
  rcases X.lift_ins i x with z | ⟨h,y,rfl⟩
  · rw [z,map_zero,map_zero]
  · exact congrArg (fun a => a.f i y) (e h)

open scoped Classical in
def ofPad (f : ∀ h, X.obj ⟨s,h⟩ ⟶ₖ T) : X.pad s ⟶ₖ T :=
  if h : s.Nonempty then (f h).comp (pi.π _ ⟨h⟩) else 0

lemma ofPad_ins (f : ∀ h, X.obj ⟨s,h⟩ ⟶ₖ T) (h) :
    (X.ofPad f).comp (X.ins h) = f h := by rw [ofPad,dite_eq_left h]; rfl

def liftMap (e : s ≤ t) : X.pad s ⟶ₖ X.pad t :=
  X.ofPad (fun h => (X.ins (h.mono e)).comp (X.map e))

lemma liftMap_ins (e : s ≤ t) (h) :
    (X.liftMap e).comp (X.ins h) = (X.ins (h.mono e)).comp
      (X.map (s := ⟨s,h⟩) e) :=
  ofPad_ins ..

@[implicit_reducible]
def diag : (Cube ι)ᵒᵖ ⥤ Cx where
  obj s := X.pad s.unop.unop
  map f := X.liftMap (leOfHom f.unop.unop)
  map_id _ := X.only (by intro; rw [liftMap_ins,X.id]; rfl)
  map_comp f g := by
    refine X.only ?_
    intro h
    change _ = (Cx.Hom.comp (X.liftMap _) _).comp _
    rw [liftMap_ins, Cx.Hom.comp_assoc,liftMap_ins, ← Cx.Hom.comp_assoc,
      liftMap_ins,Cx.Hom.comp_assoc,X.comp]

variable {X}

abbrev node (s : Finset ι) : (Cube ι)ᵒᵖ := op (op s)

abbrev arrow (e : s ≤ t) : node s ⟶ node t :=
  (homOfLE e).op.op

def lift {Q : (Cube ι)ᵒᵖ ⥤ Cx.{0}} (f : ∀ s, X.obj s ⟶ₖ Q.obj (node s.val))
    (nat : ∀ {s t : Face ι} (e : s ≤ t), Cx.Hom.comp (Q.map (arrow (s := s.val) (t := t.val) e)) (f s) =
      (f t).comp (X.map e)) : NatX X.diag Q where
  app _ := X.ofPad (fun _ => f _)
  naturality g := X.only (by
    intro h
    symm
    change ((X.ofPad _).comp (X.liftMap _)).comp _ = _
    rw [Cx.Hom.comp_assoc,liftMap_ins,← Cx.Hom.comp_assoc,ofPad_ins,
      Cx.Hom.comp_assoc,ofPad_ins]
    exact (nat _).symm)

def Hom.diag (f : Hom X Y) : NatX X.diag Y.diag :=
  lift (fun s => (Y.ins s.property).comp (f.app s)) (by
    intro s t e
    change (Y.liftMap _).comp _ = _
    rw [← Cx.Hom.comp_assoc,liftMap_ins,Cx.Hom.comp_assoc, f.nat]
    rfl)

lemma Hom.ins (f : Hom X Y) (h : s.Nonempty) :
    (f.diag.app (node s)).comp (X.ins h) = (Y.ins h).comp (f.app ⟨s,h⟩) :=
  X.ofPad_ins _ _

variable [LinearOrder ι] [Fintype ι]

abbrev cell (ι : Type) [LinearOrder ι] [Fintype ι] := Cube.punctBase ι
abbrev spot (a : (cell ι).ι) : Face ι := ⟨a.val.unop,a.property⟩
abbrev ce (X : Box ι) := (cell ι).coh X.diag
abbrev Hom.ce (f : Hom X Y) := (cell ι).cohNat f.diag

abbrev qdeg (a : (cell ι).ι) (n : ℤ) := n - (cell ι).deg a

lemma qdeg_bounds (a : (cell ι).ι) (n : ℤ) :
    n - (Fintype.card ι - (1:ℤ)) ≤ qdeg a n ∧ qdeg a n ≤ n := by
  have := Finset.card_pos.mpr a.property
  have := Finset.card_le_univ a.val.unop
  simp only [qdeg,cell,Cube.punctBase_deg]
  omega

def atFace (X : Box ι) (a : (cell ι).ι) (n : ℤ) :
    X.ce.E n →+ (X.obj (spot a)).E (qdeg a n) where
  toFun x := pi.eval ⟨a.property⟩ (x.val a _)
  map_zero' := rfl
  map_add' _ _ := rfl

lemma face_ext {n : ℤ} {x y : X.ce.E n}
    (e : ∀ a, X.atFace a n x = X.atFace a n y) : x = y := by
  apply Cell.Cochain.ext
  intro a q
  by_cases h : (cell ι).deg a + q = n
  · obtain rfl : q = qdeg a n := by unfold qdeg; omega
    exact pi.ext fun _ => e a
  · rw [x.supp a q h,y.supp a q h]

lemma face_ce (f : Hom X Y) (a : (cell ι).ι) (n : ℤ) (x : X.ce.E n) :
    Y.atFace a n (f.ce.f n x) = (f.app (spot a)).f _ (X.atFace a n x) :=
  congrArg (fun g => pi.eval ⟨a.property⟩ (g.f _ (X.atFace a n x))) (f.ins a.property)

lemma ce_comp {f : Hom X Y} {g : Hom Y Z} {h : Hom X Z}
    (e : ∀ s, (g.app s).comp (f.app s) = h.app s) :
    g.ce.comp f.ce = h.ce := by
  ext n x : 1
  apply face_ext
  intro a
  rw [Cx.Hom.comp_f, AddMonoidHom.coe_comp,Function.comp_apply,
    face_ce,face_ce,face_ce, ← e]
  rfl

lemma ce_square {W : Box ι} {f : Hom X Y} {g : Hom Y Z} {a : Hom X W} {b : Hom W Z}
    (e : ∀ s, (g.app s).comp (f.app s) = (b.app s).comp (a.app s)) :
    g.ce.comp f.ce = b.ce.comp a.ce :=
  (ce_comp (h := b.comp a) e).trans (ce_comp (fun _ => rfl)).symm

lemma vanish (n : ℤ)
    (b : ∀ s q, n - (Fintype.card ι - (1:ℤ)) ≤ q → q ≤ n →
      Subsingleton ((X.obj s).E q)) : Subsingleton (X.ce.H n) := by
  have : Subsingleton (X.ce.E n) := ⟨fun _ _ =>
    face_ext (fun a => (b _ _ (qdeg_bounds a n).1 (qdeg_bounds a n).2).elim ..)⟩
  infer_instance

open Function

omit [LinearOrder ι] [Fintype ι] in
lemma short_transport {A B C A' B' C' : Cx.{0}}
    {f : A ⟶ₖ B} {g : B ⟶ₖ C} {f' : A' ⟶ₖ B'} {g' : B' ⟶ₖ C'}
    {a : A ⟶ₖ A'} {b : B ⟶ₖ B'} {c : C ⟶ₖ C'}
    (l : f'.comp a = b.comp f) (r : g'.comp b = c.comp g)
    (ea : ∀ n, Bijective (a.f n)) (eb : ∀ n, Bijective (b.f n))
    (ec : ∀ n, Bijective (c.f n))
    (h : ShortExact f g) : ShortExact f' g' := by
  have lf (n x) : f'.f n (a.f n x) = b.f n (f.f n x) :=
    congrArg (fun u => u.f n x) l
  have rg (n x) : g'.f n (b.f n x) = c.f n (g.f n x) :=
    congrArg (fun u => u.f n x) r
  constructor
  · intro n x y
    obtain ⟨x,rfl⟩ := (ea n).2 x
    obtain ⟨y,rfl⟩ := (ea n).2 y
    rw [lf,lf]
    exact fun e => congrArg _ (h.inj n ((eb n).1 e))
  · intro n x
    obtain ⟨x,rfl⟩ := (eb n).2 x
    rw [rg, ← map_zero (c.f n), (ec n).1.eq_iff, h.exact n x]

    simp only [Set.mem_range, (ea n).2.exists, lf, (eb n).1.eq_iff]
  · intro n x
    obtain ⟨x,rfl⟩ := (ec n).2 x
    obtain ⟨y,rfl⟩ := h.surj n x
    exact ⟨_,rg _ _⟩

lemma ce_short {f : Hom X Y} {g : Hom Y Z}
    (h : ∀ s, ShortExact (f.app s) (g.app s)) :
    ShortExact f.ce g.ce :=
  (cell _).shortExact_cohNat (fun a =>
    short_transport (f.ins a.property) (g.ins a.property)
      (ins_bij _ _) (ins_bij _ _) (ins_bij _ _) (h _))

omit [LinearOrder ι] [Fintype ι] in
lemma ins_qiso (h : s.Nonempty) : (X.ins h).Qiso :=
  Cx.Hom.qiso_of_bijective _ (ins_bij _ _)

lemma ce_qiso {f : Hom X Y} (h : ∀ s, (f.app s).Qiso) : f.ce.Qiso := by
  refine (cell ι).qiso_cohNat (fun a => ?_)
  exact (ins_qiso a.property).cancel_right (by rw [f.ins]; exact (ins_qiso _).comp (h _))

open Filter

lemma finite_support {J : Type} (g : Hom X Y) (f : J → Hom X Y) {n : ℤ}
    (e : ∀ s q x, ∀ᶠ u : Finset J in atTop,
      ∑ j ∈ u, ((f j).app s).f q x = (g.app s).f q x)
    (z : ∀ j, (f j).ce.H n = 0) :
    g.ce.H n = 0 := by
  ext x : 1

  classical
  obtain ⟨w,c,rfl⟩ := cl_surj x
  have h : ∀ᶠ u : Finset J in atTop, (∑ j ∈ u, (f j).ce).f n w = g.ce.f n w := by
    filter_upwards [eventually_all.mpr (fun a : (cell ι).ι => e _ _ (X.atFace a n w))] with u hu
    apply face_ext
    intro a
    rw [Cx.Hom.sum_f,AddMonoidHom.finsetSum_apply,map_sum]
    simp_rw [face_ce]; exact hu a
  obtain ⟨u,hu⟩ := h.exists
  rw [Cx.Hom.H_cl _ c,← hu,← Cx.Hom.H_cl _ c,Cx.Hom.sum_H]
  simp only [z,Finset.sum_const_zero]

lemma ce_sum_zero {J : Type} [Fintype J] (g : Hom X Y) (f : J → Hom X Y) {n : ℤ}
    (e : ∀ s q x, ∑ j, ((f j).app s).f q x = (g.app s).f q x)
    (z : ∀ j, (f j).ce.H n = 0) :
    g.ce.H n = 0 :=
  finite_support g f (fun s q x => (eventually_ge_atTop Finset.univ).mono
    (fun u h => by rw [le_antisymm (Finset.subset_univ u) h]; exact e s q x)) z

omit [Fintype ι] [LinearOrder ι] in
lemma map_refl (s t : Face ι) (e : s = t) :
    (X.map (show s ≤ t from e.le)).Qiso := by subst t; rw [X.id]; exact Cx.Hom.qiso_id

variable (i : ι)

def grow (s : Finset ι) : Face ι :=
  ⟨insert i s, Finset.insert_nonempty ..⟩

omit [Fintype ι] in
lemma grow_mono : Monotone (grow i) := fun _ _ e => Finset.insert_subset_insert _ e

omit [Fintype ι] in
lemma le_grow (s : Face ι) : s ≤ grow i s.val := Finset.subset_insert ..

@[implicit_reducible] def raised (X : Box ι) : (Cube ι)ᵒᵖ ⥤ Cx where
  obj s := X.obj (grow i s.unop.unop)
  map f := X.map (grow_mono i (leOfHom f.unop.unop))
  map_id _ := X.id _
  map_comp _ _ := (X.comp ..).symm

lemma raised_aug (X : Box ι) : (QC.Cech.aug (X.raised i)).Qiso := by
  refine QC.Cech.qiso_aug _ (Cube.acyclic_axis _ i ?_)
  intro a

  have e : grow i ((Cube.lower i).obj a).unop = grow i ((Cube.upper i).obj a).unop := by
    apply Subtype.ext
    change insert i _ = insert i (Finset.cons i _ (Cube.lower_missing a))
    simp [Finset.cons_eq_insert]
  exact map_refl _ _ e

lemma hinge (g : Hom X Y) (v : ∀ s : Face ι, X.obj (grow i s.val) ⟶ₖ Y.obj s)
    (nat : ∀ {s t} (h : s ≤ t), (Y.map h).comp (v s) =
      (v t).comp (X.map (grow_mono i h)))
    (kill : ∀ s, (v s).comp (X.map (grow_mono i (Finset.empty_subset _))) = 0)
    (fact : ∀ s, (v s).comp (X.map (le_grow i s)) = g.app s)
    (n : ℤ) : g.ce.H n = 0 := by
  let l : NatX X.diag (X.raised i) := lift (fun s => X.map (le_grow i s))
    (fun _ => (X.comp ..).trans (X.comp ..).symm)
  let r : NatX (X.raised i) Y.diag :=
    { app := fun _ => pi.lift (fun h => v ⟨_,h.down⟩)
      naturality := by
        rintro ⟨⟨s⟩⟩ ⟨⟨t⟩⟩ f
        have e : s ≤ t := leOfHom f.unop.unop
        rcases Finset.eq_empty_or_nonempty s with h|h
        · subst s
          have z : Y.diag.map f = 0 :=
            Y.only (fun h => (Finset.not_nonempty_empty h).elim)
          rw [z]
          ext q x
          exact pi.ext (fun h => congrArg (fun u => u.f q x) (kill ⟨_,h.down⟩).symm)
        · change (Y.liftMap e).comp ((Y.ins h).comp (v ⟨_,h⟩)) =
            ((Y.ins (h.mono e)).comp (v ⟨_,h.mono e⟩)).comp (X.map (grow_mono i e))
          rw [← Cx.Hom.comp_assoc,liftMap_ins,Cx.Hom.comp_assoc,nat]
          rfl }

  have w : g.diag = r.comp l := by
    apply NatX.ext
    rintro ⟨⟨s⟩⟩
    refine X.only (fun h => ?_)
    change (g.diag.app (node s)).comp _ = ((r.app _).comp (X.ofPad _)).comp _
    rw [g.ins,Cx.Hom.comp_assoc,ofPad_ins, ← fact]
    rfl
  unfold Hom.ce
  rw [w,Cell.cohNat_comp,Cx.Hom.comp_H]
  have z : r.app (op Cube.empty) = 0 := by
    ext q x; exact pi.ext (fun h => (Finset.not_nonempty_empty h.down).elim)
  have k : ((Cube.punctBase ι).cohNat r).H n = 0 := by
    ext x
    obtain ⟨x,rfl⟩ := (raised_aug i X n).2 x
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, QC.Cech.aug_nat,z]
    simp
  rw [k]; rfl

lemma acyclic_ce (X : Box ι) (e : ∀ s, (X.obj s).Acyclic) :
    X.ce.Acyclic := by

  exact (cell ι).acyclic (fun a => (ins_qiso a.property).acyclic_iff.mp (e _))

end Box

/-! ## Towers and quantitative dévissage -/

structure Ladder where
  obj : ℕ → Cx.{0}
  step (i : ℕ) : obj i ⟶ₖ obj (i+1)

def boxes [LinearOrder ι] [Fintype ι] (f : ℕ → Box ι)
    (g : ∀ i, (f i).Hom (f (i+1))) : Ladder :=
  ⟨fun i => (f i).ce, fun i => (g i).ce⟩

namespace Ladder

variable {A B C : Ladder} {i j k : ℕ} {n : ℤ} {m M d : ℕ}

def map (A : Ladder) (h : i ≤ j) : A.obj i ⟶ₖ A.obj j :=
  (Functor.ofSequence (X := A.obj) A.step).map (homOfLE h)

lemma refl (A : Ladder) (i) : A.map (le_refl i) = .id _ :=
  (Functor.ofSequence (X := A.obj) A.step).map_id i

lemma succ (A : Ladder) (i) : A.map (Nat.le_succ i) = A.step i :=
  Functor.ofSequence_map_homOfLE_succ (X := A.obj) A.step i

lemma trans (A : Ladder) (h : i ≤ j) (g : j ≤ k) :
    A.map (h.trans g) = (A.map g).comp (A.map h) :=
  (Functor.ofSequence (X := A.obj) A.step).map_comp (homOfLE h) (homOfLE g)

lemma transH (A : Ladder) (h : i ≤ j) (g : j ≤ k) (x) :
    (A.map (h.trans g)).H n x = (A.map g).H n ((A.map h).H n x) := by
  rw [A.trans h g,Cx.Hom.comp_H]; rfl

def Dies (A : Ladder) (n : ℤ) (d bound : ℕ) : Prop :=
  ∀ {i j} (h : i ≤ j), i + bound ≤ j → j ≤ d → ∀ x, (A.map h).H n x = 0

lemma dies_one (h : ∀ i < d, (A.step i).H n = 0) : A.Dies n d 1 := by
  intro i j g e l x
  rw [A.transH (Nat.le_succ i) e,A.succ,h i (by omega)]
  exact map_zero _

lemma Dies.mono (h : A.Dies n d m) (e : m ≤ M) : A.Dies n d M :=
  fun g l => h g (by omega)

structure Hom (A B : Ladder) where
  app i : A.obj i ⟶ₖ B.obj i
  nat i : (B.step i).comp (app i) = (app (i+1)).comp (A.step i)

lemma Hom.comm (f : Hom A B) (h : i ≤ j) :
    (B.map h).comp (f.app i) = (f.app j).comp (A.map h) := by
  induction j, h using Nat.le_induction with
  | base => rw [B.refl,A.refl]; rfl
  | succ j h ih =>
    rw [B.trans h (Nat.le_succ j),A.trans h (Nat.le_succ j),A.succ,B.succ,
      Cx.Hom.comp_assoc,ih, ← Cx.Hom.comp_assoc,f.nat]
    rfl

lemma Hom.commH (f : Hom A B) (h : i ≤ j) (x) :
    (B.map h).H n ((f.app i).H n x) = (f.app j).H n ((A.map h).H n x) := by
  simpa only [Cx.Hom.comp_H, AddMonoidHom.comp_apply] using congrArg (fun u => u.H n x) (f.comm h)

lemma Hom.iff (f : Hom A B) (q : ∀ i, (f.app i).Qiso) :
    A.Dies n d m ↔ B.Dies n d m := by
  constructor
  · intro h i j g e l x
    obtain ⟨x,rfl⟩ := (q i n).2 x
    rw [f.commH,h g e l,map_zero]
  · intro h i j g e l x
    exact (q j n).1 (by rw [← f.commH,h g e l,map_zero])

variable (f : Hom A B) (g : Hom B C) (s : ∀ i, ShortExact (f.app i) (g.app i))
include s

lemma middle (hc : C.Dies n d m) (ha : A.Dies n d M) : B.Dies n d (m+M) := by
  intro i j _ e l x
  have h := Nat.le_add_right i m
  obtain ⟨y,p⟩ := ((s _).exact_mid n ((B.map h).H n x)).mp (by
    rw [← g.commH, hc h le_rfl (by omega)])

  rw [B.transH h (by omega),← p,f.commH,ha _ (by omega) l,map_zero]

lemma right (ha : A.Dies (n+1) d m) (hb : B.Dies n d M) :
    C.Dies n d (m+M) := by
  intro i j _ e l x
  have h := Nat.le_add_right i m
  obtain ⟨y,p⟩ := ((s _).exact_right rfl ((C.map h).H n x)).mp (by
    rw [(s i).naturality (s _) (A.map h) (B.map h) (C.map h) (f.comm h).symm (g.comm h).symm]
    exact ha h le_rfl (by omega) _)
  rw [C.transH h (by omega),← p,g.commH,hb _ (by omega) l,map_zero]

end Ladder

/-! ## Two-term complexes -/

section

variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D]
  {f : A →+ B} {g : C →+ D} {i n : ℤ}

abbrev Band (n : ℤ) (f : A →+ B) := fiber (single.map n f)

namespace Band

def left : (Band n f).E i →+ A :=
  single.val.comp (AddMonoidHom.fst ..)
def right : (Band n f).E i →+ B :=
  single.val.comp (AddMonoidHom.snd ..)

lemma ext {x y : (Band n f).E i}
    (a : left x = left y) (b : right x = right y) : x = y :=
  Prod.ext (single.ext a) (single.ext b)

def map (n : ℤ) (a : A →+ C) (b : B →+ D) (e : ∀ x, b (f x) = g (a x)) :
    Band n f ⟶ₖ Band n g :=
  fiber.map (single.map n a) (single.map n b)
    (single.desc_ext (fun x => single.ext (e x).symm))

lemma left_map {a : A →+ C} {b : B →+ D} {e : ∀ x, b (f x) = g (a x)}
    (x : (Band n f).E i) : left ((map n a b e).f i x) = a (left x) := rfl

lemma right_map {a : A →+ C} {b : B →+ D} {e : ∀ x, b (f x) = g (a x)}
    (x : (Band n f).E i) : right ((map n a b e).f i x) = b (right x) := rfl

lemma subsingleton (h : i ≠ n) (h' : i ≠ n+1) :
    Subsingleton ((Band n f).E i) := by
  have := single.subsingleton (A := A) h
  have := single.subsingleton (A := B) (show i-1 ≠ n by omega)
  exact inferInstanceAs (Subsingleton ((single n A).E i × (single n B).E (i-1)))

open Function

lemma surj_single {f : A →+ B} (s : Surjective f) : Surjective ((single.map n f).f i) := by
  intro x
  by_cases h : i = n
  · subst i; obtain ⟨y,e⟩ := s (single.val x)
    exact ⟨single.mk _ y,single.ext e⟩
  · exact ⟨0,(single.subsingleton h).elim ..⟩

lemma inj_single {f : A →+ B} (j : Injective f) : Injective ((single.map n f).f i) :=
  fun _ _ h => single.ext (j (congrArg (single.val ·) h))

lemma short_single {f : A →+ B} {h : B →+ C}
    (s : Injective f ∧ Exact f h ∧ Surjective h) :
    ShortExact (single.map n f) (single.map n h) where
  inj _ := inj_single s.1
  surj _ := surj_single s.2.2
  exact i x := by
    by_cases e : i = n
    · subst i
      constructor
      · intro p
        obtain ⟨y,q⟩ := (s.2.1 (single.val x)).mp (congrArg (single.val ·) p)
        exact ⟨single.mk n y,single.ext q⟩
      · rintro ⟨y,rfl⟩
        exact single.ext ((s.2.1 (f (single.val y))).mpr ⟨_,rfl⟩)
    · exact ⟨fun _ => ⟨0,(single.subsingleton e).elim ..⟩,
        fun _ => (single.subsingleton e).elim ..⟩

lemma qiso_single {f : A →+ B} (s : Bijective f) : (single.map n f).Qiso :=
  Cx.Hom.qiso_of_bijective _ (fun _ => ⟨inj_single s.1,surj_single s.2⟩)

end Band
end

end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Scaling
