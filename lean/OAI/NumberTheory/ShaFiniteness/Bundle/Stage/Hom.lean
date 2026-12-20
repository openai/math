module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Defs

/-! Maps as graph cuts; PP calculus. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} {X Y Z : C.Obj}

/-- A predicate is admissible. -/
def IsCut (X : C.Obj) (P : X → Prop) : Prop := ∃ U : X.Cut, ∀ x, x ∈ U ↔ P x

theorem Cut.isCut (U : X.Cut) : X.IsCut (· ∈ U) := ⟨U, fun _ => .rfl⟩

namespace IsCut

variable {P Q : X → Prop}

theorem congr (h : X.IsCut P) (hp : ∀ x, P x ↔ Q x) : X.IsCut Q :=
  let ⟨U,h⟩ := h; ⟨U,fun x => (h x).trans (hp x)⟩

def cut (h : X.IsCut P) : X.Cut :=
  let s := h.choose.sg
  have he : {x | P x} = (s : Set X) := Set.ext fun x => (h.choose_spec x).symm
  ⟨s.copy _ he, (s.copy_eq _ he).symm ▸ h.choose.adm⟩

@[simp] theorem mem_cut (h : X.IsCut P) {x : X} : x ∈ h.cut ↔ P x := Iff.rfl

theorem and (h : X.IsCut P) (k : X.IsCut Q) : X.IsCut (fun x => P x ∧ Q x) :=
  ⟨h.cut ⊓ k.cut, fun _ => .rfl⟩

theorem trivial : X.IsCut (fun _ => True) := ⟨⊤, fun _ => .rfl⟩

theorem zero : X.IsCut (fun x => x = 0) := ⟨⊥, fun _ => .rfl⟩

theorem all {ι : Type*} [Finite ι] {P : ι → X → Prop} (h : ∀ i, X.IsCut (P i)) :
    X.IsCut (fun x => ∀ i, P i x) := by
  classical
  let := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, X.IsCut (fun x => ∀ i ∈ s, P i x) by simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using trivial (X := X)
  | insert i _ hi ih => simpa using (h i).and ih

theorem adm {U : AddSubgroup X} (h : X.IsCut (· ∈ U)) : C.adm X.mark U := by
  have e : U = h.cut.sg := SetLike.ext fun _ => Iff.rfl
  exact e.symm ▸ h.cut.adm

theorem ex {P : X → Y → Prop} (h : (X ×ₒ Y).IsCut fun x => P x.1 x.2) :
    X.IsCut (fun x => ∃ y, P x y) := by
  refine ⟨⟨_, C.adm_map (C.wfst _ _) h.cut.adm⟩, fun x => ?_⟩
  refine AddSubgroup.mem_map.trans ?_
  constructor
  · rintro ⟨⟨x',y⟩,hxy,rfl⟩
    exact ⟨y,hxy⟩
  · rintro ⟨y,hxy⟩
    exact ⟨(x,y),hxy,rfl⟩


theorem wire {f : Y →+ X} (h : X.IsCut P) (hf : f ∈ C.wire Y.mark X.mark) :
    Y.IsCut (fun y => P (f y)) := ⟨⟨_, C.adm_comap hf h.cut.adm⟩, fun _ => .rfl⟩

end IsCut

def IsHom (X Y : C.Obj) (f : X → Y) : Prop := (X ×ₒ Y).IsCut fun p => f p.1 = p.2

structure Hom (X Y : C.Obj) where
  toFun : X → Y
  ok : IsHom X Y toFun

infixr:25 " ⟶ₒ " => OAI.NumberTheory.ShaFiniteness.Stage.Obj.Hom

namespace IsHom

variable {f f' : X → Y}

theorem graph (hf : IsHom X Y f) : (X ×ₒ Y).IsCut (fun p => f p.1 = p.2) := hf

theorem wire {f : X →+ Y} (hf : f ∈ C.wire X.mark Y.mark) : IsHom X Y f :=
  (IsCut.zero.wire ((C.wire _ _).sub_mem (C.wcomp hf (C.wfst _ Y.mark)) (C.wsnd _ _))).congr
    fun _ => sub_eq_zero

theorem prod {g : X → Z} (hf : IsHom X Y f) (hg : IsHom X Z g) :
    IsHom X (Y ×ₒ Z) (fun x => (f x, g x)) :=
  ((hf.graph.wire (C.wpair (C.wfst _ _) (C.wcomp (C.wfst _ _) (C.wsnd _ _)))).and
    (hg.graph.wire (C.wpair (C.wfst _ _) (C.wcomp (C.wsnd _ _) (C.wsnd _ _))))).congr
      fun _ => by symm; exact Prod.ext_iff


theorem comp {g : Y → Z} (hg : IsHom Y Z g) (hf : IsHom X Y f) :
    IsHom X Z (fun x => g (f x)) := by
  have p : (X ×ₒ Z).IsCut (fun p => ∃ y, f p.1 = y ∧ g y = p.2) :=
    IsCut.ex
      (without_expected_type (hf.graph.wire (Y := (X ×ₒ Z) ×ₒ Y) (C.wpair (C.wcomp (C.wfst _ _) (C.wfst _ _)) (C.wsnd _ _))).and
       (hg.graph.wire (C.wpair (C.wsnd _ _) (C.wcomp (C.wsnd _ _) (C.wfst _ _)))))
  exact p.congr fun _ => by simp

theorem id (X : C.Obj) : IsHom X X (fun x => x) := wire (C.wid _)
theorem fst (X Y : C.Obj) : IsHom (X ×ₒ Y) X Prod.fst := without_expected_type wire (X := X ×ₒ Y) (Y := X) (C.wfst _ _)
theorem snd (X Y : C.Obj) : IsHom (X ×ₒ Y) Y Prod.snd := without_expected_type wire (X := X ×ₒ Y) (Y := Y) (C.wsnd _ _)

theorem zero : IsHom X Y (fun _ => 0) := wire (C.wire _ _).zero_mem
theorem add (hf : IsHom X Y f) (hf' : IsHom X Y f') :
    IsHom X Y (fun x => f x + f' x) :=
  (wire ((C.wire _ _).add_mem (C.wfst _ _) (C.wsnd _ _))).comp (hf.prod hf')
theorem neg (hf : IsHom X Y f) : IsHom X Y (fun x => -f x) :=
  (wire ((C.wire _ _).neg_mem (C.wid _))).comp hf

theorem sub (hf : IsHom X Y f) (hf' : IsHom X Y f') :
    IsHom X Y (fun x => f x - f' x) := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

end IsHom

theorem IsCut.comp {P : Y → Prop} {f : X → Y} (h : Y.IsCut P) (hf : IsHom X Y f) :
    X.IsCut (fun x => P (f x)) := by
  have p : X.IsCut (fun x => ∃ y, f x = y ∧ P y) :=
    IsCut.ex (hf.graph.and (without_expected_type h.wire (Y := X ×ₒ Y) (f := AddMonoidHom.snd X Y) (C.wsnd _ _)))
  exact p.congr fun _ => by simp

theorem IsHom.eq {f g : X → Y} (hf : IsHom X Y f) (hg : IsHom X Y g) :
    X.IsCut (fun x => f x = g x) :=
  hf.graph.comp ((IsHom.id _).prod hg)

theorem IsCut.image {P : X → Prop} {f : X → Y} (h : X.IsCut P) (hf : IsHom X Y f) :
    Y.IsCut (fun y => ∃ x, P x ∧ f x = y) :=
  IsCut.ex ((h.comp (IsHom.snd Y X)).and ((hf.comp (IsHom.snd _ _)).eq (IsHom.fst _ _)))

namespace Hom

instance : FunLike (X ⟶ₒ Y) X Y := ⟨toFun, by rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl⟩

@[ext] theorem ext {f g : X ⟶ₒ Y} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

theorem isHom (f : X ⟶ₒ Y) : IsHom X Y f := f.ok


def graph (f : X ⟶ₒ Y) : (X ×ₒ Y).Cut := f.isHom.graph.cut

@[simp] theorem mem_graph {f : X ⟶ₒ Y} {p : (X ×ₒ Y)} :
    p ∈ f.graph ↔ f p.1 = p.2 := .rfl

theorem graph_mem (f : X ⟶ₒ Y) (x : X) : (x, f x) ∈ f.graph := rfl

instance : AddMonoidHomClass (X ⟶ₒ Y) X Y where
  map_zero f := mem_graph.mp f.graph.zero_mem
  map_add f x y := mem_graph.mp (f.graph.add_mem (f.graph_mem x) (f.graph_mem y))

def toAdd (f : X ⟶ₒ Y) : X →+ Y := f
@[simp] theorem toAdd_apply (f : X ⟶ₒ Y) (x : X) : f.toAdd x = f x := rfl

instance : Zero (X ⟶ₒ Y) := ⟨⟨_, IsHom.zero⟩⟩
instance : Add (X ⟶ₒ Y) := ⟨fun f g => ⟨_, f.ok.add g.ok⟩⟩
instance : Neg (X ⟶ₒ Y) := ⟨fun f => ⟨_, f.ok.neg⟩⟩
instance : Sub (X ⟶ₒ Y) := ⟨fun f g => ⟨_, f.ok.sub g.ok⟩⟩

@[simp] theorem zero_apply (x : X) : (0 : X ⟶ₒ Y) x = 0 := rfl
@[simp] theorem add_apply (f g : X ⟶ₒ Y) (x : X) : (f + g) x = f x + g x := rfl
@[simp] theorem neg_apply (f : X ⟶ₒ Y) (x : X) : (-f) x = -(f x) := rfl
@[simp] theorem sub_apply (f g : X ⟶ₒ Y) (x : X) : (f - g) x = f x - g x := rfl

instance : AddCommGroup (X ⟶ₒ Y) where
  add_assoc f g h := ext fun x => add_assoc (f x) (g x) (h x)
  zero_add f := ext fun x => zero_add (f x)
  add_zero f := ext fun x => add_zero (f x)
  add_comm f g := ext fun x => add_comm (f x) (g x)
  neg_add_cancel f := ext fun x => neg_add_cancel (f x)
  sub_eq_add_neg f g := ext fun x => sub_eq_add_neg (f x) (g x)
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → X ⟶ₒ Y) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (⟨⟨fun g : X ⟶ₒ Y => g x, rfl⟩, fun _ _ => rfl⟩ : (X ⟶ₒ Y) →+ Y) f s

def comp (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) : X ⟶ₒ Z := ⟨_, g.ok.comp f.ok⟩

@[simp] theorem comp_apply (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) (x : X) :
    g.comp f x = g (f x) := rfl


def map (f : X ⟶ₒ Y) (U : X.Cut) : Y.Cut :=
  ⟨U.sg.map f.toAdd, (U.isCut.image f.isHom).adm⟩

theorem mem_map {f : X ⟶ₒ Y} {U : X.Cut} {y : Y} :
    y ∈ f.map U ↔ ∃ x ∈ U, f x = y := AddSubgroup.mem_map

theorem map_mem (f : X ⟶ₒ Y) {U : X.Cut} {x : X} (h : x ∈ U) :
    f x ∈ f.map U := mem_map.mpr ⟨x,h,rfl⟩

def comap (f : X ⟶ₒ Y) (V : Y.Cut) : X.Cut :=
  ⟨V.sg.comap f.toAdd, (V.isCut.comp f.isHom).adm⟩

@[simp] theorem mem_comap {f : X ⟶ₒ Y} {V : Y.Cut} {x : X} :
    x ∈ f.comap V ↔ f x ∈ V := .rfl

def ker (f : X ⟶ₒ Y) : X.Cut := f.comap ⊥
def range (f : X ⟶ₒ Y) : Y.Cut := f.map ⊤

@[simp] theorem mem_ker {f : X ⟶ₒ Y} {x : X} : x ∈ f.ker ↔ f x = 0 := .rfl

theorem mem_range {f : X ⟶ₒ Y} {y : Y} :
    y ∈ f.range ↔ ∃ x, f x = y := by simp [range, mem_map]

@[simp] theorem range_mem (f : X ⟶ₒ Y) (x : X) : f x ∈ f.range := mem_range.mpr ⟨_,rfl⟩

@[simp] theorem map_top (f : X ⟶ₒ Y) : f.map ⊤ = f.range := rfl
@[simp] theorem comap_bot (f : X ⟶ₒ Y) : f.comap ⊥ = f.ker := rfl

theorem map_le {f : X ⟶ₒ Y} {U : X.Cut} {V : Y.Cut} :
    f.map U ≤ V ↔ ∀ ⦃x : X⦄, x ∈ U → f x ∈ V := by
  constructor
  · exact fun h _ hx => h (f.map_mem hx)
  · intro h y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact h hx

theorem gc (f : X ⟶ₒ Y) : GaloisConnection f.map f.comap := fun _ _ => map_le

@[gcongr] theorem map_mono (f : X ⟶ₒ Y) : Monotone f.map := f.gc.monotone_l
@[gcongr] theorem comap_mono (f : X ⟶ₒ Y) : Monotone f.comap := f.gc.monotone_u

end Hom

/-- Identity. -/
def id (X : C.Obj) : X ⟶ₒ X := ⟨_, IsHom.id X⟩
@[simp] theorem id_apply (x : X) : X.id x = x := rfl

def fst (X Y : C.Obj) : (X ×ₒ Y) ⟶ₒ X := ⟨_, IsHom.fst X Y⟩
def snd (X Y : C.Obj) : (X ×ₒ Y) ⟶ₒ Y := ⟨_, IsHom.snd X Y⟩
def Hom.prod (f : X ⟶ₒ Y) (g : X ⟶ₒ Z) : X ⟶ₒ Y ×ₒ Z := ⟨_, f.ok.prod g.ok⟩

def inl (X Y : C.Obj) : X ⟶ₒ X ×ₒ Y := X.id.prod 0
def inr (X Y : C.Obj) : Y ⟶ₒ X ×ₒ Y := Hom.prod 0 Y.id

@[simp] theorem fst_apply (p : X ×ₒ Y) : fst X Y p = p.1 := rfl
@[simp] theorem snd_apply (p : X ×ₒ Y) : snd X Y p = p.2 := rfl
@[simp] theorem Hom.prod_apply (f : X ⟶ₒ Y) (g : X ⟶ₒ Z) (x : X) :
    f.prod g x = (f x, g x) := rfl
@[simp] theorem inl_apply (x : X) : inl X Y x = (x,0) := rfl
@[simp] theorem inr_apply (y : Y) : inr X Y y = (0,y) := rfl

def Hom.prodMap {Z' : C.Obj} (f : X ⟶ₒ Y) (g : Z ⟶ₒ Z') :
    X ×ₒ Z ⟶ₒ Y ×ₒ Z' :=
  (f.comp (fst ..)).prod (g.comp (snd ..))

@[simp] theorem Hom.prodMap_apply {Z' : C.Obj} (f : X ⟶ₒ Y) (g : Z ⟶ₒ Z') (p : X ×ₒ Z) :
    f.prodMap g p = (f p.1, g p.2) := rfl

def Cut.prod (U : X.Cut) (V : Y.Cut) : (X ×ₒ Y).Cut :=
  (X.fst Y).comap U ⊓ (X.snd Y).comap V

@[simp] theorem Cut.mem_prod {U : X.Cut} {V : Y.Cut} {p : X ×ₒ Y} :
    p ∈ U.prod V ↔ p.1 ∈ U ∧ p.2 ∈ V := .rfl

namespace Hom

/-- Restricted graph. -/
def graphOn (f : X ⟶ₒ Y) (U : X.Cut) : (X ×ₒ Y).Cut :=
  (X.fst Y).comap U ⊓ f.graph

@[simp] theorem mem_graphOn {f : X ⟶ₒ Y} {U : X.Cut} {p : X ×ₒ Y} :
    p ∈ f.graphOn U ↔ p.1 ∈ U ∧ f p.1 = p.2 := .rfl

@[simp] theorem fst_map_graphOn (f : X ⟶ₒ Y) (U : X.Cut) :
    (X.fst Y).map (f.graphOn U) = U := by
  apply le_antisymm
  · exact map_le.mpr fun _ h => (mem_graphOn.mp h).1
  · intro x hx
    exact mem_map.mpr ⟨(x, f x), mem_graphOn.mpr ⟨hx,rfl⟩, rfl⟩

@[simp] theorem snd_map_graphOn (f : X ⟶ₒ Y) (U : X.Cut) :
    (X.snd Y).map (f.graphOn U) = f.map U := by
  apply le_antisymm
  · rw [map_le]
    intro p hp
    exact mem_map.mpr ⟨_, (mem_graphOn.mp hp).1, (mem_graphOn.mp hp).2⟩
  · exact map_le.mpr fun x hx =>
      mem_map.mpr ⟨(x, f x), mem_graphOn.mpr ⟨hx,rfl⟩, rfl⟩

private theorem rank_wire (f : X ⟶ₒ Y) (h : f.toAdd ∈ C.wire X.mark Y.mark) (U : X.Cut) :
    len (f.map U) + len (U ⊓ f.ker) = len U := C.wt_map h U.adm

@[simp] theorem len_graphOn (f : X ⟶ₒ Y) (U : X.Cut) :
    len (f.graphOn U) = len U := by
  have e : f.graphOn U ⊓ (X.fst Y).ker = ⊥ := by
    apply le_bot_iff.mp
    rintro ⟨x,y⟩ h
    simp only [Cut.mem_inf, mem_graphOn, mem_ker, fst_apply] at h
    rcases h with ⟨⟨_,rfl⟩,rfl⟩
    rw [map_zero]
    exact Cut.zero_mem _
  rw [← rank_wire (X.fst Y) (C.wfst ..), e, Cut.len_bot, add_zero, fst_map_graphOn]

/-- Length rank-nullity. -/
theorem rank (f : X ⟶ₒ Y) (U : X.Cut) :
    len (f.map U) + len (U ⊓ f.ker) = len U := by
  have e : f.graphOn U ⊓ (X.snd Y).ker = f.graphOn (U ⊓ f.ker) := by
    ext p
    simp only [Cut.mem_inf, mem_graphOn, mem_ker, snd_apply]
    exact ⟨fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,b.trans c⟩,b⟩,
      fun ⟨⟨a,c⟩,b⟩ => ⟨⟨a,b⟩,b.symm.trans c⟩⟩
  simpa only [e, len_graphOn, snd_map_graphOn] using
    rank_wire (X.snd Y) (C.wsnd ..) (f.graphOn U)

theorem len_map (f : X ⟶ₒ Y) (U : X.Cut) :
    len (f.map U) = gap U f.ker := (eq_sub_iff_add_eq.mpr (f.rank U))

end Hom

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
