module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Socket
public import OAI.NumberTheory.Langlands.AbelEnd
public import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Tensoring up buttons

A `Peel` witnesses that a slot can be brought to the front of the
tensor and that its gates act there. This has particularly simple
combinators including `assemble` over a biproduct.

Build a tensor with n slots using this tool. For convenience we always
leave a spare slot (even n=0). Pairwise shift differences are units,
using diffuseness via peels. There is an integral commutative algebra
for use as coefficients in pointer-grid gates.
-/

@[expose] public section

noncomputable section

open scoped OAI.NumberTheory.Langlands.Ac

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart

open ArithmeticIntersections Arith

variable {A : Arith} {X Y Z W : A.G}

structure Align (M : Shell X) (N : Shell Y) (e : IsoA X Y) : Prop where
  hom : M.form.Integral N.form e.hom
  inv : N.form.Integral M.form e.inv

namespace Align

variable {M : Shell X} {N : Shell Y} {L : Shell Z} {e : IsoA X Y}

theorem symm (h : Align M N e) : Align N M e.symm := ⟨h.inv,h.hom⟩
theorem trans {g : IsoA Y Z} (h : Align M N e) (k : Align N L g) :
    Align M L (e.trans g) := ⟨h.hom.seq k.hom,k.inv.seq h.inv⟩

theorem tensor {K : Shell W} {g : IsoA Z W} (h : Align M N e) (k : Align L K g) :
    Align (M.tensor L) (N.tensor K) (e.tensor g) := by
  constructor <;> rw [Shell.form_tensor,Shell.form_tensor]
  · exact h.hom.tensor k.hom
  · exact h.inv.tensor k.inv

variable (M N L)

theorem refl : Align M M (.refl _) := ⟨Form.integral_aid _, Form.integral_aid _⟩

theorem assoc : Align ((M.tensor N).tensor L) (M.tensor (N.tensor L)) (tAssoc ..) :=
  ⟨(Shell.integral ..).mpr ⟨_,Bundle.map_tAssoc_hom M.bundle N.bundle L.bundle⟩,
    (Shell.integral ..).mpr ⟨_,Bundle.map_tAssoc_inv M.bundle N.bundle L.bundle⟩⟩

theorem braid : Align (M.tensor N) (N.tensor M) (tBraid ..) :=
  ⟨(Shell.integral ..).mpr ⟨_,Bundle.map_tBraid_hom M.bundle N.bundle⟩,
    (Shell.integral ..).mpr ⟨_,Bundle.map_tBraid_inv M.bundle N.bundle⟩⟩

theorem move (e : IsoA X Y) : Align M (M.move e) e := by
  constructor <;> refine (Shell.integral ..).mpr ⟨aid M.obj,?_⟩
  · rw [Shell.map_move_right,M.map_aid,Mor.aid_seq]
  · rw [Shell.map_move_left,M.map_aid,Mor.seq_aid]

variable {M N}

theorem agree (h : Align M N e) : (M.move e).form = N.form := by
  apply le_antisymm <;> rw [Form.le_iff, ← e.inv_hom]
  · exact (move M e).inv.seq h.hom
  · exact h.inv.seq (move M e).hom

end Align

variable {M : Shell X} {N : Shell Y} {v : A.Place} {c : ℝ}

theorem right_fee (L : Shell Z) {f : Mor X Y} (h : Toll v M.form N.form f c) :
    Toll v (M.tensor L).form (N.tensor L).form (f ▷ₐ Z) c := by
  rw [Toll,Shell.form_tensor,Shell.form_tensor,← Form.shift_tensor]
  exact Form.Integral.tensor h (Form.integral_aid _)

theorem Align.ferry {e : IsoA X Y} (a : Align M N e)
    {f : Mor X X} {g : Mor Y Y} (comm : f ≫ₐ e.hom = e.hom ≫ₐ g)
    (h : Toll v M.form M.form f c) :
    Toll v N.form N.form g c := by
  have z := (Toll.zero.mpr a.inv).seq (h.seq (Toll.zero.mpr a.hom))
  rwa [comm,e.inv_hom_seq,add_zero,zero_add] at z

private theorem fee_sum {I : Type} (f : I → Mor X Y) (T : Finset I)
    (h : ∀ i, Toll v M.form N.form (f i) c) :
    Toll v M.form N.form (∑ i ∈ T, f i) c := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact Form.integral_zero ..
  | insert a _ ha ih =>
      rw [Finset.sum_insert ha]; exact Form.Integral.add (h a) ih

variable {I : Type} [Finite I] {V : I → A.G}
open bipro

structure Joins (L : Shell (bipro V)) (K : ∀ i, Shell (V i)) : Prop where
  inj (i) : (K i).form.Integral L.form (incl _ i)
  pro (i) : L.form.Integral (K i).form (proj _ i)

namespace Joins
variable {L : Shell (bipro V)} {K : ∀ i, Shell (V i)}
  (j : Joins L K)
include j

theorem out {f : Mor (bipro V) X}
    (h : ∀ i, Toll v (K i).form M.form (incl _ i ≫ₐ f) c) :
    Toll v L.form M.form f c := by
  let := Fintype.ofFinite I
  rw [← Mor.aid_seq f,← total,Mor.sum_seq]
  refine fee_sum _ _ fun i => ?_
  simpa only [Mor.seq_assoc,zero_add] using (Toll.zero.mpr (j.pro i)).seq (h i)

theorem into {f : Mor X (bipro V)}
    (h : ∀ i, Toll v M.form (K i).form (f ≫ₐ proj _ i) c) :
    Toll v M.form L.form f c := by
  let := Fintype.ofFinite I
  rw [← Mor.seq_aid f,← total,Mor.seq_sum]
  refine fee_sum _ _ fun i => ?_
  simpa only [Mor.seq_assoc,add_zero] using (h i).seq (Toll.zero.mpr (j.inj i))

theorem by_entries {f : Mor (bipro V) (bipro V)}
    (h : ∀ i k, Toll v (K i).form (K k).form (entry f k i) c) :
    Toll v L.form L.form f c :=
  j.out fun i => j.into fun k => by rw [Mor.seq_assoc]; exact h i k

end Joins

theorem joins (K : ∀ i, Shell (V i)) : ∃ L, Joins L K := by
  let O := fun i => (K i).obj
  let L : Shell (bipro V) := {
    obj := bipro O
    iso := (A.η.biproIso O).trans (bipro.iso (fun i => (Frame.iso (K i))))
    isBundle := by
      constructor
      intro _ f eq
      apply ext_in
      intro i
      rw [Mor.zero_seq]
      exact (K i).isBundle.detectInto (by rw [A.η.map_seq,eq,Mor.zero_seq])
  }
  refine ⟨L,fun i => (Shell.integral ..).mpr ⟨incl O i,?_⟩,
    fun i => (Shell.integral ..).mpr ⟨proj O i,?_⟩⟩
  · change (Frame.iso (K i)).inv ≫ₐ A.η.map (incl O i) ≫ₐ
      (A.η.biproIso O).hom ≫ₐ bipro.map (fun i => (Frame.iso (K i)).hom) = _
    rw [AF.incl_biproIso_hom_seq,incl_map,IsoA.inv_hom_seq]
  · change (bipro.map (fun i => (Frame.iso (K i)).inv) ≫ₐ
      (A.η.biproIso O).inv) ≫ₐ A.η.map (proj O i) ≫ₐ (Frame.iso (K i)).hom = _
    rw [Mor.seq_assoc,AF.biproIso_inv_proj_seq,map_proj_seq,IsoA.inv_hom,Mor.seq_aid]


/-- At M, peel off a spectator from N, transporting specified
endomorphisms of M to the indicated endomorphisms of N. -/
def Peel (M : Shell X) (N : Shell Y) (k : Mor X X → Mor Y Y) : Prop :=
  ∃ (B : A.G) (S : Shell B) (e : IsoA (X ⊗ₒ B) Y),
    Align (M.tensor S) N e ∧ ∀ a, a ▷ₐ B ≫ₐ e.hom = e.hom ≫ₐ k a

namespace Peel

variable {k : Mor X X → Mor Y Y}

theorem first (M : Shell X) (N : Shell Y) :
    Peel M (M.tensor N) (fun a => a ▷ₐ Y) :=
  ⟨_,_,_, Align.refl _, by simp⟩

theorem move (h : Peel M N k)
    {L : Shell Z} {g : IsoA Y Z} (b : Align N L g)
    {k' : Mor X X → Mor Z Z}
    (t : ∀ a, k a ≫ₐ g.hom = g.hom ≫ₐ k' a) :
    Peel M L k' := by
  obtain ⟨B,S,e,c,m⟩ := h
  refine ⟨_,_,_,c.trans b,fun a => ?_⟩
  change _ ≫ₐ e.hom ≫ₐ g.hom = (e.hom ≫ₐ g.hom) ≫ₐ _
  rw [← Mor.seq_assoc,m,Mor.seq_assoc,t,Mor.seq_assoc]

theorem right (h : Peel M N k) (L : Shell Z) :
    Peel M (N.tensor L) (fun a => k a ▷ₐ Z) := by
  obtain ⟨B,S,e,c,m⟩ := h
  refine ⟨_,_,_,(Align.assoc M S L).symm.trans (c.tensor (Align.refl L)),fun a => ?_⟩
  change _ ≫ₐ (tAssoc X B Z).inv ≫ₐ e.hom ▷ₐ Z = ((tAssoc X B Z).inv ≫ₐ e.hom ▷ₐ Z) ≫ₐ _
  apply (tAssoc X B Z).hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc,← tMap_aid, ← tAssoc_nat,Mor.seq_assoc,IsoA.hom_inv_seq,
    ← wr_seq,m,wr_seq,Mor.seq_assoc,IsoA.hom_inv_seq]

theorem left (h : Peel M N k) (L : Shell Z) :
    Peel M (L.tensor N) (fun a => Z ◁ₐ k a) :=
  (h.right L).move (Align.braid ..) (fun _ => tBraid_nat ..)

theorem toll (h : Peel M N k) {a : Mor X X} (f : Toll v M.form M.form a c) :
    Toll v N.form N.form (k a) c :=
  let ⟨_,_,_,u,m⟩ := h
  u.ferry (m _) (right_fee _ f)

theorem assemble (v : A.Place)
    {N : ∀ i, Shell (V i)} {L : Shell (bipro V)}
    (j : Joins L N) {k : ∀ i, Mor X X → Mor (V i) (V i)}
    (h : ∀ i, Peel M (N i) (k i)) :
    Peel M L (fun a => bipro.map (fun i => k i a)) := by
  choose B S g c m using h
  obtain ⟨T,t⟩ := joins S
  let e : IsoA (X ⊗ₒ bipro B) (bipro V) :=
    ((tLeft X).biproIso B).trans (bipro.iso g)
  have pr (i) : e.hom ≫ₐ proj V i = X ◁ₐ proj B i ≫ₐ (g i).hom := by
    change (_ ≫ₐ bipro.map _) ≫ₐ _ = _
    rw [Mor.seq_assoc,map_proj,AF.biproIso_hom_proj_seq]; rfl
  refine ⟨_,T,e,⟨?_,?_⟩,fun a => ?_⟩
  · refine (Toll.zero (v:=v)).mp (j.into (fun i => ?_))
    rw [pr,Toll.zero]
    refine Form.Integral.seq ?_ (c i).hom
    rw [Shell.form_tensor,Shell.form_tensor]
    exact (Form.integral_aid _).tensor (t.pro i)
  · refine (Toll.zero (v:=v)).mp (j.out (fun i => ?_))
    have ineq : incl V i ≫ₐ e.inv = (g i).inv ≫ₐ X ◁ₐ incl B i := by
      change _ ≫ₐ bipro.map _ ≫ₐ _ = _
      rw [incl_map_seq,AF.incl_biproIso_inv]; rfl
    rw [ineq,Toll.zero]
    refine (c i).inv.seq ?_
    rw [Shell.form_tensor,Shell.form_tensor]
    exact (Form.integral_aid _).tensor (t.inj i)
  · apply ext_in
    intro i
    have swap : a ▷ₐ bipro B ≫ₐ X ◁ₐ proj B i =
        X ◁ₐ proj B i ≫ₐ a ▷ₐ B i := by simp [← tMap_seq]
    rw [Mor.seq_assoc,pr,← Mor.seq_assoc,swap,Mor.seq_assoc,m,
      Mor.seq_assoc,map_proj,← Mor.seq_assoc e.hom,pr,Mor.seq_assoc]

end Peel
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart

open ArithmeticIntersections Arith

variable {A : Arith} {X Y : A.G}

theorem onN {m n : A.N} (f : Mor m n) :
    (Shell.ofN m).form.Integral (Shell.ofN n).form (A.nGen.map f) :=
  (Shell.integral ..).mpr ⟨A.nObj.map f,rfl⟩

/-- A unit on the lattice, not just generically. -/
def Revolves (M : Shell X) (a : Mor X X) : Prop :=
  ∃ e, Align M M e ∧ e.hom = a

namespace Revolves

open CategoryTheory.Langlands

variable {M : Shell X} {a : Mor X X}

theorem via (h : Revolves M a) {N : Shell Y} {b : Mor Y Y}
    {f} (g : Align M N f) (t : a ≫ₐ f.hom = f.hom ≫ₐ b) :
    Revolves N b := by
  obtain ⟨e,p,rfl⟩ := h
  exact ⟨_,g.symm.trans (p.trans g),
    show f.inv ≫ₐ e.hom ≫ₐ f.hom = b by rw [t,f.inv_hom_seq]⟩

theorem left (h : Revolves M a) (N : Shell Y) :
    Revolves (N.tensor M) (Y ◁ₐ a) :=
  let ⟨_,p,t⟩ := h
  ⟨_,(Align.refl N).tensor p,by rw [←t]; rfl⟩

theorem right (h : Revolves M a) (N : Shell Y) :
    Revolves (M.tensor N) (a ▷ₐ Y) :=
  let ⟨_,p,t⟩ := h
  ⟨_,p.tensor (Align.refl N),by rw [←t]; rfl⟩

theorem neg (h : Revolves M a) : Revolves M (-a) := by
  obtain ⟨e,p,rfl⟩ := h
  exact ⟨⟨-e.hom,-e.inv,by simp,by simp⟩,⟨p.hom.neg,p.inv.neg⟩,rfl⟩

theorem slot (h : Revolves M a) {N : Shell Y} {k} (p : Peel M N k) :
    Revolves N (k a) :=
  let ⟨_,_,_,g,t⟩ := p
  (h.right _).via g (t _)

theorem pair {N : Shell Y}
    (h : Revolves (M.tensor M) (a ▷ₐ X - X ◁ₐ a))
    {k} (p : Peel M N k) :
    Revolves (M.tensor N) (a ▷ₐ Y - X ◁ₐ k a) := by
  obtain ⟨Z,S,e,g,t⟩ := p
  refine (h.right S).via
    ((Align.assoc ..).trans ((Align.refl M).tensor g)) ?_
  change _ ≫ₐ (tAssoc X X Z).hom ≫ₐ X ◁ₐ e.hom =
    ((tAssoc X X Z).hom ≫ₐ X ◁ₐ e.hom) ≫ₐ _
  rw [sub_tMap,Mor.sub_seq,Mor.seq_sub]
  congr 1
  · rw [← Mor.seq_assoc,tAssoc_nat,tMap_aid,Mor.seq_assoc,Mor.seq_assoc]
    rw [← tMap_seq,← tMap_seq]
    simp
  · rw [← Mor.seq_assoc,tAssoc_nat,Mor.seq_assoc,Mor.seq_assoc,← wl_seq,t,wl_seq]

end Revolves

variable [Compatible A] {r : A.Radix} {ι : Type} {p : ℕ}
  (q : Button r ι p)

theorem start_rev : Revolves q.W q.g.hom :=
  ⟨q.g,⟨onN q.S.hom,onN q.S.inv⟩,rfl⟩

theorem start_diff :
    Revolves (q.W.tensor q.W) (q.g.hom ▷ₐ q.Vg - q.Vg ◁ₐ q.g.hom) := by
  let e := q.diffuse.iso
  refine ⟨A.nGen.iso e,⟨onN e.hom,onN e.inv⟩,?_⟩
  change A.nGen.map (_ - _) = _
  rw [AF.map_sub]
  -- nGen morphism tensor
  have m (f g : Mor q.V q.V) :
      A.nGen.map (f ⊗ₐ g) = A.nGen.map f ⊗ₐ A.nGen.map g :=
    q.W.map_tensor q.W q.W q.W (A.nObj.map f) (A.nObj.map g)
  rw [m,m,AF.map_aid]
  rfl

/-- A slot product with commuting slot assignments and peels. -/
structure Slots (Y : Type) where
  E : A.G
  car : Shell E
  neutral : car.bundle.Neutral
  pos : 0 < len A.G E
  put : Y → (Mor q.Vg q.Vg →+* Mor E E)
  peel (y) : Peel q.W car (put y)
  cross {y z} (h : y ≠ z) (a b) : Commute (put y a) (put z b)
  diff {y z} (h : y ≠ z) :
    Revolves car (put y q.g.hom - put z q.g.hom)

theorem slots (n : ℕ) : Nonempty (Slots q (Fin n)) := by
  induction n with
  | zero => exact ⟨{
      E := q.Vg
      car := q.W
      neutral := A.neutral_ofN q.V
      pos := q.pos
      put := Fin.elim0
      peel y := y.elim0
      cross {y} := y.elim0
      diff {y} := y.elim0
    }⟩
  | succ n h =>
    obtain ⟨s⟩ := h
    let E := q.Vg ⊗ₒ s.E
    let u := (tRight s.E).endHom q.Vg
    let v := (tLeft q.Vg).endHom s.E
    let w : Fin (n+1) → (Mor q.Vg q.Vg →+* Mor E E) :=
      Fin.cases u (fun y => v.comp (s.put y))
    have cross (a b) : Commute (u a) (v b) := by
      change q.Vg ◁ₐ b ≫ₐ a ▷ₐ s.E = a ▷ₐ s.E ≫ₐ q.Vg ◁ₐ b
      simp [← tMap_seq]
    refine ⟨{
      E := E
      car := q.W.tensor s.car
      neutral := (A.neutral_ofN q.V).tensor s.neutral
      pos := by unfold E; rw [len_tObj]; exact mul_pos q.pos s.pos
      put := w
      peel := Fin.cases (Peel.first ..) (fun y => (s.peel y).left _)
      cross := ?_
      diff := ?_
    }⟩
    · intro y z
      cases y using Fin.cases <;> cases z using Fin.cases <;> intro h a b
      · exact (h rfl).elim
      · exact cross ..
      · exact (cross ..).symm
      · exact (s.cross (fun e => h (congrArg _ e)) a b).map v
    · intro y z
      cases y using Fin.cases <;> cases z using Fin.cases <;> intro h
      · exact (h rfl).elim
      · exact (start_diff q).pair (s.peel _)
      · rw [← neg_sub]
        exact ((start_diff q).pair (s.peel _)).neg
      · rename_i y z
        change Revolves _ (v _ - v _)
        rw [← map_sub]
        exact (s.diff (fun e => h (congrArg _ e))).left _

namespace Slots

variable {q} {I : Type} (s : Slots q I)

abbrev turn (i : I) := s.put i q.g.hom

theorem turn_comm (i j) : Commute (s.turn i) (s.turn j) := by
  by_cases h : i = j
  · subst i; exact Commute.refl _
  · exact s.cross h ..

theorem comm_put (i : I) {a} (h : Commute q.g.hom a) (j) :
    Commute (s.turn j) (s.put i a) := by
  by_cases e : j = i
  · subst j; exact h.map _
  · exact s.cross e ..

/-- Commutative slot algebra by double centralizer, requiring its
elements integral on the slot lattice. -/
def plane : Subalgebra ℚ (Mor s.E s.E) where
  carrier := {x | s.car.form.Integral s.car.form x ∧
    ∀ a, (∀ i, Commute (s.turn i) a) → Commute x a}
  add_mem' hx hy := ⟨hx.1.add hy.1,fun a h => (hx.2 a h).add_left (hy.2 a h)⟩
  mul_mem' hx hy := ⟨hy.1.seq hx.1,fun a h => (hx.2 a h).mul_left (hy.2 a h)⟩
  algebraMap_mem' t := by
    refine ⟨?_,fun a _ => Algebra.commutes ..⟩
    rw [Algebra.algebraMap_eq_smul_one,Mor.one_def]
    refine (Shell.integral ..).mpr ⟨t • aid _,?_⟩
    change (Frame.iso s.car).inv ≫ₐ A.η.map _ ≫ₐ (Frame.iso s.car).hom = _
    rw [AF.map_qsmul,AF.map_aid,Mor.qsmul_seq,Mor.seq_qsmul,
      Mor.aid_seq,IsoA.inv_hom]

instance : CommRing s.plane where
  __ := (inferInstance : Ring s.plane)
  mul_comm x y := Subtype.ext (x.property.2 _ (fun i =>
    (y.property.2 _ (fun j => s.turn_comm j i)).symm)).eq

theorem ready (i) : Revolves s.car (s.turn i) :=
  (start_rev q).slot (s.peel i)

def token (i : I) : s.plane := ⟨s.turn i,by
  obtain ⟨_,h,e⟩ := s.ready i
  exact ⟨e ▸ h.hom, fun _ h => h i⟩⟩

theorem unit (x : s.plane) (g : Revolves s.car x.val) : IsUnit x := by
  obtain ⟨x,h⟩ := x
  change Revolves s.car x at g
  obtain ⟨e,k,rfl⟩ := g
  let u : (Mor s.E s.E)ˣ := ⟨_,_,e.inv_hom,e.hom_inv⟩
  let y : s.plane := ⟨e.inv,k.inv,fun a p => Commute.units_inv_left (u:=u) (h.2 _ p)⟩
  exact ⟨⟨_,y,Subtype.ext e.inv_hom,Subtype.ext e.hom_inv⟩,rfl⟩

def letter (i : I) : (s.plane)ˣ := (s.unit (s.token i) (s.ready i)).unit

theorem sep (i j) (h : i ≠ j) : IsUnit ((s.letter i : s.plane) - s.letter j) :=
  s.unit _ (s.diff h)

end Slots

end OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Cart
