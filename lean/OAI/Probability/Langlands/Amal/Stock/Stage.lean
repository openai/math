module

public import OAI.Probability.Langlands.Amal.Stock.Joint
import OAI.NumberTheory.Langlands.Ctx.ShapeBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Building the stage
-/



noncomputable section

namespace OAI.Probability.Langlands.Amal

open scoped NumberTheory.Langlands.Ac
namespace Stock

open NumberTheory.Langlands

open Slots Alg

variable {Λ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ ℕ
local notation "Rtr" => Rotor Λ

variable [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
local notation "K" => Cube S A


variable {W : World A} (s : Stock Λ W)
variable {E : Set (Cube (Slots Λ ℕ) A)} (w : Witness E)

open Ctx Bridge
variable {v : Ctx Bool} (i : v.pos → ℕ)

def Fresh : Prop := Function.Injective (fun p => (v.lab p,i p))

def band (k : ℕ) : Bool → Set ℕ
  | false => {Grid.row k}
  | true => Set.range (Grid.col k)

theorem band_unique {k l x b c} (h : x ∈ band k b) (g : x ∈ band l c) :
    (b,k) = (c,l) := by
  cases b <;> cases c
  · exact Prod.ext rfl (Grid.row.injective (Eq.trans (Eq.symm h) g))
  · have h' : x = Grid.row k := h
    exact (Grid.apart k l (h' ▸ g)).elim
  · have g' : x = Grid.row l := g
    exact (Grid.apart l k (g' ▸ h)).elim
  · by_contra ne
    exact Set.disjoint_left.mp (Grid.col_apart (fun e => ne (Prod.ext rfl e))) h g

def palette : Set ℕ := {x | ∃ p, x ∈ band (i p) (v.lab p)}

theorem cover (e : edge.Emb v) : Set.range (cellAt (coords i e)) ⊆ palette i := by
  rw [cellAt,Grid.range_cell]
  rintro x (h|h)
  · exact ⟨e (.inl ()),by rw [e.lab]; exact h⟩
  · exact ⟨e (.inr ()),by rw [e.lab]; exact h⟩

abbrev sockets := Bridge.obj (tUnit A) w.D

def peg (a : ℕ → Mor w.D w.D) (k : ℕ) : (b : Bool) → Mor (sockets w b) (sockets w b)
  | false => aid _
  | true => a k

def op (x : S) (a : ℕ → Mor w.D w.D) (k : ℕ) :
    (b : Bool) → Mor (s.loomObj w b) (s.loomObj w b)
  | false => s.row.act (x.row (Grid.row k))
  | true => s.col.act (read (Grid.col k) x) ⊗ₐ a k

local notation "X" => v.eval (sockets w)
local notation "Y" => v.eval (s.loomObj w)

def pegs (a : ℕ → Mor w.D w.D) : Mor X X :=
  v.shape.map (fun p => peg w a (i p) (v.lab p))

def ops (x : S) (a : ℕ → Mor w.D w.D) : Mor Y Y :=
  v.shape.map (fun p => s.op w x a (i p) (v.lab p))

theorem rig (hi : Fresh i) :
    len A X = 1 ∧ ∃ (T : Env S A) (g : IsoA Y (T.obj ⊗ₒ X)), Env.IID s.row (palette i) T ∧
      ∀ x a, s.ops w i x a ≫ₐ g.hom = g.hom ≫ₐ T.act x ⊗ₐ pegs w i a := by
  induction v using Ctx.induction with
  | one =>
    rw [show palette i = ∅ from Set.eq_empty_iff_forall_notMem.mpr (by rintro _ ⟨p,_⟩; cases p)]
    exact ⟨len_tUnit A,_,(tRUnit _).symm,Env.iid_idle s.iid.base _ (len_tUnit A),
      fun _ _ => tRUnit_inv_nat _⟩
  | leaf b =>
    have e : palette i = band (i ()) b := Set.ext fun _ =>
      ⟨by rintro ⟨⟨⟩,h⟩; exact h,fun h => ⟨(),h⟩⟩
    rw [e]; cases b
    · exact ⟨len_tUnit A,_,(tRUnit _).symm,Env.iid_project s.iid.base _,
        fun _ _ => tRUnit_inv_nat _⟩
    · exact ⟨w.norm,s.col.pull (Slots.read (Grid.col (i ()))),.refl _,s.iid.read _,fun _ _ =>
        (Mor.seq_aid _).trans (Mor.aid_seq _).symm⟩
  | pair u v ih jh =>
    let j : u.pos → ℕ := fun p => i (.inl p)
    let k : v.pos → ℕ := fun p => i (.inr p)
    obtain ⟨l,T,g,t,m⟩ := ih j (fun _ _ h => Sum.inl.inj (hi h))
    obtain ⟨r,U,f,s',n⟩ := jh k (fun _ _ h => Sum.inr.inj (hi h))
    have dis : Disjoint (palette j) (palette k) := Set.disjoint_left.mpr (by
      rintro _ ⟨p,h⟩ ⟨q,h'⟩
      have xe : (Sum.inl p : (u.pair v).pos) = .inr q := hi (band_unique h h')
      cases xe)
    have e : palette i = palette j ∪ palette k := by
      ext
      constructor
      · rintro ⟨(p|p),h⟩
        · exact .inl ⟨p,h⟩
        · exact .inr ⟨p,h⟩
      · rintro (⟨p,h⟩|⟨p,h⟩)
        · exact ⟨.inl p,h⟩
        · exact ⟨.inr p,h⟩
    rw [e]
    refine ⟨by rw [Ctx.eval_pair,len_tObj,l,r,one_mul],_,(g.tensor f).trans (shuttle ..),
      t.tensor s' dis,fun x a => ?_⟩
    change s.ops w j x a ⊗ₐ s.ops w k x a ≫ₐ _ = _
    rw [IsoA.trans_hom,IsoA.tensor_hom,← Mor.seq_assoc,tMap_seq_tMap,m,n,← tMap_seq_tMap,
      Mor.seq_assoc,shuttle_nat,Mor.seq_assoc]
    rfl

def chair (e : edge.Emb v) : (leaf true).Emb v :=
  (Emb.inr ..).trans e

def seat (e : edge.Emb v) : Port w.D X :=
  (chair e).port (sockets w)

def spot (j : ℕ) (a : Mor w.D w.D) (k : ℕ) : Mor w.D w.D :=
  if k = j then a else aid _

variable (hi : Fresh i)

include hi in
omit [TensorMeasured A] in
theorem seat_send (e : edge.Emb v) (a) :
    send (seat w e) a = pegs w i (spot w (coords i e).2 a) := by
  refine send_emb (sockets w) (chair e) (fun _ => a) _ ?_ ?_
  · rintro ⟨⟩
    rw [(chair e).lab]
    exact heq_of_eq (ite_eq_left rfl)
  · intro p hp
    cases h : v.lab p
    · rfl
    · apply ite_eq_right
      intro k
      apply hp
      refine ⟨(),hi (Prod.ext ?_ k.symm)⟩
      exact ((chair e).lab ()).trans h.symm

omit [TensorMeasured A] in
private theorem spot_comm (j k : ℕ) (h : j ≠ k) (a d : Mor w.D w.D) (l b) :
    peg w (spot w j a) l b ≫ₐ peg w (spot w k d) l b =
      peg w (spot w k d) l b ≫ₐ peg w (spot w j a) l b := by
  cases b
  · rfl
  · by_cases e : l = j
    · simp [peg,spot,e,h]
    · simp [peg,spot,e]

include hi in
omit [TensorMeasured A] in
theorem compatible (e f : edge.Emb v) : w.Compatible (seat w e) (seat w f) := by
  by_cases h : (coords i e).2 = (coords i f).2
  · have he : chair e = chair f :=
      Emb.ext (by
        rintro ⟨⟩; exact hi (Prod.ext (((chair e).lab _).trans ((chair f).lab _).symm) h))
    left; rw [seat,he]; rfl
  · right
    intro a d
    rw [seat_send w i hi, seat_send w i hi,pegs,pegs,← Shape.map_seq,← Shape.map_seq]
    simp_rw [spot_comm w _ _ h]

def pairLeg (x : S) (a : Mor w.D w.D) : (p : edge.pos) →
    Mor (s.loomObj w (edge.lab p)) (s.loomObj w (edge.lab p))
  | .inl _ => s.row.act (x.row 0)
  | .inr _ => s.rest.act x ⊗ₐ a

theorem op_idle (k : ℕ) (b : Bool) (x : S) (a : ℕ → Mor w.D w.D)
    (h : ∀ j ∈ band k b, x.row j = 1)
    (ha : b = true → a k = aid _) :
    s.op w x a k b = aid _ := by
  cases b
  · rw [op,h _ rfl,Env.one]
  · have : read (Grid.col k) x = 1 := Slots.ext fun l => h _ ⟨l,rfl⟩
    rw [op,this,Env.one,ha rfl,tMap_aid]

theorem edge_row (ij : ℕ × ℕ) (x : S) :
    (color (cellAt ij) x).row (Grid.row ij.1) = x.row 0 :=
  row_color (cellAt ij) x 0

theorem edge_col (ij : ℕ × ℕ) (x : S) :
    read (Grid.col ij.2) (color (cellAt ij) x) = read Grid.tail x :=
  Slots.ext fun l => row_color (cellAt ij) x (l+1)

include hi in
theorem ops_place (e : edge.Emb v) (x : S) (a : Mor w.D w.D) :
    Bridge.place (s.row.act (x.row 0) ⊗ₐ (s.rest.act x ⊗ₐ a)) e =
      s.ops w i (color (cellAt (coords i e)) x) (spot w (coords i e).2 a) := by
  let ij := coords i e
  rw [place_send]
  refine send_emb (s.loomObj w) e (s.pairLeg w x a) _ ?_ ?_
  · rintro (⟨⟩|⟨⟩) <;> rw [e.lab] <;> apply heq_of_eq
    · change s.row.act ((color (cellAt ij) x).row (Grid.row ij.1)) = _
      rw [edge_row]; rfl
    · change s.col.act (read (Grid.col ij.2) (color (cellAt ij) x)) ⊗ₐ spot w ij.2 a ij.2 = _
      rw [edge_col,spot,ite_eq_left rfl]; rfl
  · intro p hp
    have h (z : edge.pos) : (edge.lab z,i (e z)) ≠ (v.lab p,i p) :=
      fun k => hp ⟨z,hi (by dsimp only; rw [e.lab]; exact k)⟩
    apply op_idle
    · intro j hj
      apply row_out_color
      rw [cellAt,Grid.range_cell]
      rintro (g|g)
      · exact h (.inl ()) (band_unique g hj)
      · exact h (.inr ()) (band_unique g hj)
    · intro t
      exact ite_eq_right (fun k => h (.inr ()) (Prod.ext t.symm k.symm))

public theorem stage (h : Function.Injective (fun p => (v.lab p,i p))) :
    Nonempty (s.Stage w i) := by
  obtain ⟨l,T,g,hT,m⟩ := s.rig w i h
  refine ⟨X,l,seat w,compatible w i h,palette i,cover i,T,hT,g,fun e k => ?_⟩
  change Bridge.place (s.row.eval (.id A) (s.rest.fold (Slots.project 0) (w.wave k))) e
      ≫ₐ g.hom = g.hom ≫ₐ
        T.eval (.id A) (relay (seat w e) (Alg.push (color (cellAt (coords i e))) (w.wave k)))
  rw [place_send]
  induction w.wave k using Alg.ind with
  | add _ _ u v =>
    rw [Env.fold_add,Env.eval_add,send_add,push_add,map_add,Env.eval_add,
      Mor.add_seq,u,v,Mor.seq_add]
  | atom x a =>
    rw [Env.fold_atom,Env.eval_atom,project_apply,push_atom,relay_atom,Env.eval_atom,
      seat_send w i h,← place_send]
    change Bridge.place (s.row.act (x.row 0) ⊗ₐ (s.rest.act x ⊗ₐ a)) e ≫ₐ _ = _
    rw [s.ops_place w i h]; exact m ..

end Stock
end OAI.Probability.Langlands.Amal
