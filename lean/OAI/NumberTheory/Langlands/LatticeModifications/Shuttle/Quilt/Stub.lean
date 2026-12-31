module
import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Silk
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Twirl

/-!
# Cash linked at a bank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac

open Filter Topology Supply PIT Matches Month _root_.CategoryTheory

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

section

open Filler

variable {p q : Post M} {s : Station I}

private lemma cash_bill (h : ∀ i, (v.lamp i).Balanced) (f : Tape M p q)
    (n : Tape.Neutral s v.lamp f) :
    Tendsto (fun i => bill ((weave v f i).eval)) s.U.f (𝓝 0) := by
  have w (i) (X) : (v.lamp i).ν X = len _ X := by
    have e : (v.lamp i).deep X = ⊥ := by simp [Lamp.deep, (h i).dark]
    rw [Lamp.ν,(h i).factor,e,one_mul]
    simpa using (len _).sb_add_quot (⊥ : Sb X)
  have t := n.1.add n.2
  rw [zero_add] at t
  apply t.congr
  intro i
  rw [w,w,weave_eval]
  unfold bill miss
  congr 1
  · erw [eq_sub_iff_add_eq,Length.rk_eq_quot_ker]
    exact (len _).sb_add_quot _
  · rw [eq_sub_iff_add_eq,add_comm]
    exact (len _).sb_add_quot _

/-- A coupon (at packet x). -/
structure Stub (U : UFrame I) (v : Viewer M) (x : Post M) (r : Region M) where
  face : Link v (origin M) x
  bank : ∀ᶠ i in U.f, Banked (v.lamp i).eye.store (r i) (face i)

namespace Stub

variable {x : Post M} {r : Region M}

def Pays (u : Stub U v x r) (p : Post M) :=
  Tendsto (fun i => bill ((u.face.wl p i).eval)) U.f (𝓝 0)

lemma fill [Filler.Law] (h : Aboard s v.lamp) (b : ∀ i, (v.lamp i).Balanced)
    (a : Feathery s x) (k : ∀ᶠ i in s.U.f, (M.bench i).S.Bank (r i)) :
    ∃ u : Stub s.U v x r, ∀ p, Context s x p → u.Pays p := by
  obtain ⟨w,t,g⟩ := Filler.Law.cash h b a k
  let u : Stub s.U v x r := ⟨weave v w,weave_bank g⟩
  refine ⟨u,fun p c => (cash_bill b _ (t p c)).congr (fun i => ?_)⟩
  have e : weave v (toll x p w) i = u.face.wl p i :=
    silk_wl (v.lamp i).eye (w.val i) (p i)
  rw [e]

variable (u : Stub U v x r)

abbrev right (v : Viewer M) (p : Post M) (i : I) :=
  (Twirl.perm (M.R i) (v.lamp i).eye.active (.right (p i))).symm

def add (p : Post M) : Link v p (p.mul x) :=
  fun i => (right v p i).hom.seq (u.face.wl p i)

lemma bank_add (p : Post M) :
    ∀ᶠ i in U.f, Banked (v.lamp i).eye.store (r i) (u.add p i) :=
  u.bank.mono fun i k => (banked_back (.right (p i))).seq (k.wl _)

lemma add_nat {r' : Region M} {f : Link v p q} (d : ∀ᶠ i in U.f,
      Disjoint (r' i) (r i))
    (k : ∀ᶠ i in U.f, Banked (v.lamp i).eye.store (r' i) (f i)) :
    ∀ᶠ i in U.f, (f i).seq (u.add q i) =
      (u.add p i).seq ((f i).wr (x i)) := by
  filter_upwards [d,u.bank,k] with i e a b
  have m : (f i).seq (right v q i).hom =
      (right v p i).hom.seq ((f i).wr (origin M i)) :=
    (right v p i).symm.inv_square (right v q i).symm (PktPerm.right_nat _)
  dsimp only [add,Link.wl]
  rw [← Mat.seq_assoc,m,Mat.seq_assoc,Mat.seq_assoc]
  exact congrArg _ ((b.commute a e).interchange)

lemma add_wr (p y : Post M) (h : u.Pays (p.mul y)) :
    Tendsto (fun i => bill (((u.add p i).wr (y i)).eval)) U.f (𝓝 0) := by
  refine h.congr fun i => ?_
  dsimp only [add,Link.wl]
  rw [Mat.wr_seq]
  exact ((((right v p i).wr (y i)).pre _).trans
    (Twirl.snake (u.face i) (p i) (y i))).symm

lemma add_wl (p y : Post M) (h : u.Pays (y.mul p)) :
    Tendsto (fun i => bill (((u.add p i).wl (y i)).eval)) U.f (𝓝 0) := by
  refine h.congr fun i => ?_
  dsimp only [add,Link.wl]
  rw [Mat.wl_seq]
  symm
  exact (((right v p i).wl (y i)).pre _).trans
    (Twirl.perm_same _ _ (PktPerm.assoc_right (y i) (p i) (u.face i))).symm

end Stub
end
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
