module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Panels
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Twirl

/-!
# Routing packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac



open Filter Topology Supply PIT Matches Month _root_.CategoryTheory

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

/-- A central iso at eventually all years. -/
structure Route (U : UFrame I) (v : Viewer M) (x y : Post M) where
  hom : Link v x y
  inv : Link v y x
  straight : ∀ᶠ i in U.f, (hom i).seq (inv i) = .id _ _ _
  back : ∀ᶠ i in U.f, (inv i).seq (hom i) = .id _ _ _
  bank : ∀ᶠ i in U.f, Banked (v.lamp i).eye.store ⊥ (hom i)
  reverse : ∀ᶠ i in U.f, Banked (v.lamp i).eye.store ⊥ (inv i)

namespace Route
variable {x y z x' y' z' : Post M}

def symm (a : Route U v x y) : Route U v y x :=
  ⟨a.inv,a.hom,a.back,a.straight,a.reverse,a.bank⟩

def seq (a : Route U v x y) (b : Route U v y z) : Route U v x z where
  hom i := (a.hom i).seq (b.hom i)
  inv i := (b.inv i).seq (a.inv i)
  straight := by
    filter_upwards [a.straight,b.straight] with i p q
    rw [Mat.seq_assoc,← Mat.seq_assoc (b.hom i),q,Mat.id_seq,p]
  back := by
    filter_upwards [a.back,b.back] with i p q
    rw [Mat.seq_assoc,← Mat.seq_assoc (a.inv i),p,Mat.id_seq,q]
  bank := (a.bank.and b.bank).mono fun _ h => h.1.seq h.2
  reverse := (b.reverse.and a.reverse).mono fun _ h => h.1.seq h.2

def wl (a : Route U v x y) (z : Post M) : Route U v (z.mul x) (z.mul y) where
  hom := a.hom.wl z
  inv := a.inv.wl z
  straight := by
    filter_upwards [a.straight] with i p
    dsimp only [Link.wl]
    rw [← Mat.wl_seq,p,Mat.wl_id]
    rfl
  back := by
    filter_upwards [a.back] with i p
    dsimp only [Link.wl]
    rw [← Mat.wl_seq,p,Mat.wl_id]
    rfl
  bank := a.bank.mono fun _ h => Banked.wl h _
  reverse := a.reverse.mono fun _ h => Banked.wl h _

def wr (a : Route U v x y) (z : Post M) : Route U v (x.mul z) (y.mul z) where
  hom := a.hom.wr z
  inv := a.inv.wr z
  straight := by
    filter_upwards [a.straight] with i p
    dsimp only [Link.wr]
    rw [← Mat.wr_seq,p,Mat.wr_id]
    rfl
  back := by
    filter_upwards [a.back] with i p
    dsimp only [Link.wr]
    rw [← Mat.wr_seq,p,Mat.wr_id]
    rfl
  bank := a.bank.mono fun _ h => Banked.wr h _
  reverse := a.reverse.mono fun _ h => Banked.wr h _

variable (U v) in
def perm (d : ∀ i, PktPerm (x i) (y i)) : Route U v x y where
  hom i := (d i).hom _ _
  inv i := (d i).inv _ _
  straight := .of_forall fun i => (d i).hom_inv ..
  back := .of_forall fun i => (d i).inv_hom ..
  bank := .of_forall fun _ => banked_perm _
  reverse := .of_forall fun _ => banked_back _

lemma exists_perm (d : ∀ᶠ i in U.f, Nonempty (PktPerm (x i) (y i))) :
    Nonempty (Route U v x y) := by
  classical
  exact ⟨⟨
    fun i => if h : Nonempty (PktPerm (x i) (y i)) then h.some.hom _ _ else 0,
    fun i => if h : Nonempty (PktPerm (x i) (y i)) then h.some.inv _ _ else 0,
    d.mono (fun i h => by rw [dite_eq_left h,dite_eq_left h,PktPerm.hom_inv]),
    d.mono (fun i h => by rw [dite_eq_left h,dite_eq_left h,PktPerm.inv_hom]),
    d.mono (fun i h => by rw [dite_eq_left h]; exact banked_perm _),
    d.mono (fun i h => by rw [dite_eq_left h]; exact banked_back _)⟩⟩

def Trace (a : Route U v x y) (a' : Route U v x' y')
    (f : Link v x x') (g : Link v y y') :=
  ∀ᶠ i in U.f, (a.hom i).seq (g i) = (f i).seq (a'.hom i)

section
variable {a : Route U v x y} {a' : Route U v x' y'}
variable {f : Link v x x'} {g : Link v y y'} {h : Link v z z'}

lemma Trace.symm (t : Trace a a' f g) : Trace a.symm a'.symm g f := by
  filter_upwards [a.straight,a.back,a'.straight,a'.back,t] with i p q r s e
  exact (Twirl.inv_square ⟨_,_,p,q⟩ ⟨_,_,r,s⟩ e).symm

lemma Trace.seq {b : Route U v y z} {b' : Route U v y' z'}
    (t : Trace a a' f g) (u : Trace b b' g h) :
    Trace (a.seq b) (a'.seq b') f h := by
  filter_upwards [t,u] with i p q
  dsimp only [Route.seq]
  rw [Mat.seq_assoc,q,← Mat.seq_assoc,p,Mat.seq_assoc]

lemma Trace.wl (t : Trace a a' f g) (z) :
    Trace (a.wl z) (a'.wl z) (f.wl z) (g.wl z) := by
  filter_upwards [t] with i p
  dsimp only [Route.wl,Link.wl]
  rw [← Mat.wl_seq,← Mat.wl_seq,p]

lemma wl_trace (a : Route U v x y) (h : Link v z z') :
    Trace (a.wl z) (a.wl z') (h.wr x) (h.wr y) :=
  a.bank.mono fun i e => (Mat.Commute.interchange
    (f := h i) (g := a.hom i) (fun _ _ j k => ((e j k).commute_all _).symm)).symm

lemma Trace.wr (t : Trace a a' f g) (z) :
    Trace (a.wr z) (a'.wr z) (f.wr z) (g.wr z) := by
  filter_upwards [t] with i p
  dsimp only [Route.wr,Link.wr]
  rw [← Mat.wr_seq,← Mat.wr_seq,p]

lemma wr_trace (a : Route U v x y) (h : Link v z z') :
    Trace (a.wr z) (a.wr z') (h.wl x) (h.wl y) :=
  a.bank.mono fun i e => Mat.Commute.interchange
    (g := h i) (f := a.hom i) (fun j k _ _ => (e j k).commute_all _)

end

end Route
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
