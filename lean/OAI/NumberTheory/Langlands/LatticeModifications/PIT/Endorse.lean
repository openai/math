module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Peer
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
public import OAI.NumberTheory.Langlands.LatticeModifications.Payload
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-!
# Endorsements are year-local
On motion labels the order predicate tolerates changing all data
off an eventually-large set. Thus licensed schedules are approved.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Cube Filter Topology
open scoped Ac
variable {I D ι : Type} {M : Machine I} {s : Station I}
    {n : ℕ} {q q' : Motion M n}
    {Y : Fin n → I → Tokens}

namespace Ensign

structure Frame (Y : Fin n → I → Tokens) (M : Machine I) (i : I) where
  q : Hop M i n
  val : ∀ j, (M.bench i).Arr q.ped (M.V i (Y j i) ⊗ₒ q.ped)

abbrev Ops (Y : Fin n → I → Tokens) (q : Motion M n) :=
  ∀ j, Op (Y j) (ped q)

def frame (f : Ops Y q) (i : I) : Frame Y M i :=
  ⟨q i, fun j => (f j).val i⟩

theorem transfer (e : ∀ᶠ i in s.U.f, q i = q' i) (f : Ops Y q) :
    ∃ g : Ops Y q', ∀ᶠ i in s.U.f, frame f i = frame g i := by
  let X (i) (r : Hop M i n) :=
    ∀ j, (M.bench i).Arr r.ped (M.V i (Y j i) ⊗ₒ r.ped)
  have ex : ∀ᶠ i in s.U.f, ∃ g : X i (q' i), frame f i = ⟨q' i,g⟩ := by
    filter_upwards [e] with i v
    rw [← v]
    exact ⟨_,rfl⟩
  let (i : I) : Nonempty (X i (q' i)) := ⟨fun _ => 0⟩
  obtain ⟨g,u⟩ := s.U.eventually_exists.mp ex
  exact ⟨fun j i => g i j,u⟩

namespace Frame

variable {i : I} (r : Frame Y M i) {p : Lamps M}

def car (j) : Car (M.R i) (M.bench i).A (deg (Y j i)) r.q.ped r.q.ped :=
  Car.mk (r.val j ≫ₐ (M.bench i).F.map (tBraid _ _).hom)

def does (v : Viewer M) :=
  ∀ a b (e : Edge a b), ∃ h : deg (Y e.step.choose i) = r.q.gain b - r.q.gain a,
    r.q.act (v.mask i) e.le = (r.car e.step.choose).regrade h

def act (p : Lamps M) (j A B) :=
  (p i).eye.map (Payload.act (M.bench i).A (r.val j) ((M.book i).mul A (Y j i) B))

def pay (j) (P Q : Plate p) (A B : Tokens) (a b : Slip M i) :=
  ((r.act p j A B).push (P.signedWr i A a r.q.ped)).defect
    (Q.signedWr i B b r.q.ped)

def debt (P Q : Vtx n → Plate p) (A : Vtx n → Tokens) (a : Vtx n → Slip M i) (k : ℕ) :=
  gap _ (fun v w e => r.act p e.step.choose (A v) (A w))
    (fun v => (P v).signedWr i (A v) (a v) r.q.ped)
    (fun v => (Q v).signedWr i (A v) (a v) r.q.ped)
    k

end Frame
end Ensign

open Ensign

variable [AddCommGroup D] {h : Heading D ι} {v : Viewer M}
    {d : Duplex v.lamp D} {fee : Entry I D} {l : Range I}

omit [AddCommGroup D] in
theorem Small.reframe {p : Lamps M} {m} {X X' : ∀ i, (p i).C}
    (r : Small s p m X) (e : ∀ᶠ i in s.U.f, X i = X' i) :
    Small s p m X' := by
  apply Tendsto.congr' _ r
  filter_upwards [e] with i u
  rw [u]

theorem Endorsed.reframe (r : Endorsed s l v d h fee q)
    (e : ∀ᶠ i in s.U.f, q i = q' i) :
    Endorsed s l v d h fee q' := by
  obtain ⟨Y,u,a,z,f,p,t⟩ := r
  obtain ⟨g,b⟩ := transfer e f
  refine ⟨Y,⟨u.nonneg,u.approaches,u.disj,u.pay,?_⟩,a,z,g,?_,⟨t.raises,?_,?_⟩⟩
  · filter_upwards [u.gain,e] with i k w
    rw [← w]; exact k
  · filter_upwards [p,b] with i k w
    change (frame g i).does v
    rw [← w]; exact k
  · intro x y k j c A m hA o fit r v ur uv
    apply Small.reframe (t.pay k j c A m hA o fit r v ur uv)
    filter_upwards [b] with i w
    exact congrArg (fun g => Frame.pay g j (d.cut y c) (d.cut (y+fee.yaw) c)
      (A i) (A i ∪ Y j i) (r i) (v i)) w
  · intro x y k A m hA o fit r ur n
    apply Small.reframe (t.cube x y k A m hA o fit r ur n)
    filter_upwards [b] with i w
    exact congrArg (fun g => Frame.debt g (fun v => d.hi (y + level v • fee.yaw))
      (fun v => d.lo (y + level v • fee.yaw))
      (fun v => A i ∪ fill Y v i) (r i) n) w

theorem Schedule.Licensed.approves {o : Office M D} {p : Schedule M D}
    (r : p.Licensed s h o) :
    o.Approves s s.Open h (p.orders s) where
  motion fee q h := by
    obtain ⟨q',⟨Y,u,a,f,k,b⟩,e⟩ := h
    refine Endorsed.reframe ?_ (e.mono fun _ h => h.symm)
    refine ⟨Y,u,a.usage.toAllowed,⟨a.usage.spare.roleSpare,a.usage.regular⟩,
      fun j => Op.ofStep (f j),?_,r fee f a b⟩
    filter_upwards [k] with i h v w e
    obtain ⟨d,q⟩ := h v w e
    exact ⟨d,q _⟩
  fired _ _ _ _ := False.elim
  apart _ := False.elim

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
