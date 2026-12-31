module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Fork
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Synchronized marked sheets

Unrestricted product support, even with negative widths.
See `Station.Fork.Sync.marked`/`marked_pair` and `.hasMass`.
Also passage of final stamps along the fork.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT
open Supply

variable {I D D' : Type} {M : Machine I}
variable {X Y Z : Station I}

theorem Marked.resetYaw {p : Sheet M.N D} {m} (a : Marked X m p) (d : D') :
    Marked X m ⟨p.box, ⟨p.tag.width, p.tag.year, d⟩⟩ where
  approaches := a.approaches
  allowed := a.allowed
  term := a.term
  regular := a.regular
  badge := a.badge
  mass := a.mass

namespace Station.Fork
variable (h : X.Fork Y Z) {r : Roles I}
include h

theorem isOpen {A} (a : X.Open A) : Z.Open A :=
  ⟨by rw [← h.U]; exact a.spare, h.lift a.regular⟩

theorem clear {p : Sheet M.N D} (a : Clear X p) : Clear Z p where
  approaches := h.approaches a.approaches
  allowed := h.allowed a.allowed
  term := h.lift a.term

theorem parcel {p} (a : Parcel M X r (p : Sheet M.N D)) :
    Parcel M Z r p where
  toClear := h.clear a.toClear
  usage := h.usage a.usage
  bound := a.bound.imp fun _ => h.lift

theorem fresh {p q : Sheet M.N D} (a : Clear X p) (b : Clear Y q) :
    Fresh Z.U p.box q.box := h.apart a.allowed b.allowed

namespace Sync
variable {h} {mx my m : I → Marker} (s : h.Sync mx my m)
include s

theorem before_left {A} (a : Allowed X.U X.K X.F A)
    (b : X.Before A (fun i => (mx i).word)) :
    Z.Before A (fun i => (m i).word) := by
  filter_upwards [s.left, s.sub, h.lift a.fits, h.lift b] with i x sub fits be
  rw [h.K] at be
  exact Face.Graft.before x sub fits be

theorem before_restrict {A} (a : Z.Before A (fun i => (m i).word)) :
    X.Before A (fun i => (mx i).word) := by
  unfold Station.Before
  rw [h.U, h.K]
  filter_upwards [a, s.sub] with i b sub
  exact b.mono (Finset.Subset.refl _) sub

theorem hasMass {a b : Batch M.N} {u v} (p : HasMass X mx a u) (q : HasMass Y my b v) :
    HasMass Z m (a.mul b) (u * v) := by
  unfold HasMass at p q
  rw [h.U] at p
  rw [h.U'] at q
  apply (p.mul q).congr'
  filter_upwards [s.unit] with i e
  rw [weight_mul]
  unfold Station.unit
  rw [e, mul_mul_mul_comm]

theorem marked [AddCommGroup D] {p q : Sheet M.N D}
    (a : Marked X mx p) (b : Marked Y my q) : Marked Z m (p * q) := by
  have l := h.clear a.toClear
  have r := h.symm.clear b.toClear
  have d := h.fresh a.toClear b.toClear
  refine ⟨l.mul r d, ((h.isOpen a.regular).union (h.symm.isOpen b.regular)).mono
     (l.clean.use_mul r.clean), ?_, ?_⟩
  · have g := s.gate (a.badge.mono fun _ x => x.2.2) (b.badge.mono fun _ x => x.2.2)
    rw [Sheet.mul_box]
    filter_upwards [s.word, s.joint, g, h.lift a.badge, h.symm.lift b.badge,
       h.lift a.allowed.fits, h.symm.lift b.allowed.fits, l.clean.cat r.clean d]
       with i e mfor gate x y xf yf ca
    refine ⟨?_, mfor, gate⟩
    rintro ⟨j, k⟩
    rw [(ca j k).2.2]
    rw [h.K] at x
    rw [h.K'] at y
    exact Face.Graft.marked x.2.1 y.2.1 e (xf.mono (p.box.subset_use i j))
       (yf.mono (q.box.subset_use i k)) (x.1 j) (y.1 k)
  · obtain ⟨_, m1⟩ := a.hasMass
    obtain ⟨_, m2⟩ := b.hasMass
    exact bounded_above (s.hasMass m1 m2)

theorem marked_pair {D'' : Type} {p : Sheet M.N D} {q : Sheet M.N D'}
    (a : Marked X mx p) (b : Marked Y my q) (d : D'') :
    Marked Z m ⟨p.box.mul q.box, ⟨p.tag.width + q.tag.width, p.tag.year + q.tag.year, d⟩⟩ :=
  (s.marked (a.resetYaw (0 : ℚ)) (b.resetYaw (0 : ℚ))).resetYaw d

end Sync

variable {tx t : Stamp M} {my : I → Marker}

namespace Sync

variable {h} (s : h.Sync tx.mark my t.mark)
include s

theorem allowed_stamp_left (a : Allowed Z.U Z.K Z.F t.text) :
    Allowed X.U X.K X.F tx.text :=
  ⟨by rw [h.U, h.K]; exact (a.mono s.sub).valid,
    h.lower (s.left.mono fun _ x => x.2.2)⟩

theorem normal_left (a : t.Normal Z)
    (w : Filter.Tendsto (fun i => X.unit tx.mark i * (M.bench i).rank (tx.aux i))
      X.U.f (nhds 1)) :
    tx.Normal X where
  allowed := s.allowed_stamp_left a.allowed
  mark := (h.lower s.left).and (s.gate_left (a.mark.mono fun _ x => x.2))
  spare := by rw [h.U]; exact a.spare.mono s.sub
  factor := w

theorem final_stamp_left (a : t.Final Z) (n : tx.Normal X) : tx.Final X :=
  ⟨n, fun A b spare => s.before_restrict (a.2 A (h.allowed b) (h.U ▸ spare))⟩

end Sync

end Station.Fork
end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
