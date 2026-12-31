module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glass
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WinWeave

/-!
# Pane and zoned visors

Every orbital mask gives a genuine visor on an aperture.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SetUp

open ArithmeticIntersections Arith OrderDual

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {M : MountOp S R}
variable {p : Nat.Primes} {w a b : ℝ} (T : k.SetUp M w p a b) {A B : Alphabet}

variable {F : Profile K.G} {L : k.Mask p} {V : Visor T.win}

/-- A zoned visor. -/
structure Viewport (F : Profile K.G) (V : Visor T.win) : Prop extends
    k.Hall p w F where
  frame (A : Alphabet) : k.Zoned (M.r.tile A) w p a b F (T.frame V A)

theorem viewport_aper (H : k.Hall p w F) : T.Viewport F (T.aperVisor F) :=
  ⟨H, fun _ => by rw [frame_aper]; exact H.zone_aper ..⟩

theorem Viewport.le {T : k.SetUp M w p a b} {V : Visor T.win} (P : T.Viewport F V) :
    V ≤ T.aperVisor F := T.via_frame fun A => by rw [frame_aper]; exact (P.frame A).1

variable [SpCylAPI]

theorem ele_push (s : k.Station p) (e : k.P.Eval p) (f : Port A B)
    {x y : T.win.Cut A} (h : e.ele (T.winRaw x) (T.winRaw y)) :
    e.ele (T.winRaw (T.win.push f x)) (T.winRaw (T.win.push f y)) := by
  have := s.spec
  rw [T.winRaw_push, T.winRaw_push, e.ele_iff, ofDual_toDual, ofDual_toDual,
    M.r.gap_weaveWin _ a b (k.P.spec p)]
  exact e.ele_iff.mp h

theorem eeq_push (s : k.Station p) (e : k.P.Eval p) (f : Port A B)
    {x y : T.win.Cut A} (h : e.eeq (T.winRaw x) (T.winRaw y)) :
    e.eeq (T.winRaw (T.win.push f x)) (T.winRaw (T.win.push f y)) :=
  ⟨T.ele_push s e f h.1, T.ele_push s e f h.2⟩

def tint (H : k.Hall p w F) (hL : k.Orbital p L) : Visor T.win where
  shade A := T.winRaw.symm (k.pane (M.r.tile A) w p a b F L)
  push_shade {A B} f := by
    apply T.winRaw.injective
    rw [OrderIso.apply_symm_apply]
    refine (k.P.place p).eq_of_eeq fun e => Place.Eval.eeq.trans ?_
      (H.pane_spec _ _ _ hL e).symm
    rw [← T.show_aper, ← Visor.push_shade _ f]
    apply T.eeq_push H.stop e f
    rw [show_aper, OrderIso.apply_symm_apply]
    exact H.pane_spec _ _ _ hL e

@[simp] theorem frame_tint (H : k.Hall p w F) (hL : k.Orbital p L) (A) :
    T.frame (T.tint H hL) A = k.pane (M.r.tile A) w p a b F L :=
  T.winRaw.apply_symm_apply _

namespace Viewport

variable {T} (P : T.Viewport F V)

/-- Piece of a zoned visor on an orbital mask. -/
def shard (hL : k.Orbital p L) : Visor T.win :=
  V ⊓ T.tint P.toHall hL

variable (hL : k.Orbital p L)

@[simp] theorem frame_shard (A) :
    T.frame (P.shard hL) A = T.frame V A ⊓ k.pane (M.r.tile A) w p a b F L := by
  rw [shard, frame_inf, frame_tint]

theorem shard_le : P.shard hL ≤ V := inf_le_left

theorem shard_pane (A) :
    T.frame (P.shard hL) A ≤ k.pane (M.r.tile A) w p a b F L := by
  rw [frame_shard]; exact inf_le_right

theorem glass_shard (x : V.screen.Cut A) :
    T.glass (P.shard hL) ((Visor.res (P.shard_le hL)).cut x) =
      T.glass V x ⊓ k.pane (M.r.tile A) w p a b F L := by
  rw [T.glass_res, P.frame_shard, inf_comm, ← inf_assoc, inf_eq_left.mpr (T.in_frame ..)]

end Viewport
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SetUp
