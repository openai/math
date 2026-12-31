module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glass
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Good.DeckOps

/-!
# Slot beam in a setup

A good deck reads slot cuts as an exact beam to the generic slot visor.
Specialize, then crop to any visor within that aperture, to get the beam of
physical specializations.

This file includes a builder for exact beams.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Beam

variable {S : Static} {X Y : Screen S}

structure ExactMap (f : {A : Alphabet} → X.Cut A → Y.Cut A) : Prop where
  inf {A} (x y : X.Cut A) : f (x ⊓ y) = f x ⊓ f y
  sup {A} (x y : X.Cut A) : f (x ⊔ y) = f x ⊔ f y
  bound (A) : ∃ c, 0 ≤ c ∧ RankBound (@f A) c
  push {A B} (p : Port A B) (x : X.Cut A) : f (X.push p x) = Y.push p (f x)
  st {A} (d : S.Cut A) : f (X.st d) = Y.st d

variable {f : {A : Alphabet} → X.Cut A → Y.Cut A}

def ExactMap.toBeam (h : ExactMap f) : Beam X Y where
  cut := f
  monotone {_} := fun _ _ e => inf_eq_left.mp (by rw [← h.inf, inf_eq_left.mpr e])
  bound := h.bound
  cut_push := h.push
  cut_st := h.st
  cut_box _ _ _ := by rw [h.inf, h.push, h.push, h.st]
  cut_hull _ _ _ := by rw [h.sup, h.push, h.push, h.st]

@[simp] theorem ExactMap.cut (h : ExactMap f) {A} (x : X.Cut A) :
    h.toBeam.cut x = f x := rfl

theorem ExactMap.exact (h : ExactMap f) : h.toBeam.Exact :=
  fun _ => ⟨h.inf, h.sup⟩

end Beam

namespace Seat

open ArithmeticIntersections OrderDual

variable {R : Arith} {S : Static} {K : Sky} {k : Seat R K} {M : MountOp S R}
variable {F : Surface K S} {s : Side} {D : SideDeck k M F s}
variable {w : ℝ} {X : Shape K} {A : Alphabet}

namespace SlotFilm

variable (L : M.Lobby (k.t.T w)) (hd : D.Good) (hw : (s.form X.thick).mass < w)

include hw in
def cut (x : (F.slot X).Cut A) : (k.slotVisor L (s.form X.thick)).screen.Cut A :=
  (k.slotVisor L _).castCut (L.raw.symm (D.read x w)) (by
    rw [OrderIso.symm_apply_le, raw_slotVisor, ← hd.read_top hw]
    exact hd.read_mono le_top w)

local notation "V" => k.slotVisor L (s.form X.thick)

theorem raw_cut (x : (F.slot X).Cut A) :
    L.raw ((V).raw (cut L hd hw x)) = D.read x w := L.raw.apply_symm_apply _

theorem exactMap (hs : F.SlotLaw) : Beam.ExactMap (cut L hd hw) where
  inf x y := by
    apply (V).raw_injective
    apply L.raw.injective
    rw [raw_cut, hd.read_inf_apply, Visor.raw_inf, OrderIso.map_inf, raw_cut, raw_cut]
  sup x y := by
    apply (V).raw_injective
    apply L.raw.injective
    rw [raw_cut, hd.read_sup_apply, Visor.raw_sup, OrderIso.map_sup, raw_cut, raw_cut]
  bound A := by
    apply Rack.bound_via (c := (k.t.T w).rank * (V).area)
      (L.raw.injective.comp (V).raw_injective) L.raw.map_bot
    · intro x
      rw [Function.comp_apply, L.rk_raw, Visor.rk_raw, mul_assoc]
    · have e : (L.raw ∘ (V).raw) ∘ cut L hd hw =
          fun x : (F.slot X).Cut A => D.read x w := funext (raw_cut L hd hw)
      rw [e]
      exact hd.read_bound hs w
  push p x := by
    apply (V).raw_injective
    apply L.raw.injective
    rw [raw_cut, hd.read_push, Visor.raw_push, L.raw_push, raw_cut]
    rfl
  st d := by
    apply (V).raw_injective
    apply L.raw.injective
    rw [raw_cut, hd.read_st hw, Visor.raw_st, OrderIso.map_inf, raw_slotVisor, L.raw_st]
    rfl

end SlotFilm

namespace SetUp

variable {a b : ℝ} {p : Nat.Primes} (T : k.SetUp M w p a b)
variable (hs : F.SlotLaw) (hd : D.Good) (hw : (s.form X.thick).mass < w)
variable {V : Visor T.win} (hV : V ≤ T.aperVisor (s.form X.thick))

/-- Specialize slot and restrict. -/
def input : Beam (F.slot X) V.screen :=
  ((k.slotVisor T.toLobby (s.form X.thick)).feed (V.crop.comp T.beam)
    (fun A => V.raw_injective (inf_eq_left.mpr (hV A)))).comp
      (SlotFilm.exactMap T.toLobby hd hw hs).toBeam

theorem glass_input (x : (F.slot X).Cut A) :
    T.glass V ((T.input hs hd hw hV).cut x) =
      T.frame V A ⊓ k.sp (M.r.tile A) w p a b (D.read x w) := by
  rw [input, Beam.cut_comp, Visor.cut_feed, Beam.cut_comp,
    Beam.ExactMap.cut, glass, Visor.raw_crop, OrderIso.map_inf, T.show_sp, SlotFilm.raw_cut]
  rfl

theorem res_input {U : Visor T.win} (h : U ≤ V) (x : (F.slot X).Cut A) :
    (Visor.res h).cut ((T.input hs hd hw hV).cut x) =
      (T.input hs hd hw (h.trans hV)).cut x := by
  apply T.glass_injective
  rw [glass_res, glass_input, glass_input, ← inf_assoc, inf_eq_left.mpr (T.frame_mono h A)]

include hd hw in
theorem sp_read_le (x : (F.slot X).Cut A) :
    k.sp (M.r.tile A) w p a b (D.read x w) ≤
      T.frame (T.aperVisor (s.form X.thick)) A := by
  rw [← SlotFilm.raw_cut T.toLobby hd hw x, ← T.show_sp]
  exact T.winRaw.monotone (T.beam.monotone (Visor.le_shade _ _))


theorem glass_input_full (x : (F.slot X).Cut A) :
    T.glass (T.aperVisor _) ((T.input hs hd hw le_rfl).cut x) =
      k.sp (M.r.tile A) w p a b (D.read x w) := by
  rw [glass_input, inf_eq_right.mpr (T.sp_read_le hd hw x)]

theorem size_aper (g : k.Generic) (stn : k.Station p)
    {H : Profile K.G} (h : H.mass ≤ w) :
    T.size (T.aperVisor H) = Arith.width a b * H.mass := by
  rw [size, frame_aper, aper, stn.rk_sp, g.rk_slot' h, M.r.rank_tile, mul_one]

end SetUp
end Seat
end OAI.NumberTheory.Langlands.GaloisReciprocity
