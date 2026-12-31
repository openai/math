module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Visor
public import OAI.NumberTheory.Langlands.Matinee
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Hall

/-!
# Visors of a matinee

A scalar slot gives an actual visor of the generic screen. Its
specialization, the aperture, similarly gives a visor of the window
screen. We deduce an important property:

**The static aperture plate**, obtained by meeting the aperture with a
static cut, is exactly the specialization of the corresponding static
draw on the generic slot. And these plates preserve inf and sup.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

/-- Send a visor along a beam. -/
def Beam.sendVisor {S : Static} {X Y : Screen S} (f : Beam X Y) (V : Visor X) : Visor Y where
  shade A := f.cut (V.shade A)
  push_shade p := by rw [← f.cut_push, V.push_shade]

namespace Seat

open ArithmeticIntersections OrderDual

variable {R : Arith} {K : Sky} {S : Static}
variable (k : Seat R K) (M : MountOp S R) (w : ℝ) (p : Nat.Primes) (a b : ℝ)

/-- A matinee on the tape window. -/
abbrev SetUp := M.Matinee (k.t.T w) (k.P.spec p) a b

variable {M w} {A : Alphabet}

def slotVisor (L : M.Lobby (k.t.T w)) (F : Profile K.G) : Visor L.gen where
  shade A := L.raw.symm (k.slot (M.r.tile A) w F)
  push_shade f := by
    apply L.raw.injective
    rw [L.raw_push, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    rw [slot, ofDual_toDual, ← Sb.tensor_top, M.r.weave_tensor, M.r.pass_top, Sb.tensor_top]
    rfl

theorem raw_slotVisor (L : M.Lobby (k.t.T w)) (F : Profile K.G) (A) :
    L.raw ((k.slotVisor L F).shade A) = k.slot (M.r.tile A) w F :=
  L.raw.apply_symm_apply _

namespace SetUp

variable {k p a b} (T : k.SetUp M w p a b)

def aperVisor (F : Profile K.G) : Visor T.win :=
  T.beam.sendVisor (k.slotVisor T.toLobby F)

theorem show_sp (x : T.gen.Cut A) :
    T.winRaw (T.beam.cut x) = k.sp (M.r.tile A) w p a b (T.raw x) :=
  T.winRaw_beam _

theorem show_st (x : S.Cut A) :
    T.winRaw (T.win.st x) =
      k.sp (M.r.tile A) w p a b (k.st (M.r.tile A) w (toDual (M.trait x))) := by
  rw [← T.beam.cut_st, T.show_sp, T.raw_st]
  rfl

theorem show_aper (F : Profile K.G) (A) :
    T.winRaw ((T.aperVisor F).shade A) = k.aper (M.r.tile A) w p a b F := by
  change T.winRaw (T.beam.cut _) = _
  rw [T.show_sp, raw_slotVisor]
  rfl

end SetUp

variable (M w)

/-- Static plate on the aperture. -/
def plate (F : Profile K.G) (x : S.Cut A) : k.Acut (M.r.tile A) w p a b :=
  k.sp (M.r.tile A) w p a b (k.draw (M.r.tile A) F (toDual (M.trait x)) w)

/-- Laws of aperture-static interaction. -/
structure Silver : Prop where
  plate_bot (w a b F A) : k.plate M w p a b (A := A) F ⊥ = ⊥
  plate_top (w a b F A) :
    k.plate M w p a b (A := A) F ⊤ = k.aper (M.r.tile A) w p a b F
  plate_inf (w a b F) {A} (x y : S.Cut A) :
    k.plate M w p a b F (x ⊓ y) = k.plate M w p a b F x ⊓ k.plate M w p a b F y
  plate_sup (w a b F) {A} (x y : S.Cut A) :
    k.plate M w p a b F (x ⊔ y) = k.plate M w p a b F x ⊔ k.plate M w p a b F y
  plate_eq (w a b F) {A} (x : S.Cut A) :
    k.plate M w p a b F x = k.aper (M.r.tile A) w p a b F ⊓
      k.sp (M.r.tile A) w p a b (k.st (M.r.tile A) w (toDual (M.trait x)))

variable {k M p}

theorem SetUp.show_plate {w a b} (T : k.SetUp M w p a b) (F : Profile K.G) (x : S.Cut A) :
    T.winRaw ((T.aperVisor F).shade A ⊓ T.win.st x) = k.plate M w p a b F x := by
  change T.winRaw (T.beam.cut ((k.slotVisor T.toLobby F).shade A) ⊓ _) = _
  rw [← Visor.beam_shade_static, T.show_sp, T.raw.map_inf, raw_slotVisor, T.raw_st]
  rfl

theorem silver_of_setUp (h : ∀ w a b, Nonempty (k.SetUp M w p a b)) :
    k.Silver M p where
  plate_bot w a b F A := by
    obtain ⟨T⟩ := h w a b
    rw [← T.show_plate, T.win.st_bot, inf_bot_eq, T.winRaw.map_bot]
  plate_top w a b F A := by
    obtain ⟨T⟩ := h w a b
    rw [← T.show_plate, T.win.st_top, inf_top_eq, T.show_aper]
  plate_inf w a b F A x y := by
    obtain ⟨T⟩ := h w a b
    rw [← T.show_plate, ← T.show_plate, ← T.show_plate, T.win.st_inf,
      ← T.winRaw.map_inf, inf_inf_inf_comm _ (T.win.st x) _ (T.win.st y), inf_idem]
  plate_sup w a b F A x y := by
    obtain ⟨T⟩ := h w a b
    rw [← T.show_plate, ← T.show_plate, ← T.show_plate, Visor.shade_st_sup, T.winRaw.map_sup]
  plate_eq w a b F A x := by
    obtain ⟨T⟩ := h w a b
    rw [← T.show_plate, T.winRaw.map_inf, T.show_aper, T.show_st]

open Arith

variable [Ambient R] [Full R] [Trimmed R] [MatineeAPI]

theorem Station.setUp (s : k.Station p) (hM : M.Valid) (w a b) :
    Nonempty (k.SetUp M w p a b) :=
  MatineeAPI.matinee hM (k.t.T w) s.spec a b

theorem Station.silver (s : k.Station p) (hM : M.Valid) : k.Silver M p :=
  silver_of_setUp (s.setUp hM)

end Seat
end OAI.NumberTheory.Langlands.GaloisReciprocity
