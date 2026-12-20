module

public import OAI.NumberTheory.ShaFiniteness.Rebuild.Stock
public import OAI.NumberTheory.ShaFiniteness.Bin.Patch
public import OAI.NumberTheory.ShaFiniteness.Tape.Bridge

/-!
# Bin section maps

We work directly with input operators here, postponing renaming the
surviving gates.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Filter Topology Stage.Obj WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} [TapeTheory]

namespace FS.Bin

variable {S : FS D} (b : S.Bin)

def send (f : D.R) (v w : ℝ) : b.stockObj v ⟶ₒ b.stockObj w :=
  (S.send f (b.a + v) (b.a + w)).patch (b.denom v) (b.numer v) (b.denom w) (b.numer w)

/-- A map descending to the interval. -/
structure Descent (f : D.R) (v w : ℝ) : Prop where
  denom : (S.send f (b.a + v) (b.a + w)).map (b.denom v) ≤ b.denom w
  numer : (S.send f (b.a + v) (b.a + w)).map (b.numer v) ≤ b.numer w

theorem shift_cost {f : D.R} {v w} (h : v + f.cost D.n ≤ w) :
    b.a + v + f.cost D.n ≤ b.a + w := by
  rwa [add_assoc, add_le_add_iff_left]

variable {v w : ℝ} {f : D.R}

theorem desc_scalar (hf : f.Good D.n) (hs : f.Scalar) (hw : v + f.cost D.n ≤ w) :
    b.Descent f v w :=
  ⟨S.tape.module_sec _ _ hf hs (b.shift_cost hw),
   S.tape.module_sec _ _ hf hs (b.shift_cost hw)⟩

theorem desc_one (hw : v ≤ w) : b.Descent 1 v w :=
  b.desc_scalar Op.good_one Op.scalar_one' (D.wc_one hw)

theorem desc_pow (q) {d} (hd : 0 ≤ d) (hw : v + d ≤ w) : b.Descent (D.pow q d) v w :=
  b.desc_scalar (D.good_pow q hd) (D.scalar_pow ..) (D.wc_pow _ hd hw)

variable {b} {X Y : S.tape.Cut} {B : S.tape.Hist} {m : Move D.K S.tape.Cut}

namespace Descent

variable (h : b.Descent f v w)
include h

theorem send_eq :
    b.send f v w =
      (S.send f (b.a+v) (b.a+w)).intervalMap _ _ _ _ h.denom h.numer :=
  Hom.patch_eq h.denom h.numer

theorem integral (hf : f.Good D.n) (hw : v + f.cost D.n ≤ w) :
    (b.stock v).Integral (b.stock w) (b.send f v w) := by
  rw [h.send_eq]
  exact (S.send_integral hf (b.shift_cost hw)).intervalMap ..

theorem carries (k : b.Valid B) (hx : b.Fine X) {C} (k' : b.Valid C) (hy : b.Fine Y) :
    (b.send f v w).map (b.sect B X v) ≤ b.sect C Y w ↔
      (S.send f (b.a+v) (b.a+w)).map (S.tape.sec (B ++ b.H) X (b.a+v)) ≤
        S.tape.sec (C ++ b.H) Y (b.a+w) := by
  rw [h.send_eq,Hom.interval_map_le,k.pre_sect hx,k'.pre_sect hy]

end Descent

namespace Valid

variable (k : b.Valid B) (hx : b.Fine X)
include k hx

theorem scalar (hf : f.Good D.n) (hs : f.Scalar) (hw : v + f.cost D.n ≤ w) :
    (b.send f v w).map (b.sect B X v) ≤ b.sect B X w :=
  ((b.desc_scalar hf hs hw).carries k hx k hx).mpr
    (S.tape.module_sec _ _ hf hs (b.shift_cost hw))

theorem closed (hw : v ≤ w) :
    (b.send 1 v w).comap (b.sect B X w) = b.sect B X v := by
  apply Cut.pre_injective
  rw [(b.desc_one hw).send_eq,Hom.pre_comap,k.pre_sect hx,k.pre_sect hx,
    S.tape.prefixClosed_sec _ _ (by gcongr),inf_eq_right.mpr (sec_le_numer hx.hi ..)]

theorem reflect (hf : f.Good D.n) (hs : f.Scalar) (hne : f ≠ 0) (hw : v + f.cost D.n ≤ w) :
    b.sect B b.hi v ⊓ (b.send f v w).comap (b.sect B X w) = b.sect B X v := by
  refine le_antisymm ?_ (le_inf (b.sect_mono _ hx.hi _) ((Hom.gc ..).mp (k.scalar hx hf hs hw)))
  rw [← Cut.pre_le_pre,Cut.pre_inf,k.pre_sect b.fine_high,k.pre_sect hx,
    (b.desc_scalar hf hs hw).send_eq,Hom.pre_comap,k.pre_sect hx]
  refine le_inf (inf_le_left.trans (S.tape.sec_le_sol ..)) (inf_le_right.trans
    (inf_le_right.trans ?_))
  rw [Tape.sec,Hom.comap_inf,S.tape.comap_sat_scalar hf hs hne (b.shift_cost hw)]
  exact inf_le_right

end Valid

theorem Valid.clear (k : b.Valid (m :: B)) (hf : D.Clears m.v m.d f) (hw : v + m.cost ≤ w) :
    (b.send f v w).map (b.sect B b.hi v) ≤ b.sect (m :: B) b.hi w := by
  have c : v + f.cost D.n ≤ w := (add_le_add le_rfl hf.cost).trans hw
  rw [(b.desc_scalar hf.good hf.scalar c).carries k.tail b.fine_high k b.fine_high,
    List.cons_append]
  exact le_inf
    ((Hom.map_mono _ (S.tape.sec_le_sol ..)).trans
      (S.tape.sol_shift_clears _ hf (by linarith)))
    ((Hom.map_mono _ (S.tape.sec_le_sat ..)).trans
      (S.tape.module_sat _ hf.good hf.scalar (b.shift_cost c)))

theorem Valid.sect_bot (k : b.Valid B) (w) : b.sect B b.lo w = ⊥ := by
  rw [← len_eq_zero,k.len_sect b.fine_low,count,sub_self]

variable (b)

theorem inj_scalar (hf : f.Good D.n) (hs : f.Scalar) (hne : f ≠ 0) (hw : v + f.cost D.n ≤ w) :
    Function.Injective (b.send f v w) := by
  rw [← Hom.ker_eq_bot]
  simpa [b.sect_top,b.valid_nil.sect_bot] using b.valid_nil.reflect b.fine_low hf hs hne hw

theorem inj_one (hw : v ≤ w) : Function.Injective (b.send 1 v w) :=
  b.inj_scalar Op.good_one Op.scalar_one' one_ne_zero (D.wc_one hw)

end FS.Bin
end OAI.NumberTheory.ShaFiniteness
