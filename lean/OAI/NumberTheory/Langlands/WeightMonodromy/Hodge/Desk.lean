module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.GridPrint
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Slots

/-! # Hodge board of a station

The ring and readings from horizontal matrices (`Crew`), together with
the static ingredients for the W/E conflict. In particular choices of
approximate left inverses to p-power strings become von Neumann regular
inverses in the macro ring, with range idempotents giving actual prefix
readings via zippers.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge

open EN Sight _root_.Filter
open scoped Ac _root_.Topology

lemma map_diagConst {I R S : Type*} [DecidableEq I] [Semiring R] [Semiring S]
    (f : R →+* S) (x : R) :
    (diagConst x : Matrix I I R).map f = diagConst (f x) :=
  Matrix.diagonal_map (map_zero f)

variable [Env] {p : ℕ} [Fact p.Prime]

namespace Crew

variable {B : Blocks p} {t : Run} {J : ℕ} (C : Crew B t J)

lemma coeff_nat (n k : ℕ) :
    (k : C.Co n) = (C.socket n).castMap (.mulLeft (k : t.UnitCell p n)) := by
  have h : AddMonoidHom.mulLeft (k : t.UnitCell p n) = k • AddMonoidHom.id _ :=
    AddMonoidHom.ext fun x => by
      rw [AddMonoidHom.smul_apply]
      exact (nsmul_eq_mul k x).symm
  rw [h, map_nsmul, Socket.castMap_id, ← Mor.one_def, nsmul_eq_mul, mul_one]

lemma coeff_nil (n) : (p : C.Co n) ^ (t.s n).b = 0 := by
  have h : ((p ^ (t.s n).b : ℕ) : t.UnitCell p n) = 0 :=
    reelMod.injective (by rw [map_natCast, ZMod.natCast_self, map_zero])
  rw [← Nat.cast_pow, coeff_nat, h]
  rw [show AddMonoidHom.mulLeft (0 : t.UnitCell p n) = 0 from
    AddMonoidHom.ext fun _ => zero_mul _, map_zero]

lemma ink_z (ι : ℤ_[p] →+* AinfC p) (n) (x : ℤ_[p]) :
    C.ink n (ι x) = (C.socket n).castMap (.mulLeft (spool _ x)) := by
  let k := (PadicInt.toZModPow (t.s n).b x).val
  have h : spool (t.s n).b x = k :=
    reelMod.injective (by rw [map_natCast, reelMod_spool]; exact (ZMod.natCast_zmod_val _).symm)
  obtain ⟨y, hy⟩ : (p : ℤ_[p]) ^ (t.s n).b ∣ x - k := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      map_natCast, sub_eq_zero]
    exact (ZMod.natCast_zmod_val _).symm
  rw [h, ← coeff_nat, sub_eq_iff_eq_add.mp hy]
  simp [coeff_nil]

namespace Station

open PageMatrix

variable {C} {w : ℕ → PosReal} (S : C.Station w)

def pick (d : t.Bits) : S.R₀ :=
  (S.exists_writes (d.pawl_tiny p)).choose

lemma writes_pick (d : t.Bits) : S.Writes (d.pawl p) (S.pick d) :=
  (S.exists_writes (d.pawl_tiny p)).choose_spec

variable [PatchTheorem]

def jack (d : t.Bits) : S.R₀ := S.dab (fun n => (p : AinfC p) ^ ((t.s n).b - d.count n))

lemma writes_jack (d : t.Bits) :
    S.Writes (fun n => Splicing.jack (d.count n)) (S.jack d) := by
  rw [jack, dab_apply]
  have h (n) : C.ink n ((p : AinfC p) ^ ((t.s n).b - d.count n)) =
      (C.socket n).castMap (Splicing.jack (d.count n)) := by
    rw [map_pow, map_natCast, ← Nat.cast_pow, coeff_nat, Nat.cast_pow]
    rfl
  simp_rw [h]
  exact Patchbay.Writes.lift S.bay S.scalar S.scalar
    (fun n => ⟨Splicing.jack (d.count n), trivial⟩)

def pref (d : t.Bits) := S.jack d * S.pick d
def back (d : t.Bits) := S.pick d * S.jack d

lemma writes_pref (d : t.Bits) : S.Writes (fun n => (d.head p n).f) (S.pref d) :=
  ((S.writes_jack d).mul (S.writes_pick d)).congr
    (fun n x => Splicing.pick_jack (d.le n) x)

lemma writes_back (d : t.Bits) : S.Writes (fun n => (d.rear p n).f) (S.back d) :=
  ((S.writes_pick d).mul (S.writes_jack d)).congr
    (fun n x => Splicing.jack_pick (d.le n) x)

lemma regular (d : t.Bits) : S.jack d * S.pick d * S.jack d = S.jack d :=
  ((S.writes_pref d).mul (S.writes_jack d)).eq (S.writes_jack d)
    (fun n x => Splicing.jack_knot (d.le n) x)

lemma traces_pref (I : Type) [Fintype I] [DecidableEq I] (d : t.Bits) :
    S.Traces (fun n => Splicing.knots (d.le n) I) (diagConst (S.pref d)) :=
  Traces.diag I (d.head p) (S.writes_pref d)

lemma traces_back (I : Type) [Fintype I] [DecidableEq I] (d : t.Bits) :
    S.Traces (I := I) (fun n => .array (fun _ => d.rear p n)) (diagConst (S.back d)) :=
  Traces.diag I (d.rear p) (S.writes_back d)

lemma pref_rank (d : t.Bits) (i : B.Ax J) : S.book.rk (Matrix.single i i (S.pref d)) = d.val :=
  tendsto_nhds_unique (Traces.single (d.head p) (S.writes_pref d) i).rank
    (d.fee p _ fun n => (Zipper.atCoord_card i _).trans (Splicing.knot_card (d.le n)))

def coil : Matrix B.Y B.Y S.R₀ :=
  (S.exists_print (Run.tiny_coil C.skins C.small)).choose

lemma traces_coil : S.Traces (fun n => (C.skins n).y.coil) S.coil :=
  (S.exists_print (Run.tiny_coil C.skins C.small)).choose_spec

lemma pref_coil : diagConst (S.pref t.yBits) * S.coil = S.coil :=
  ((S.traces_pref B.Y t.yBits).print.mul S.traces_coil.print).eq S.traces_coil.print
    (fun n => (C.skins n).y.coil_knots)

lemma coil_pref : S.coil * diagConst (S.pref t.yBits) = diagConst (S.pref t.yBits) :=
  (S.traces_coil.print.mul (S.traces_pref B.Y t.yBits).print).eq
    (S.traces_pref B.Y t.yBits).print (fun n => (C.skins n).y.knots_coil)

variable [SortTheorem] [UltraResults] [CutRepAPI]

@[implicit_reducible] def desk : Board (AinfC p) B t J C.reel where
  R := S.R
  eval := S.paint
  plain := S.plain
  pick d := S.embed (S.pick d)
  yPref := S.coil.map S.embed
  S := (C.active.win w).Flags
  read := S.read

lemma desk_read : S.desk.read = S.read := rfl
lemma desk_eval : S.desk.eval = S.paint := rfl
lemma desk_pick (d) : S.desk.pick d = S.embed (S.pick d) := rfl
lemma desk_yPref : S.desk.yPref = S.coil.map S.embed := rfl

lemma desk_jack (d) : S.desk.jack d = S.embed (S.jack d) := S.paint_const _

lemma desk_pref (d) : S.desk.pref d = S.embed (S.pref d) := by
  rw [Board.pref, desk_jack, desk_pick, pref, map_mul]

lemma desk_back (d) : S.desk.back d = S.embed (S.back d) := by
  rw [Board.back, desk_jack, desk_pick, back, map_mul]

lemma sound : S.desk.Sound where
  eval_congr := S.paint_congr
  eval_mem a := by rw [desk_eval, paint_const]; exact S.embed_mem _
  pick_mem _ := S.embed_mem _
  jack_pick d := by
    rw [desk_jack, desk_pick, ← map_mul, ← map_mul, regular]
  y_mem _ _ := S.embed_mem _
  pref_y := by rw [desk_pref, desk_yPref, ← map_diagConst, ← Matrix.map_mul, pref_coil]
  y_pref := by rw [desk_pref, desk_yPref, ← map_diagConst, ← Matrix.map_mul, coil_pref]
  pref_rank l d i := by
    rw [desk_read, desk_pref, S.read_plain_rk l (g := Matrix.single i i (S.pref d)), pref_rank]
    intro e
    rw [Matrix.map_single, path_embed]
  static l l' _ _ h := ⟨S.read_change l l' .pos h, S.read_change l l' .neg h⟩

end Station

end Crew

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge
