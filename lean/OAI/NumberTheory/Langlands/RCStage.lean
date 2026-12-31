module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Arms
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Hull
public import OAI.NumberTheory.Langlands.TFun.Compresses.Mask
public import OAI.NumberTheory.Langlands.WireModel
import OAI.NumberTheory.Langlands.WireSquare.ModelTI
import OAI.NumberTheory.Langlands.AFBasic

/-! # Stages (arenas defined by a pair of wire squares) -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {N I L K E : Ac.{0}} [Tensor N]
  [Tensor I] [Abel I] [Measured I]
  [Tensor L] [Abel L] [Measured L]
  [Tensor K] [Abel K] [Measured K]
  [Tensor E] [Abel E] [Measured E]
  {i : TFun N I} {l : TFun N L} {k : TFun N K} {e : TFun N E} {X Y : N}

namespace WireSquare

open ArithmeticShtukas

abbrev arm (s : WireSquare i k) : RC.Arm i k := ⟨s.emb,s.iso⟩

variable [TensorMeasured I] [TensorMeasured K]

theorem arm_range (s : WireSquare i k) (f : Mor (i X) (i Y)) :
    s.cut f.range = (s.arm.cast f).range := by
  rw [cut_apply,s.scales.exact.sub_range, ← Mor.range_seq, ← s.arm.cast_sq]
  exact (s.iso.app X).hom_epic.range_seq _

theorem arm_eq (d : i.SubquotDense) {s t : WireSquare i k} (h : s.cut = t.cut)
    (f : Mor (i X) (i Y)) : s.arm.cast f = t.arm.cast f := by
  obtain ⟨a,ha⟩ := exists_ti d h
  apply (s.iso.app X).hom_isIso.cancel_left.mp
  rw [s.arm.cast_sq, ← ha Y, ← ha X, Mor.seq_assoc, t.arm.cast_sq,
      ← Mor.seq_assoc, a.natural, Mor.seq_assoc]

omit [TensorMeasured I] [TensorMeasured K] in
theorem arm_seq (s : WireSquare i k) (t : WireSquare k e)
    (f : Mor (i X) (i Y)) : (s.seq t).arm.cast f = t.arm.cast (s.arm.cast f) :=
  RC.Arm.seq_cast s.arm t.arm f

end WireSquare

namespace ArithmeticShtukas.RC

structure Stage (i : TFun N I) (l : TFun N L) (k : TFun N K) where
  act : WireSquare i k
  low : WireSquare l k

namespace Stage

variable (s : Stage i l k)

abbrev arena : Arena i l K := ⟨k,s.act.arm,s.low.arm⟩

variable [TensorMeasured I] [TensorMeasured L] [TensorMeasured K] [TensorMeasured E]

theorem compatible (di : i.SubquotDense) (dl : l.SubquotDense)
    (t : Stage i l e) (u : WireSquare k e)
    (ha : u.cut.comp s.act.cut = t.act.cut)
    (hl : u.cut.comp s.low.cut = t.low.cut) :
    s.arena.Compatible t.arena u.arm where
  act f := (s.act.arm_seq u f).symm.trans (WireSquare.arm_eq di ((s.act.seq_cut u).trans ha) f)
  low f := (s.low.arm_seq u f).symm.trans (WireSquare.arm_eq dl ((s.low.seq_cut u).trans hl) f)

omit [TensorMeasured I] [TensorMeasured L] in
theorem range_raw (p : Word i l X Y) :
    s.arena.raw.mem (X := Y) (s.arena.sub.eval p).range := by
  erw [Arena.mem_raw, ← AF.mem_approxClosed, ← Mor.push_top]
  exact s.arena.field.approxClosed.map (s.arena.ofWord p) s.arena.field.approxClosed.top

omit [TensorMeasured I] [TensorMeasured L] in
theorem in_hull {r : N → ℝ} (u : WireSquare e k)
    (h : e.Compresses r)
    (range : ∀ Z (f : Mor (e Z) (e Z)), s.arena.raw.mem (X := Z) (u.arm.cast f).range)
    (p : e.wireSys.pred X) : s.arena.hull.mem (u.cut p) := by
  obtain ⟨Y,hy,f,_,hf⟩ := h.mask_some p
  have hy' : 0 < s.arena.sys.mass Y := by
    change 0 < k.wireSys.mass _
    rw [← u.cut.mass_eq]
    change 0 < (WireSys.ofCategory E).mass (e Y)
    rw [WireSys.mass_ofCategory,h.mass,hy]
    exact zero_lt_one
  apply WireSys.Sub.Approx.mem_attain
  apply WireSys.Sub.approx_of_cyl hy'
  erw [← u.cut.app_cyl, ← hf, u.arm_range]
  exact range _ _

omit [TensorMeasured L] in
theorem act_hull {r : N → ℝ} (h : i.Compresses r)
    (p : i.wireSys.pred X) : s.arena.hull.mem (s.act.cut p) :=
  in_hull s _ h (fun _ f => s.range_raw (.act f)) p

omit [TensorMeasured I] in
theorem low_hull {r : N → ℝ} (h : l.Compresses r)
    (p : l.wireSys.pred X) : s.arena.hull.mem (s.low.cut p) :=
  in_hull s _ h (fun _ f => s.range_raw (.low f)) p

end Stage
end ArithmeticShtukas.RC
end OAI.NumberTheory.Langlands
