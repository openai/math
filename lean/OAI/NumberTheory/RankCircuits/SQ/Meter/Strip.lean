/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Meter.Span
public import OAI.NumberTheory.RankCircuits.SQ.ND

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Meter.Span

open Growth NSA Tally HX HX.Obj
open scoped Classical

set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {a b : ℝˢ} (s : Span G a b)

section
variable {X Y : V.Flag} {F : V.Frame}

private theorem tail (x : F.Code X) (y : F.Code Y) (r : G.R) :
    X.tail Y r ^ 2 =
      Scale.sum (fun i => max (x.res i - y.res i + r) 0 ^ 2 * F.mass i) := by
  let p := (x.shift r r.mod).sup y
  rw [Flag.tail_eq_val,Flag.d_sq_pair,p.pair p,y.pair y,p.pair y]
  focus_sum
  intro i
  simp only [p,Frame.Code.res_sup,Frame.Code.res_shift,Scale.res_val]
  rw [show max (x.res i - y.res i + r) 0 = max (x.res i + r) (y.res i) - y.res i by cash]
  ring

private theorem owed (x : F.Code X) (y : F.Code Y) (r : G.R) :
    X.owe Y r =
      Scale.sum (fun i => max (x.res i - y.res i + r) 0 * F.mass i) := by
  rw [Flag.owe_eq_val,(x.shift r r.mod).over y]
  focus_sum; intro i
  rw [Frame.Code.res_shift,Scale.res_val,add_sub_right_comm]

end

/-- Owes integrate to tail increments. -/
theorem strip (X Y : V.Flag) (d : G.R) :
    s.area (fun t => X.owe Y (d-s.clock t)) =
      (X.tail Y (d-G.res a)^2 - X.tail Y (d-G.res b)^2)/2 := by
  obtain ⟨F,x,y,_⟩ := X.frame Y
  rw [tail x y,tail x y]
  simp_rw [owed x y, ← add_sub_assoc]
  focus_sum +swap [Scale.sum (I := F.index)]
  intro i
  rw [← sub_mul,mul_div_right_comm,← s.hinge]
  focus_sum; intro; rfl

theorem strip_unit (X Y : V.Flag) (d : G.R) :
    s.area (fun t => X.nowe Y (d-s.clock t)) =
      (X.ntail Y (d-G.res a)^2 - X.ntail Y (d-G.res b)^2)/2 := by
  rw [Flag.ntail_sq,Flag.ntail_sq,← sub_div,div_right_comm,← s.strip]
  focus_sum; intro; exact X.nowe_eq Y _

/-- Layer representation for the self pairing. -/
theorem moment {X : V.Flag} (hx : X.Within a b) :
    s.area (fun t => s.clock t * (X.cut t).dim) =
      (X.pair X - (G.res a)^2 * V.dim)/2 := by
  obtain ⟨F,x,_⟩ := X.ordered_frame
  rw [x.pair x,← F.sum_mass]
  simp_rw [show ∀ t, (X.cut t).dim = Scale.sum (fun i => if t ≤ x.val i then F.mass i else 0)
    from fun t => (x.marks t).dim]
  focus_sum +swap [Scale.sum (I := F.index)]
  intro i
  rcases (F.mass_nonneg i).eq_or_lt with e|pos
  · simp only [← e,ite_self,mul_zero,sub_self,zero_div,s.area_const]
  obtain ⟨lo,hi⟩ := (x.within_iff _ _).mp hx i pos
  have p : Span G a (x.val i) := ⟨lo,s.lo,x.mod i⟩
  rw [x.res_eq,← sq,← sub_mul,mul_div_right_comm,
    ← p.clock_area s.clock (fun _ l h => s.clock_eq l.le (h.trans hi)),
    ← s.left p hi s.clock]
  focus_sum; intro t; split <;> ring

end OAI.NumberTheory.RankCircuits.SQ.Meter.Span
