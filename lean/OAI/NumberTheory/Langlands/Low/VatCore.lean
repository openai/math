module

public import OAI.NumberTheory.Langlands.Low.Cylinder
public import OAI.NumberTheory.Langlands.Amplifier
public import OAI.NumberTheory.Langlands.Porthole.SpectatePort
public import OAI.NumberTheory.Langlands.Wires.ThroughDefs

/-!
# Amplification over a width tower

Interface `VatAPI`. Given a passive system and packed spectators with
sufficient cover and projection properties after stabilization, construct
a rich through environment on the same wires realizing the full amplifier
at each positive width, compatibly with restrictions and depth scalars.

The interface stops short of introducing movement or storage.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Low

open CategoryTheory.Langlands

open scoped Ac

variable {N C : Ac.{0}} [Tensor N]
  [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)]
variable {S : Store.{0}} {B : ChartBook S}

variable (F : TFun N (FB C)) (K : PackOn B N)

/-- Install between battery charts, with windows typed explicitly. -/
abbrev implant {d : ℝ} (hd : 0 < d) {i j k : B.Chart} (s : B.Split i j k) {X : N}
    (p : Sb (win d (F (K.bat j ⊗ₒ X)))) : Sb (win d (F (K.bat k ⊗ₒ X))) :=
  K.install (port F hd).sys s p

/-- Packed passive hypotheses. Projection for all tests from a
common battery chart. After installing into a larger chart one FB arrow
realizes all the profile equalities, on window subobjects (resp. quotients). -/
structure FromPack : Prop where
  small : K.Small (rank F)
  has_rank (r : ℝ) (hr : 0 ≤ r) : ∃ X, rank F X = r
  cover (X : N) (i : B.Chart) {d} (hd : 0 < d)
      (p : Sb (win d (F (K.bat i ⊗ₒ X)))) :
    ∃ (j k : B.Chart) (s : B.Split j i k) (Y : N)
      (g : Mor (win d (F (K.bat k ⊗ₒ Y))) (win d (F (K.bat k ⊗ₒ X)))),
      g.range = implant F K hd s p
  mds_sub (X Y : N) (i : B.Chart) :
    ∃ (j k : B.Chart) (s : B.Split j i k) (g : Mor (F (K.bat k ⊗ₒ X)) (F (K.bat k ⊗ₒ Y))),
      ∀ d (hd : 0 < d) (p : Sb (win d (F (K.bat i ⊗ₒ X)))) (t : ℝ),
        let q := implant F K hd s p
        (len C).profile (((win d).map g).push q).obj t =
          min ((len C).profile q.obj t) (rank F Y)
  mds_quot (X Y : N) (i : B.Chart) :
    ∃ (j k : B.Chart) (s : B.Split j i k) (g : Mor (F (K.bat k ⊗ₒ X)) (F (K.bat k ⊗ₒ Y))),
      ∀ d (hd : 0 < d) (p : Sb (win d (F (K.bat i ⊗ₒ Y)))) (t : ℝ),
        let q := implant F K hd s p
        (len C).profile ((win d).map g ≫ₐ q.proj).range.obj t =
          min ((len C).profile q.quot t) (rank F X)

/-- A through environment with tensor on cuts at each positive width.
`W` has passive rank definitionally. -/
structure Pot where
  D : Ac.{0}
  [abel : Abel D]
  [measured : Measured D]
  [tauDepth : TauDepth D]
  raw : Wires N D
  ranked : raw.rank = rank F
  ten {d} (hd : 0 < d) : TensorPP (raw.eval d).pp.toRawPP
  size {d} (hd : 0 < d) {X : N} (s : Sb (raw.eval d X)) (Y : N) :
    (len D).sb ((ten hd).cylSb Y s) = (len D).sb s * rank F Y

namespace Pot

attribute [instance] abel measured tauDepth

variable {F} (M : Pot F)

@[instance_reducible] def W : Wires N M.D where
  rank := rank F
  len_eval d X := (M.raw.len_eval d X).trans
    (congrArg (fun r => max d 0 * r) (congrFun M.ranked X))
  __ := M.raw

omit [Subsingleton (Eval C)] in
theorem weight {d} (hd : 0 < d) (Y : N) : len M.D (M.W.eval d Y) / d = rank F Y := by
  rw [M.W.len_eval, max_eq_left hd.le, mul_div_cancel_left₀ _ hd.ne']
  rfl

@[instance_reducible] def tap {d} (hd : 0 < d) : Porthole (M.W.eval d) where
  W := d
  pos := hd
  ten := M.ten hd
  unit := by rw [← div_eq_one_iff_eq hd.ne', M.weight hd, rank_unit]
  sz s Y := by rw [M.weight hd]; exact M.size hd s Y

end Pot

structure Kettle extends Pot F where
  amp {d} (hd : 0 < d) :
    (port F hd).sys.Amplifier K (toPot.tap hd).sys

namespace Kettle

variable {F K} (M : Kettle F K) {d : ℝ} (hd : 0 < d) (i : B.Chart)

/-- Close a passive cut of specified spectator at width `d`. -/
def close {X} (p : Sb (win d (F (K.bat i ⊗ₒ X)))) : Sb (M.W.eval d X) :=
  (M.amp hd).close i p

def hide :
    ((port F hd).leftSpectator _ ((M.amp hd).small i)).Emb (M.tap hd) :=
  (M.amp hd).hide i

theorem len_close {X} (p : Sb (win d (F (K.bat i ⊗ₒ X)))) :
    (len M.D).sb (M.close hd i p) = (len C).sb p :=
  (div_left_inj' hd.ne').mp ((M.hide hd i).asSpec.size p)

theorem close_implant {j k} (s : B.Split j i k) {X}
    (p : Sb (win d (F (K.bat i ⊗ₒ X)))) :
    M.close hd k (implant F K hd s p) = M.close hd i p :=
  (M.amp hd).close_install s p

end Kettle

/-- Compatible through amplifier (not necessarily rich or full). -/
structure Basin extends Kettle F K where
  close_push {c d} (hc : 0 < c) (h : c ≤ d) (i : B.Chart) {X}
      (p : Sb (win d (F (K.bat i ⊗ₒ X)))) :
    toKettle.close hc i ((down _ h).push p) =
      (toKettle.W.down h X).push (toKettle.close (hc.trans_le h) i p)
  close_pull {c d} (hc : 0 < c) (h : c ≤ d) (i : B.Chart) {X}
      (p : Sb (win c (F (K.bat i ⊗ₒ X)))) :
    toKettle.close (hc.trans_le h) i ((down _ h).pull p) =
      (toKettle.W.down h X).pull (toKettle.close hc i p)
  close_tg {d} (hd : 0 < d) (i : B.Chart) (s : ℝ) (X : N) :
    toKettle.close hd i (tg F (tLeft (K.bat i)) d s X) =
      (toKettle.W.eval d).graphSb (X := X) (Y := X) (tau s _)

/-- Rich full amplifier at every positive width, compatible with restrictions. -/
structure Vat extends Basin F K where
  [rich : toBasin.W.Rich]
  full {d} (hd : 0 < d) : (toBasin.amp hd).Full
  complete [LengthComplete C] : LengthComplete toBasin.D

attribute [instance] Vat.rich Vat.complete

class VatAPI : Prop where
  vat {N C : Ac.{0}} [Tensor N]
    [Abel C] [TauDepth C] [Measured C] [LocalCore C] [SemTensor C] [TailTensor C]
    [Subsingleton (Eval C)]
    {S : Store.{0}} [DirectedStore S] {B : ChartBook S}
    {F : TFun N (FB C)} {K : PackOn B N}
    (h : FromPack F K) : Nonempty (Vat F K)

end OAI.NumberTheory.Langlands.Low
