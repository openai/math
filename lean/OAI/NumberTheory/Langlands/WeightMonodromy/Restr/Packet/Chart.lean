module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Source
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chord
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Admit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Fits

/-!
# Horizontal charts of a packet source

Quotient by any digit cut `ν`, giving the comparison over the remaining
width with interpolation transfer. Generic calibration uses *original*
width for admissibility.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
open Thick
open scoped Ac

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  (A : Source s Ω D)

structure Chart where
  row : Digits → A.ar.C
  send (ν) : Mor A.X (row ν)
  proj (ν μ) : Mor (row ν) (row μ)
  digit (ν) (q : Nat.Primes) (w : ℝ) : Sb (A.ar.gen (row ν))

namespace Chart

variable {A} (C : Chart A)

def mark (ν : Digits) (x : StepProfile K.G) := (A.ar.gen.map (C.send ν)).push (A.pad x)
def digits ν (δ : Digits) := δ.support.sup (fun q => C.digit ν q (δ q))
def stroke ν (x : StepProfile K.G) (t : ℝ) := C.mark ν (x.scale t)
def cue ν x := Score.ramp (C.stroke ν x)
abbrev prism ν v := (A.rooms v (C.row ν)).prism

/-- Generators certified by a chord at horizontal degree ν. -/
structure Resonates (ν v)
    (c : Chord (s.prism (rest D ν) v) (C.prism ν v)) : Prop where
  cue {x} (h : Admit r D x) (T : ℝ) :
    c.cert ((s.ink.cue (rest D ν) x).scale T) ((C.cue ν x).scale T)
  digit (q) {w : ℝ} (h : w ∈ Set.Icc 0 (rest D ν)) (T : ℝ) :
    c.cert ((Score.ramp (fun t => s.desk.digit K r.anchor (rest D ν) q (t*w))).scale T)
      ((Score.ramp (fun t => C.digit ν q (t*w))).scale T)
  digits {δ : Digits} (h : FitsCut (rest D ν) δ) (T : ℝ) :
    c.cert ((Score.ramp (fun t => s.desk.digits K r.anchor (rest D ν) (t • δ))).scale T)
      ((Score.ramp (fun t => C.digits ν (t • δ))).scale T)

structure Law : Prop where
  head {ν} (hν : FitsCut D ν) : ∃ a, A.comp.Rec a ∧
    a.gt 0 = s.desk.digits K r.anchor D ν ∧
    (A.ar.gen.map (C.send ν)).ker = (A.comp.S a).gt 0
  dye {x} (h : Admit r D x) (v) (hfit : (r.phase v).cost x ≤ D) : A.Dye x
  len {ν} (hν : FitsCut D ν) : len A.ar.G (A.ar.gen (C.row ν)) = K.d * rest D ν
  epic {ν} (hν : FitsCut D ν) : (A.ar.gen.map (C.send ν)).Epic
  zero {ν} (hν : FitsCut D ν) : C.mark ν 0 = ⊥
  join {ν} (hν : FitsCut D ν) {x y} (hx : Admit r D x) (hy : Admit r D y) :
    C.mark ν (x ⊔ y) = C.mark ν x ⊔ C.mark ν y
  mono_digit {ν} (hν : FitsCut D ν) (q) : Monotone (C.digit ν q)
  len_digit {ν} (hν : FitsCut D ν) (q w) : rk (C.digit ν q w) = K.d * max (min (rest D ν) w) 0
  len_digits {ν} (hν : FitsCut D ν) {δ : Digits} (h : 0 ≤ δ) :
    rk (C.digits ν δ) = K.d * max (min (rest D ν) δ.total) 0
  d_digit {ν} (hν : FitsCut D ν) (q w) : A.ar.d _ (C.digit ν q w) = 0
  d_digits {ν} (hν : FitsCut D ν) (δ) : A.ar.d _ (C.digits ν δ) = 0
  rank {ν} (hν : FitsCut D ν) {x} (hx : Admit r D x) :
    rk (C.mark ν x) = rk (s.ink.mark (rest D ν) x)
  plus {ν} (hν : FitsCut D ν) {x} (hx : Admit r D x) {δ : Digits} (h : 0 ≤ δ) :
    rk (C.mark ν x ⊔ C.digits ν δ) = rk (s.ink.plus (rest D ν) x δ)
  ramp {ν} (hν : FitsCut D ν) {x} (hx : Admit r D x) (v) (hfit : (r.phase v).cost x ≤ rest D ν) :
    IsRamp (C.stroke ν x) x.mass
  chord {ν} (hν : FitsCut D ν) (v) : ∃ c, C.Resonates ν v c

  proj_epic {ν μ} (hν : FitsCut D ν) (hμ : FitsCut D μ) (h : ν ≤ μ) :
    (A.ar.gen.map (C.proj ν μ)).Epic
  send_proj {ν μ} (hν : FitsCut D ν) (hμ : FitsCut D μ) (h : ν ≤ μ) :
    (C.send ν ≫ₐ C.proj ν μ) = C.send μ
  proj_ker {ν μ} (hν : FitsCut D ν) (hμ : FitsCut D μ) (h : ν ≤ μ) :
    (A.ar.gen.map (C.proj ν μ)).ker = C.digits ν (μ - ν)
  proj_digit {ν μ} (hν : FitsCut D ν) (hμ : FitsCut D μ) (h : ν ≤ μ) (q w) :
    (A.ar.gen.map (C.proj ν μ)).push (C.digit ν q w) =
      C.digit μ q (w - (μ q - ν q))
  proj_mark {ν μ} (hν : FitsCut D ν) (hμ : FitsCut D μ) (h : ν ≤ μ) (x) :
    (A.ar.gen.map (C.proj ν μ)).push (C.mark ν x) = C.mark μ x

end Chart

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
