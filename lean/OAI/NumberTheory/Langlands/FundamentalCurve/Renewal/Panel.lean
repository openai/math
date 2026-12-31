module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Host
import OAI.NumberTheory.Langlands.EchoIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationMap
import OAI.NumberTheory.Langlands.Profile.Translate

/-! # Panel calculations

Slot diagram viewed in horizontal arithmetic. The panel's actual
vectors in height space are the ambient slot vectors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped InnerProductSpace
open Filter Topology Arith

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.NeutralTensor]
variable {d : Type} [Fintype d]

/-- Slot in horizontal arithmetic. -/
abbrev panel (F : Parade P L G d) (m : PrimeMotion P G) (c : Bool) (w : ℝ) (f : Profile G) :
    Diagram d (m.horiz c).R.B :=
  F.slotH (m.D.sub.stage c) w f

namespace Guest

variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {F : Parade P L G d}
variable (h : Guest l m s F)
include h
variable (c : Bool) {f : Profile G}

local notation "H" => m.horiz c
local notation "σ" => m.scalar s c
local notation "V" => m.heightRep s c
local notation "mark" => m.D.sub.hvec s c
local notation "tr" => m.D.translate c
local notation "plate" => panel F m c

theorem right (hf : l.SlotOK 0 f) (z) : l.SlotOK 0 (f.right z) :=
  ((h.kit false).pennant 0).slotOK_right hf z

section

variable (w : ℝ) (hf : l.SlotOK 0 f)
include hf

theorem iso :
    ((plate w f).post (H).realize.bundleAF).IsoOn (F.slot w f) Set.univ :=
  let k := (h.kit c).slot w hf
  k.cmp_natural.isoOn (fun W _ => k.cmp_iso W)

theorem rank (W) : brank (plate w f W) = f.mass :=
  ((h.ball c).realize.rank _).symm.trans <|
  (brank_iso ((h.iso c w hf).app (Set.mem_univ W)).some).trans <|
  h.facts.rank w hf W

theorem deg (W) : bdeg (plate w f W) =
    l.slotCost f + (w + F.shift W - f.mass) * f.moment :=
  (((h.ball c).realize.degree _).trans (one_mul _)).symm.trans <|
  (bdeg_iso ((h.iso c w hf).app (Set.mem_univ W)).some).trans <|
  h.facts.degree w hf W

theorem neg {W} (hw : f.mass < w + F.shift W) :
    Bundle.dNeg (R := (H).R) (plate w f W) 0 = 0 :=
  letI := (h.ball c).coherent
  ((h.ball c).strong.dNeg _ _).symm.trans <|
  (Bundle.dNeg_iso _ _ (R.obj.iso ((h.iso c w hf).app (Set.mem_univ W)).some) 0).trans
    (h.nonneg hf hw)

variable (hp : 0 < f.mass)
include hp

theorem horizontal : (σ).Horizontal (plate w f) :=
  ⟨((h.kit c).slot w hf).pencil, hp.trans_eq (h.rank c w hf 0).symm⟩

variable [Division.Laws] [PencilExtension.{0}]

theorem mark_eq (x) : (mark (plate w f) x).val = s.vec (F.slot w f) x := by
  let := (h.ball c).coherent
  exact (m.D.sub.coe_hvec s c (h.horizontal c w hf hp) x).trans <|
    (LinearMap.congr_fun
      ((h.facts.horizontal w hf hp).vec_isoOn (h.ball c).valid (h.iso c w hf).symm) x).symm

theorem slot_mem (x) : s.vec (F.slot w f) x ∈ m.height s c :=
  h.mark_eq c w hf hp x ▸ (mark (plate w f) x).property

theorem ride (z x) :
    (V).ride z (mark (plate w f) x) = mark (plate w (f.right z)) x := by
  let := (h.ball c).coherent
  have a := h.horizontal c w hf hp
  have b := h.horizontal c w (h.right hf z) (by rwa [Profile.mass_right])
  have k := (h.kit c).slot w hf
  exact ((h.ball c).ride a z x).symm.trans <|
    m.D.sub.hvec_iso (h.ball c).valid c (((h.ball c).translate z).horiz a) b
      ((k.translate_natural z).isoOn (fun W _ => k.translate_iso z W)) x

theorem gram_eq (x y) : gram (plate w f) x y = gram (F.slot w f) x y := by
  have a := h.horizontal c w hf hp
  have j := (h.ball c).realize
  have e := j.gram_post a x y
  rw [Complex.ofReal_one, one_mul] at e
  refine e.symm.trans ?_
  simpa using! (j.horiz a).gram_compare j.tgt (h.facts.horizontal w hf hp)
    (h.iso c w hf).compare x y

end

end Guest
end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
