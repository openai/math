module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Layers
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Jets with an additional coefficient
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

section

variable {A : Ac} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
variable (C X : A) {Y Z : A}

abbrev wrap (T : Sb (X ⊗ₒ Y)) : Sb ((C ⊗ₒ X) ⊗ₒ Y) :=
  (tAssoc C X Y).hom.pull ((tLeft C).sub T)

namespace wrap

theorem inf (T U : Sb (X ⊗ₒ Y)) :
    wrap C X (T ⊓ U) = wrap C X T ⊓ wrap C X U := by
  unfold wrap
  rw [(tLeft_exact _).sub_inf, Mor.pull_inf]

theorem sup (T U : Sb (X ⊗ₒ Y)) :
    wrap C X (T ⊔ U) = wrap C X T ⊔ wrap C X U := by
  simp only [wrap, IsoA.pull_eq_push, (tLeft_exact C).sub_sup, Mor.push_sup]

theorem col (T : Sb Y) :
    wrap C X ((tLeft X).sub T) = (tLeft (C ⊗ₒ X)).sub T := by
  have h := Sb.assoc_push_tensor (⊤ : Sb C) (⊤ : Sb X) T
  rw [Sb.top_tensor_top, Sb.top_tensor, Sb.top_tensor, Sb.top_tensor] at h
  rw [wrap, ← h, (tAssoc ..).hom_monic.pull_push]

omit [Abel A] [Measured A] [TensorMeasured A] in
theorem natural (f : Mor Y Z) :
    (C ⊗ₒ X) ◁ₐ f ≫ₐ (tAssoc C X Z).hom = (tAssoc C X Y).hom ≫ₐ C ◁ₐ X ◁ₐ f := by
  nth_rw 1 [← tMap_aid C X]
  exact tAssoc_nat ..

theorem pull (f : Mor Y Z) (T : Sb (X ⊗ₒ Z)) :
    wrap C X ((X ◁ₐ f).pull T) = ((C ⊗ₒ X) ◁ₐ f).pull (wrap C X T) := by
  rw [wrap, wrap, ← Mor.seq_pull, natural, Mor.seq_pull, (tLeft_exact C).sub_pull]; rfl

theorem push (f : Mor Y Z) (T : Sb (X ⊗ₒ Y)) :
    wrap C X ((X ◁ₐ f).push T) = ((C ⊗ₒ X) ◁ₐ f).push (wrap C X T) := by
  nth_rw 1 [← (tAssoc C X Z).hom_monic.pull_push (((C ⊗ₒ X) ◁ₐ f).push (wrap C X T))]
  rw [← Mor.seq_push, natural, Mor.seq_push, wrap, wrap, (tAssoc ..).hom_epic.push_pull,
    (tLeft_exact C).sub_push]
  rfl

theorem rank (T : Sb (X ⊗ₒ Y)) : rk (wrap C X T) = len A C * rk T := by
  rw [wrap, IsoA.pull_eq_push]
  exact ((len A).sb_push_monic (tAssoc ..).inv_monic _).trans ((tLeft_scales C).sb_mul T)

theorem continuous_col : Continuous ((tLeft C).sub (X := X)) :=
  (show LipschitzWith ⟨len A C, (len A).nonneg _⟩ ((tLeft C).sub (X := X)) from
    LipschitzWith.of_dist_le_mul fun _ _ => by
      rw [Sb.dist_eq, Sb.dist_eq]
      exact ((tLeft_scales C).sbDist_mul ..).le).continuous

theorem continuous : Continuous (wrap C X (Y := Y)) :=
  (Mor.continuous_pull _).comp (continuous_col ..)

end wrap
end

namespace Bench

variable [Ambient R] (h : Bench l m)
include h
variable {A C : R.Bundle} {X : A.Cut} {Y Z : C.Cut}
variable {p q : Nat.Primes} {u v w k : ℝ} {a b f : Profile G}
variable {port' : Port L}

local notation "D" => port.D l
local notation "J" => jet l m port
local notation "B" => baseImage l m port
local notation "V" => approx l m port
local notation "Γ" => KernelSource.sections (jetSource l) m
local notation "r" => t.mult * Profile.mass (b - a)
local notation "H" => layer l m port
local notation "K" => grCyl l port

theorem wrap_approx (hy : m.Core C Y) (ha : A.Neutral) (hu : 0 ≤ u) :
    wrap A.gen C.gen (V w f C Y p u) =
      V w f (A.tensor C) ((tLeft A.gen).sub Y) p u := by
  rw [approx, approx, wrap.pull, baseImage, baseImage, wrap.sup, wrap.push, Port.D, wrap.col,
    h.sec.sections_tLeft hu hy ha]
  rfl

theorem wrap_full (hf : port.Fits w f) (ha : A.Neutral) {T} (ht : (h.diag hf C).full Y T) :
    (h.diag hf (A.tensor C)).full ((tLeft A.gen).sub Y) (wrap A.gen C.gen T) := by
  obtain ⟨⟨hy,p,hp,u,hwu,hu,rfl⟩,hr⟩ := ht
  refine ⟨⟨h.act.core_tLeft hy ha, p,hp,u,hwu,hu,h.wrap_approx hy ha hu⟩,?_⟩
  have he : D w f (A.tensor C) = wrap A.gen C.gen (D w f C) :=
    (wrap.col A.gen C.gen (port.F l w f)).symm
  have rk' : rk ((tLeft A.gen).sub Y) = len R.G A.gen * rk Y :=
    (tLeft_scales _).sb_mul _
  simp only [diag] at hr ⊢
  rw [wrap.rank, hr, he, wrap.rank, rk']
  ring

theorem wrap_jet (hf : port.Fits w f) (hy : m.Core C Y) (ha : A.Neutral) :
    J w f (A.tensor C) ((tLeft A.gen).sub Y) = wrap A.gen C.gen (J w f C Y) := by
  refine (h.lim hf (h.act.core_tLeft hy ha)).unique ?_
  exact (h.lim hf hy).induct (fun Y T =>
    (h.diag hf (A.tensor C)).Lim ((tLeft A.gen).sub Y) (wrap A.gen C.gen T))
    (isClosed_closure.preimage ((wrap.continuous_col ..).prodMap (wrap.continuous ..)))
    (fun _ _ ht => (h.wrap_full hf ha ht).lim)

theorem wrap_layer (hb : port.Fits w b) (hy : m.Core C Y) (ha : A.Neutral) :
    H w a b (A.tensor C) ((tLeft A.gen).sub Y) = wrap A.gen C.gen (H w a b C Y) := by
  rw [layer, layer, wrap.inf, h.wrap_jet hb hy ha]
  exact congrArg (_ ⊓ ·) (wrap.col A.gen C.gen (port.F l w a)).symm

end Bench
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
