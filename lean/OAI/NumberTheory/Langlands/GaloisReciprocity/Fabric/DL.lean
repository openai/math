module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# Diagonal length interface for motifs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r : Reed A) {X : B.R.N}

open TimeGroup _root_.MeasureTheory

abbrev diag := T.diagRead r.y r.x

/-- Evaluate a motif in the local diagonal window of depth `d`
at address `z`. Intended where extent ≤ d here. -/
def sight (z : T.Z) (d : ℝ) (s : Motif T X) : (r.diag z d).pred X :=
  s.eval fun q x => (r.diag z d).mark (q z) X ⊔ (r.diag z d).sp x

variable (z : T.Z) (d : ℝ)

@[simp] theorem sight_red (q) (x : (duo T).pred X) :
    r.sight z d (.red q x) = (r.diag z d).mark (q z) X ⊔ (r.diag z d).sp x := rfl

@[simp] theorem sight_join (s t : Motif T X) :
    r.sight z d (s.join t) = r.sight z d s ⊔ r.sight z d t := rfl

@[simp] theorem sight_meet (s t : Motif T X) :
    r.sight z d (s.meet t) = r.sight z d s ⊓ r.sight z d t := rfl

class DL : Prop where
  integrable {X : B.R.N} {p : Profile T.K} {s : Motif T X} (hs : s.extent ≤ p) :
    Integrable (fun z => rk (r.sight z (p z) s)) (kappa T.K)
  rank {X : B.R.N} {p : Profile T.K} {s : Motif T X} (hs : s.extent ≤ p) :
    (r.pan s).colen = p.mass * (duo T).mass X -
      ∫ z, rk (r.sight z (p z) s) ∂(kappa T.K)

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
theorem diagLaws : T.DiagLaws r.y r.x := T.diagLaws r.ne

theorem good : (r.diag z d).Good d := (r.diagLaws.lines z).good d

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Stencil

open scoped Ac

variable {C : Ac.{0}} {V : C → Type} {I : Type} {X : C}

@[simp] def encode : Stencil I (V X) → PPTrial V I X
  | red i x => .sup (.mark i) (.cut x)
  | join s t => .sup s.encode t.encode
  | meet s t => .inf s.encode t.encode

theorem read_encode (s : Stencil I (V X)) {S : RawPP C}
    (cut : ∀ {Y}, V Y → S.pred Y) (age : ∀ {Y}, I → S.pred Y) :
    s.encode.read cut age = s.eval (fun i x => age i ⊔ cut x) := by
  induction s <;> simp [*]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Stencil

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r : Reed A) {X : B.R.N}

theorem trial_encode (z : T.Z) (d : ℝ)
    {V : B.R.N → Type} {I : Type} (s : Stencil I (V X))
    (age : I → Profile T.K) (cut : ∀ {Y}, V Y → (duo T).pred Y) :
    (r.diag z d).trial s.encode cut (fun i => age i z) =
      r.sight z d (s.map age cut) := by
  rw [WinRead.trial, Stencil.read_encode, sight, Stencil.eval_map]

theorem trial_encode_self (z : T.Z) (d : ℝ) (s : Motif T X) :
    (r.diag z d).trial s.encode (fun x => x) (fun i => i z) =
      r.sight z d s := by
  rw [WinRead.trial, Stencil.read_encode, sight]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (r : Reed A) {X : B.R.N}

open _root_.MeasureTheory TimeGroup
open Arith.Bundle.Panel

variable {p : Profile T.K} {s t : Motif T X}

section

variable [r.DL]

theorem sight_gap (hs : s.extent ≤ p) (ht : t.extent ≤ p) :
    Integrable (fun z => gap (r.sight z (p z) s) (r.sight z (p z) t)) (kappa T.K) ∧
    gap (r.pan s) (r.pan t) =
      ∫ z, gap (r.sight z (p z) s) (r.sight z (p z) t) ∂(kappa T.K) := by
  have hj : (s.join t).extent ≤ p := sup_le hs ht
  have i := DL.integrable (r := r) hj
  have k := DL.integrable (r := r) ht
  rw [gap_colen, ← pan_join, DL.rank hj, DL.rank ht]
  simp_rw [gap_eq, ← sight_join]
  rw [integral_sub i k, sub_sub_sub_cancel_left]
  exact ⟨i.sub k,rfl⟩

theorem sight_le_ae (hs : s.extent ≤ p) (ht : t.extent ≤ p) :
    r.pan s ≤ r.pan t ↔ ∀ᵐ z ∂kappa T.K, r.sight z (p z) s ≤ r.sight z (p z) t := by
  obtain ⟨h,e⟩ := r.sight_gap hs ht
  rw [← gap_eq_zero, e, integral_eq_zero_iff_of_nonneg (fun z => gap_nonneg _ _) h]
  exact Filter.eventually_congr (.of_forall fun _ => gap_eq_zero)

theorem sight_eq_ae (hs : s.extent ≤ p) (ht : t.extent ≤ p) :
    r.pan s = r.pan t ↔ ∀ᵐ z ∂kappa T.K, r.sight z (p z) s = r.sight z (p z) t := by
  simp_rw [le_antisymm_iff, r.sight_le_ae hs ht, r.sight_le_ae ht hs, Filter.eventually_and]

theorem eq_of_sight (hs : s.extent ≤ p) (ht : t.extent ≤ p)
    (k : ∀ z, r.sight z (p z) s = r.sight z (p z) t) :
    r.pan s = r.pan t :=
  (r.sight_eq_ae hs ht).mpr (.of_forall k)

end

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  (z : T.Z) (d : ℝ)

theorem diag_rk_top (X) :
    rk (⊤ : (r.diag z d).pred X) = max d 0 * (duo T).mass X :=
  (r.good z d).rk_top

theorem mark_d (X) : (r.diag z d).mark d X = ⊥ := by
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [(r.good z d).rk_mark, (r.diag z d).rk_bot, sub_self, max_self, zero_mul]

theorem mark_zero (X) : (r.diag z d).mark 0 X = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [r.diag_rk_top, (r.good z d).rk_mark, max_self, sub_zero,
    max_eq_left (le_max_right d 0)]

theorem sight_mark (p) (X) :
    r.sight z d (.red p (⊥ : (duo T).pred X)) = (r.diag z d).mark (p z) X := by
  rw [sight_red, (r.good z d).sp_bot, sup_bot_eq]

theorem sight_sp (p : Profile T.K) (x : (duo T).pred X) :
    r.sight z (p z) (.red p x) = (r.diag z (p z)).sp x := by
  rw [sight_red, mark_d, bot_sup_eq]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
