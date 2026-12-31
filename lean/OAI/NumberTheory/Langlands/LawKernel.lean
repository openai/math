module

public import OAI.NumberTheory.Langlands.Law.Multiply
public import OAI.NumberTheory.Langlands.Law.Join
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Tactic.Linarith

/-! # Lengths of PP conditions and the elementary joining kernel direction -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac

variable {A B C D : Ac.{0}} {X Y Z : C}

section
variable [Abel C]

theorem _root_.OAI.NumberTheory.Langlands.Length.pull_range (ℓ : Length C ℝ) (f : Mor X Y) (g : Mor Z Y) :
    ℓ.sb (f.pull g.range) = ℓ X + ℓ.rk g - ℓ.rk (bip.desc f g) := by
  rw [ℓ.sb_pull, ← ℓ.ker_add_rk f]
  simp only [Length.rk, bip.range_desc, sup_comm f.range]
  linarith only [ℓ.modular g.range f.range]

theorem _root_.OAI.NumberTheory.Langlands.Length.sends_le (ℓ : Length C ℝ) {s : Sb X} {t : Sb Y}
    {f : Mor X Y} (h : f.Sends s t) :
    ℓ.sb s ≤ ℓ.sb t + ℓ.sb f.ker :=
  (ℓ.sb_push_add f s).symm.le.trans
    (add_le_add (ℓ.sb_mono (Mor.sends_iff_push.mp h)) (ℓ.sb_mono inf_le_right))

end

theorem sends_pull_range [Abel B] {F G : AF C B} (t : AT F G)
    (f : Mor X Y) (g : Mor Z Y) :
    (t.app X).Sends ((F.map f).pull (F.map g).range)
      ((G.map f).pull (G.map g).range) := by
  rw [Mor.sends_iff_pull, ← Mor.seq_pull, ← t.natural, Mor.seq_pull]
  apply Mor.pull_mono
  rw [← Mor.sends_iff_pull, Mor.sends_iff_push, ← Mor.range_seq, t.natural]
  exact Mor.range_seq_le ..

variable [Tensor A]

theorem ppLen_pull {L : TLaw D A} (h : RespectsSplit L.rk)
    (F : AF C D) (f : Mor X Y) (g : Mor Z Y) :
    (L.pull F).ppLen f g = L.ppLen (F.map f) (F.map g) := by
  simp only [TLaw.ppLen, TLaw.pull_mass, TLaw.pull_rk]
  rw [← F.bipIso_desc, h.pre (F.bipIso _ _).hom_inv _]

section Observe

variable [Abel B] [Tensor B] [Measured B] (F : AF C B) (j : TFun A B)

theorem observe_ppLen (f : Mor X Y) (g : Mor Z Y) :
    (observe F j.toAF).ppLen f g =
      (len B).sb ((F.map f).pull (F.map g).range) := by
  rw [Length.pull_range, TLaw.ppLen, observe_mass, observe_rk, observe_rk,
    ← F.bipIso_desc, (len B).rk_epic_seq (F.bipIso _ _).inv_epic]

theorem observe_nullity (f : Mor X Y) :
    (observe F j.toAF).nullity f = (len B).sb (F.map f).ker := by
  rw [TLaw.nullity, observe_mass, observe_rk, sub_eq_iff_eq_add]
  exact ((len B).ker_add_rk _).symm

end Observe

variable [Abel A] [Measured A] [TensorMeasured A] [Calc]

namespace Realizable

variable {L : TLaw C A}

theorem ppLen_nonneg (h : Realizable L) (f : Mor X Y) (g : Mor Z Y) :
    0 ≤ L.ppLen f g := by
  obtain ⟨B, _, _, _, _, _, _, _, rfl⟩ := Calc.represent h
  rw [observe_ppLen]; exact (len B).sb_nonneg _

theorem ppLen_le (h : Realizable L) (f : Mor X Y) (g : Mor Z Y) :
    L.ppLen f g ≤ L.mass X := by
  obtain ⟨B, _, _, _, _, _, _, _, rfl⟩ := Calc.represent h
  rw [observe_ppLen, observe_mass]
  exact (len B).sb_le _

theorem nullity_nonneg (h : Realizable L) (f : Mor X Y) :
    0 ≤ L.nullity f := by
  obtain ⟨B, _, _, _, _, _, _, _, rfl⟩ := Calc.represent h
  rw [observe_nullity]
  exact (len B).sb_nonneg _

theorem ppLen_pull (h : Realizable L) (F : AF D C) {X Y Z : D}
    (f : Mor X Y) (g : Mor Z Y) :
    (L.pull F).ppLen f g = L.ppLen (F.map f) (F.map g) :=
  Law.ppLen_pull h.respectsSplit ..

/-- Monotonicity along an intertwiner up to the kernel. -/
theorem ppLen_compare {L : TLaw D A} (h : Realizable L)
    {F G : AF C D} (t : AT F G) (f : Mor X Y) (g : Mor Z Y) :
    (L.pull F).ppLen f g ≤ (L.pull G).ppLen f g + L.nullity (t.app X) := by
  obtain ⟨B, _, _, _, _, _, H, _, rfl⟩ := Calc.represent h
  rw [observe_pull, observe_pull, observe_ppLen, observe_ppLen, observe_nullity]
  exact (len B).sends_le (sends_pull_range (t.post H) f g)

theorem ppLen_none (h : Realizable L) (X : C) :
    L.ppLen (aid X) (0 : Mor X X) = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := Calc.represent h
  simp [observe_ppLen]

theorem ppLen_all (h : Realizable L) (X : C) :
    L.ppLen (aid X) (aid X) = L.mass X := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := Calc.represent h
  simp [observe_ppLen, observe_mass]

theorem ppLen_pre_iso (h : Realizable L) {X' : C} (e : IsoA X' X)
    (f : Mor X Y) (g : Mor Z Y) :
    L.ppLen (e.hom ≫ₐ f) g = L.ppLen f g := by
  obtain ⟨B, _, _, _, _, _, F, _, rfl⟩ := Calc.represent h
  have he : (F.map e.hom).IsIso := (F.iso e).hom_isIso
  rw [observe_ppLen, observe_ppLen, F.map_seq, Mor.seq_pull,
    ← (len B).sb_push_monic he.monic, Mor.push_pull, he.epic.range, inf_top_eq]

end Realizable
end OAI.NumberTheory.Langlands.Law

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
open ActionA

variable {A B C D : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  {S : ActionA C A} {U : ActionA B A} {V : ActionA D A}
  {P Q : TLaw C A} {X : C} {r : ℝ}

/-- The PP-condition sup appearing in law:kernel. -/
def kernel (S : ActionA C A) (P Q : TLaw C A) (X : C) : ℝ :=
  sInf {r | KernelBound S P Q X r}

namespace KernelBound

theorem mono (h : KernelBound S P Q X r) {s : ℝ} (hrs : r ≤ s) :
    KernelBound S P Q X s :=
  fun a ha _ _ f g => (h a ha f g).trans
    (by gcongr)

theorem self (S : ActionA C A) (P : TLaw C A) (X : C) : KernelBound S P P X 0 :=
  fun _ _ _ _ _ _ => by rw [zero_mul, add_zero]

variable [TensorMeasured A] [Calc]

theorem nonneg (h : KernelBound S P Q X r) (hP : Realizable P) (hQ : Realizable Q) :
    0 ≤ r := by
  let a := tUnit A
  have ea : len A a = 1 := len_tUnit A
  have he := h a (by rw [ea]; exact zero_lt_one)
    (aid _) (0 : Mor (S X a) _)
  rwa [hP.ppLen_none, hQ.ppLen_none, zero_add, ea, mul_one] at he

theorem mass (hP : Compatible S P) (hQ : Realizable Q) (X : C) :
    KernelBound S P Q X (P.mass X) := by
  intro a _ Y Z f g
  rw [← hP.mass_mul]
  exact (hP.realizable.ppLen_le ..).trans (le_add_of_nonneg_left (hQ.ppLen_nonneg ..))

theorem kernel_le (h : KernelBound S P Q X r) (hP : Realizable P) (hQ : Realizable Q) :
    kernel S P Q X ≤ r :=
  csInf_le ⟨0, fun _ hh => nonneg hh hP hQ⟩ h

theorem kernel_bound (hP : Compatible S P) (hQ : Realizable Q) (X : C) :
    KernelBound S P Q X (kernel S P Q X) := by
  intro a ha Y Z f g
  rw [← sub_le_iff_le_add', ← div_le_iff₀ ha]
  refine le_csInf ⟨_, mass hP hQ X⟩ ?_
  intro r hr
  rw [div_le_iff₀ ha, sub_le_iff_le_add']
  exact hr a ha f g

theorem iff_kernel_le (hP : Compatible S P) (hQ : Realizable Q) :
    KernelBound S P Q X r ↔ kernel S P Q X ≤ r :=
  ⟨fun h => kernel_le h hP.realizable hQ, (kernel_bound hP hQ X).mono⟩

/-- The family includes ordinary conditions (at the unit). -/
theorem ppLen (h : KernelBound S P Q X r) (hP : Realizable P) (hQ : Realizable Q)
    {Y Z : C} (f : Mor X Y) (g : Mor Z Y) :
    P.ppLen f g ≤ Q.ppLen f g + r := by
  have e := h (tUnit A) (by rw [len_tUnit]; exact zero_lt_one)
    ((S.unit X).hom ≫ₐ f) g
  rwa [hP.ppLen_pre_iso, hQ.ppLen_pre_iso, len_tUnit, mul_one] at e

/-- Include a coefficient into the vertex. -/
theorem shift (h : KernelBound S P Q X r) (hP : Realizable P) (hQ : Realizable Q)
    {a : A} (ha : 0 < len A a) :
    KernelBound S P Q (S X a) (r * len A a) := by
  intro b hb Y Z f g
  have e := h (a ⊗ₒ b) (by rw [len_tObj]; exact mul_pos ha hb)
    ((S.assoc X a b).symm.hom ≫ₐ f) g
  rwa [hP.ppLen_pre_iso, hQ.ppLen_pre_iso, len_tObj, ← mul_assoc] at e

end KernelBound

variable [TensorMeasured A] [Calc]

theorem Realizable.nullity_iso (h : Realizable P) {X' Y Y' : C}
    (i : IsoA X X') (j : IsoA Y Y') {f g} (e : f ≫ₐ j.hom = i.hom ≫ₐ g) :
    P.nullity f = P.nullity g := by
  simp only [TLaw.nullity, TLaw.mass, h.respectsSplit.sq i j e,
    h.respectsSplit.sq i i (show aid X ≫ₐ _ = _ ≫ₐ aid X' by simp)]

theorem Compatible.nullity_scale (h : Compatible S P) {Y : C} (f : Mor X Y) (a : A) :
    P.nullity (S.map f (aid a)) = P.nullity f * len A a := by
  rw [TLaw.nullity, h.mass_mul, h.rk_map, Length.rk_aid, TLaw.nullity, sub_mul]

theorem Compatible.nullity_scale_trans {R : TLaw B A} (h : Compatible U R)
    {F G : ModFun S U} (t : ModTrans F G) (X : C) (a : A) :
    R.nullity (t.app (S X a)) = R.nullity (t.app X) * len A a := by
  rw [← h.nullity_scale]
  exact (h.realizable.nullity_iso _ _ (t.natural_move X a)).symm

theorem Compatible.kernelBound {R : TLaw B A} (h : Compatible U R)
    {F G : ModFun S U} (t : ModTrans F G) (X : C) :
    KernelBound S (R.pull F) (R.pull G) X (R.nullity (t.app X)) := by
  intro a _ _ _ f g
  rw [← h.nullity_scale_trans t]
  exact h.realizable.ppLen_compare t.toAT f g

variable {F : ModFun S U} {G : ModFun S V} {J : ModCocone F G}
  {P : TLaw B A} {Q : TLaw D A} {R : TLaw J.cat A}

theorem IsJoining.of_upper (h : Compatible J.action R)
    (l : R.pull J.left = P) (r : R.pull J.right = Q)
    (e : ∀ X, R.nullity (J.edge X) ≤ kernel S (P.pull F) (Q.pull G) X) :
    IsJoining J P Q R := by
  subst P Q
  exact ⟨h, rfl, rfl, fun X _ =>
    ⟨fun hr => (h.kernelBound J.bridge X).mono hr, fun hb =>
      (e X).trans (hb.kernel_le (h.realizable.pull (F.seq J.left).toAF)
        (h.realizable.pull (G.seq J.right).toAF))⟩⟩

theorem IsJoining.nullity_eq (h : IsJoining J P Q R) (X : C) :
    R.nullity (J.edge X) = kernel S (P.pull F) (Q.pull G) X := by
  have p : Compatible S (P.pull F) := by
    rw [← h.left]; exact (h.compatible.modFun _).modFun F
  have q : Compatible S (Q.pull G) := by
    rw [← h.right]; exact (h.compatible.modFun _).modFun G
  exact eq_of_forall_ge_iff fun x =>
    (h.optimal X x).trans (KernelBound.iff_kernel_le p q.realizable)

end OAI.NumberTheory.Langlands.Law

