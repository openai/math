module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.TameTests
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
import OAI.NumberTheory.Transcendence.Groups.Separation.Tests
import OAI.NumberTheory.Transcendence.Groups.RSys.Joint
import OAI.NumberTheory.Transcendence.Groups.Structure.SSDiagonal
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverBasic

/-!
# Existence of separating tests

Using the shared character-test theorem. Here we put its output in
our specific format.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Tame

open Groups Matrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {G : Model n} {μ : Cochar n ℂ}

open Filter MvPolynomial in
private theorem eventually_word
    (P : MvPolynomial (Bool × n × n) ℂ) :
    ∀ᶠ d : ℕ in atTop, ∃ c : Word n d → ℂ, ∀ x : GL n ℂ,
        aeval (glEntries x) P = ∑ a, c a * ∏ h, letters x (a h) := by
  induction P using MvPolynomial.induction_on with
  | C b =>
    filter_upwards with d
    refine ⟨fun a => if a = fun _ => none then b else 0, fun x => ?_⟩
    simp [ite_mul, letters]
  | add P Q hP hQ =>
    filter_upwards [hP, hQ] with d ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a + b, fun x => by
      simp only [map_add, ha, hb, Pi.add_apply, add_mul, Finset.sum_add_distrib]⟩
  | mul_X P i h =>
    rw [Filter.eventually_atTop] at h ⊢
    obtain ⟨d, hd⟩ := h
    refine ⟨d + 1, ?_⟩
    rintro (_ | d') h'
    · omega
    obtain ⟨c, hc⟩ := hd d' (by omega)
    refine ⟨fun a => ∑ b, if a = Fin.cons (some i) b then c b else 0, fun x => ?_⟩
    rw [map_mul, aeval_X, hc]
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    conv => rhs; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.sum_ite_eq', Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    change _ = c a * (glEntries x i * _)
    rw [mul_assoc, mul_comm (glEntries x i)]

private theorem test_of_rep
    (hg : G.IsGroup ℂ) (hm : ∀ t, μ.hom t ∈ G.pts ℂ)
    (f : G.group ℂ →* GL m ℂ) (hf : Regular f) :
    ∃ d w, ∃ r : Test n m d ℂ, r.Valid w G μ ∧
      ∀ x, r.eval x.val = (f x).val := by
  let u := μ.hom.codRestrict (G.group ℂ) (fun t => hg.mem.mpr (hm t))
  obtain ⟨⟨w, B⟩, hw⟩ := Cochar.exists_hom (f.comp u)
    (hf.comp (μ.regular.subtype_mk _))
  choose P hP using fun i j => regular_GL_on_iff.mp
    (show Regular (fun x => (f x).val i j) by fun_prop)
  obtain ⟨d, hd⟩ := (Filter.eventually_all.mpr fun i =>
    Filter.eventually_all.mpr fun j => eventually_word (P i j)).exists
  choose c hc using hd
  let r : Test n m d ℂ := (fun a => .of fun i j => c i j a, B)
  have e (x) : r.eval x.val = (f x).val := Matrix.ext fun i j =>
    (hc i j x.val).symm.trans (hP i j x)
  refine ⟨d, w, r, ⟨hg, hm, ?_, ?_, ?_⟩, e⟩
  · simpa using e 1
  · intro x y hx hy
    let a : G.group ℂ := ⟨x, hg.mem.mpr hx⟩
    let b : G.group ℂ := ⟨y, hg.mem.mpr hy⟩
    change r.eval (a * b).val = r.eval a.val * r.eval b.val
    rw [e, e, e, map_mul]
    rfl
  intro t
  change _ = (Cochar.hom (w, B) t).val
  rw [hw]
  exact e (u t)

private theorem eq_of_regular_value
    {t : ℂˣ} (ht : Function.Injective (fun i : ℤ => ((t ^ i).val)))
    {ν : Cochar n ℂ} (h : μ.hom t = ν.hom t) :
    μ.hom = ν.hom := by
  have iff (s : ℂˣ) :
      μ.hom s = ν.hom s ↔
      ∀ i j, ((s ^ μ.1 i).val - (s ^ ν.1 j).val) * (μ.2⁻¹ * ν.2).val i j = 0 := by
    calc
      _ ↔ μ.2⁻¹ * μ.hom s * ν.2 = μ.2⁻¹ * ν.hom s * ν.2 := by simp
      _ ↔ weightDiag μ.1 s * (μ.2⁻¹ * ν.2) =
          (μ.2⁻¹ * ν.2) * weightDiag ν.1 s := by
        simp [Cochar.hom, weightedBasisHom_apply, mul_assoc]
      _ ↔ _ := by
        rw [Units.ext_iff, Units.val_mul, Units.val_mul _ (weightDiag _ _), ← Matrix.ext_iff]
        refine forall₂_congr fun i j => ?_
        rw [weightDiag_val, weightDiag_val, diagonal_mul, mul_diagonal,
          sub_mul, sub_eq_zero, mul_comm ((s ^ ν.1 j).val)]
  refine MonoidHom.ext fun s => (iff s).mpr fun i j => ?_
  rcases mul_eq_zero.mp ((iff t).mp h i j) with w | w
  · rw [ht (sub_eq_zero.mp w), sub_self, zero_mul]
  · rw [w, mul_zero]

private theorem fin_tests [Chevalley] [StructureTheory] (hg : G.IsGroup ℂ) :
    ∃ (k : ℕ) (s : Fin k → ℕ)
      (f : ∀ i, G.group ℂ →* GL (Fin (s i)) ℂ),
       (∀ i, Regular (f i)) ∧
       ∀ x y, (∀ i, (f i x).val.trace = (f i y).val.trace) →
          SSConj (G.group ℂ) x.val y.val := by
  obtain ⟨I, j, u, hu, c⟩ := hg.closed.exists_char_tests
  let e := (Fintype.equivFin I).symm
  let d i := Fintype.equivFin (j (e i))
  let f i := ((glReindex (d i)).toMonoidHom.comp (u (e i)))
  have tr i x : (f i x).val.trace = (u (e i) x).val.trace :=
    (d i).symm.sum_comp (u (e i) x).val.diag
  refine ⟨_, _, f, fun i => (regular_glReindex (d i)).comp (hu _), ?_⟩
  intro x y h
  refine (c x y).mp fun l => ?_
  obtain ⟨i, rfl⟩ := e.surjective l
  rw [← tr, h, tr]

/-- Finitely many representation tests suffice to recognize μ. -/
public theorem exists_separates [Chevalley] [StructureTheory]
    (hg : G.IsGroup ℂ) (hm : ∀ t, μ.hom t ∈ G.pts ℂ) :
    ∃ s : Signature, ∃ r, s.Separates r G μ := by
  obtain ⟨k, s, f, hr, hf⟩ := fin_tests hg
  choose d w r val ev using fun i => test_of_rep hg hm (f i) (hr i)
  refine ⟨⟨k, s, d, w⟩, r, ⟨hg, hm, val, ?_⟩⟩
  intro B hB pass
  let ν : Cochar n ℂ := (μ.1, B)
  let t : ℂˣ := Units.mk0 2 (by norm_num)
  have ht : Function.Injective (fun i : ℤ => ((t ^ i).val)) := by
    intro i j e
    apply (zpow_right_strictMono₀ (show (1 : ℝ) < 2 by norm_num)).injective
    simpa [t] using congrArg norm e
  have ss (χ : Cochar n ℂ) : ssPart (χ.hom t) = χ.hom t :=
    IsSS.ssPart_eq ((isSS_diagonal (fun i => ((t ^ χ.1 i).val))).conj χ.2)
  have h : SSConj (G.group ℂ) (μ.hom t) (ν.hom t) := by
    apply hf ⟨_, hg.mem.mpr (hm t)⟩ ⟨_, hg.mem.mpr (hB t)⟩
    intro i
    rw [← ev, ← ev]
    obtain ⟨U, hU⟩ := pass i
    simp only [(val i).weights, hU]
    simp only [Cochar.hom, weightedBasisHom_apply, Units.val_mul, trace_units_conj]
  obtain ⟨g, hg', e⟩ := h
  exact ⟨g, hg.mem.mp hg', eq_of_regular_value ht (by simpa [Cochar.conj_hom, ss] using e)⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J.Tame
