module

public import OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.Slice
public import OAI.NumberTheory.Transcendence.Geo.Proj.Bertini
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleProper
import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import OAI.NumberTheory.Transcendence.Geo.Cycle.Chow
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Filter
open Scheme.Hom Scheme.IdealSheafData

variable {k : Type} [Field k] {X Y : SchFT k} {ι : Type}

/-- The iterated general-coefficient filter: last section chosen first.
(Useful when wanting successive complete intersections, as well as when
intersecting finitely many requirements like transversality and avoidance.) -/
def generalCuts (ι k : Type) [Field k] : (n : ℕ) → Filter (Fin n → ι → k)
  | 0 => pure Fin.elim0
  | (n+1) => (generalCuts ι k n).bind fun a =>
      (generalCoefficients ι k).map (fun b => Fin.cons b a)

variable {n : ℕ}

lemma generalCuts_step {P : (Fin (n+1) → ι → k) → Prop} :
    (∀ᶠ a in generalCuts ι k (n+1), P a) ↔
      ∀ᶠ a in generalCuts ι k n, ∀ᶠ b in generalCoefficients ι k, P (Fin.cons b a) := by
  rw [generalCuts]
  rfl

lemma generalCuts_one {P : (Fin 1 → ι → k) → Prop} :
    (∀ᶠ a in generalCuts ι k 1, P a) ↔
      ∀ᶠ b in generalCoefficients ι k, P (fun _ => b) := by
  rw [generalCuts_step, generalCuts, eventually_pure]
  have e (b : ι → k) : Fin.cons b Fin.elim0 = fun _ : Fin 1 => b := by
    funext i; rw [show i = 0 by omega]; rfl
  simp only [e]

instance [Infinite k] (n : ℕ) : (generalCuts ι k n).NeBot := by
  induction n with
  | zero => unfold generalCuts; infer_instance
  | succ n ih =>
    refine ⟨fun h => ?_⟩
    obtain ⟨a, ha⟩ := (generalCuts_step (P := fun _ => False)).mp (empty_mem_iff_bot.mpr h) |>.exists
    exact ha.exists.choose_spec

/-- A line bundle equipped with ι many sections. -/
structure System (X : SchFT k) (ι : Type) where
  line : X.X.Line
  s : ι → X.X.Raw
  reg : ∀ i, line.Reg (s i)

namespace System

variable (T : System X ι)

def pull (f : Y ⟶ X) : System Y ι where
  line := f.hom.lineMap T.line
  s i := f.hom.rawMap (T.s i)
  reg i := (T.reg i).pull f.hom

variable [Fintype ι]

def eval (a : ι → k) : X.X.Raw :=
  ∑ i, X.π.spCoord (a i) * T.s i

lemma reg_eval (a : ι → k) : T.line.Reg (T.eval a) :=
  X.π.reg_sum_spCoord T.reg a

lemma eval_pull (f : Y ⟶ X) (a : ι → k) :
    (T.pull f).eval a = f.hom.rawMap (T.eval a) := by
  simp only [eval, pull, map_sum, map_mul, ← comp_spCoord, f.over]

lemma exists_ideal (a : ι → k) :
    ∃ I : X.X.IdealSheafData, ∀ x, I.stalk x = Ideal.span {T.eval a x} :=
  exists_ideal_line (T.reg_eval a)

def ideal (a : ι → k) : X.X.IdealSheafData := (T.exists_ideal a).choose

lemma stalk_ideal (a : ι → k) (x : X.X) :
    (T.ideal a).stalk x = Ideal.span {T.eval a x} :=
  (T.exists_ideal a).choose_spec x

lemma support_ideal {a : ι → k} {x : X.X} :
    x ∈ (T.ideal a).support ↔ ¬ IsUnit (T.eval a x) := by
  rw [mem_support_iff_stalk_ne_top, stalk_ideal, Ne,
    Ideal.span_singleton_eq_top]

/-- Joint zero locus of a list of sections. -/
def zeros (a : Fin n → ι → k) : X.X.IdealSheafData :=
  ⨆ i, T.ideal (a i)

lemma zeros_one (a : Fin 1 → ι → k) : T.zeros a = T.ideal (a 0) := by
  simp [zeros]

lemma stalk_zeros (a : Fin n → ι → k) (x : X.X) :
    (T.zeros a).stalk x = Ideal.span (Set.range fun i => T.eval (a i) x) := by
  simp only [zeros, stalk_iSup, stalk_ideal, Ideal.span_range_eq_iSup]

lemma support_zeros {a : Fin n → ι → k} {x : X.X} :
    x ∈ (T.zeros a).support ↔ ∀ i, ¬ IsUnit (T.eval (a i) x) := by
  simp only [zeros, support_iSup, Closeds.mem_iInf, support_ideal]

lemma zeros_pull (f : Y ⟶ X) (a : Fin n → ι → k) :
    (T.pull f).zeros a = (T.zeros a).comap f.hom := by
  refine ext_stalk fun x => ?_
  rw [stalk_comap, stalk_zeros, stalk_zeros, Ideal.map_span, ← Set.range_comp]
  simp only [eval_pull, rawMap_apply, Function.comp_def]

lemma ideal_pull (f : Y ⟶ X) (a : ι → k) :
    (T.pull f).ideal a = (T.ideal a).comap f.hom := by
  simpa only [zeros_one] using T.zeros_pull f (fun _ : Fin 1 => a)

section Avoid

variable (gen : ∀ x, ∃ i, IsUnit (T.s i x))

include gen

lemma avoids (x : X.X) :
    ∀ᶠ b in generalCoefficients ι k, IsUnit (T.eval b x) := by
  simpa only [zero_add, eval] using X.π.eventually_isUnit_sum 0 (gen x)

lemma avoids_maximal (Z : Closeds X.X) :
    ∀ᶠ b in generalCoefficients ι k,
      ∀ x, Maximal (· ∈ Z) x → IsUnit (T.eval b x) :=
  (eventually_all_finite (SFT.finite_maximal_points Z)).mpr (fun x _ => T.avoids gen x)

lemma avoids_isMax :
    ∀ᶠ b in generalCoefficients ι k,
      ∀ x, IsMax x → IsUnit (T.eval b x) := by
  filter_upwards [T.avoids_maximal gen ⊤] with b hb x hx
  exact hb x ⟨trivial, fun _ _ h => hx h⟩

lemma cuts_dimension (n : ℕ) (Z : Closeds X.X) :
    ∀ᶠ a in generalCuts ι k n, ∀ x ∈ Z, x ∈ (T.zeros a).support →
      ∃ y ∈ Z, x ≤ y ∧ Order.height x + n ≤ Order.height y := by
  induction n with
  | zero => exact Eventually.of_forall fun _ x hx _ => ⟨x, hx, le_rfl, by simp⟩
  | succ n ih =>
    rw [generalCuts_step]
    filter_upwards [ih] with a ha
    filter_upwards [T.avoids_maximal gen (Z ⊓ (T.zeros a).support)] with b hb x hx hx'
    rw [support_zeros] at hx'
    have hx₀ : x ∈ (T.zeros a).support := (T.support_zeros).mpr fun i => hx' i.succ
    obtain ⟨z, hz, hlt⟩ : ∃ z ∈ Z ⊓ (T.zeros a).support, x < z := by
      by_contra! hc
      exact hx' 0 (hb x ⟨⟨hx, hx₀⟩, fun z hz h =>
        by_contra fun hn => hc z hz (lt_of_le_not_ge h hn)⟩)
    obtain ⟨y, hy, hzy, hy'⟩ := ha z hz.1 hz.2
    refine ⟨y, hy, hlt.le.trans hzy, ?_⟩
    rw [Nat.cast_succ, add_comm (n : ℕ∞), ← add_assoc]
    exact (add_le_add (Order.height_add_one_le hlt) le_rfl).trans hy'

lemma cuts_into {U : Set X.X} (hU : IsOpen U)
    (low : ∀ x ∉ U, Order.height x < n) :
    ∀ᶠ a in generalCuts ι k n, ((T.zeros a).support : Set X.X) ⊆ U := by
  filter_upwards [T.cuts_dimension gen n ⟨_, hU.isClosed_compl⟩] with a ha x hx
  by_contra hn
  obtain ⟨y, hy, -, h⟩ := ha x hn hx
  exact (low y hy).not_ge (le_add_self.trans h)

end Avoid

section Transverse

variable {U : Set X.X} (hU : IsOpen U) (sm : ∀ x ∈ U, X.π.SmoothAt x)
  (jet : ∀ x ∈ U, X.π.JetSeparatesAt x T.s)

include hU sm jet

lemma snc (n : ℕ) :
    ∀ᶠ a in generalCuts ι k n, ∀ x ∈ U, X.π.SNCAt x (fun i => T.ideal (a i)) := by
  induction n with
  | zero =>
    exact Eventually.of_forall fun _ x hx =>
      .of_inactive (fun i => i.elim0) (sm x hx)
  | succ n ih =>
    rw [generalCuts_step]
    filter_upwards [ih] with a ha
    filter_upwards [bertiniOn hU ha T.line.reg_zero T.reg jet] with b hb x hx
    obtain ⟨I, hI, h⟩ := hb
    have he : I = T.ideal b := ext_stalk fun x => by
      rw [hI, zero_add, stalk_ideal, eval]
    subst I
    convert (h x hx).restrict (finSuccEquiv n).injective using 1
    ext1 i
    cases i using Fin.cases <;> simp

/-- Smooth complete intersection, when bad points in the ambient variety
have small dimension and the linear system separates jets elsewhere. -/
lemma smooth (gen : ∀ x, ∃ i, IsUnit (T.s i x)) (d : ℕ)
    (low : ∀ x ∉ U, Order.height x < n)
    (dim : ∀ x ∈ U, X.π.rdim x = d + n) :
    ∀ᶠ a in generalCuts ι k n,
      ((T.zeros a).support : Set X.X) ⊆ U ∧
      Smooth (X.closedSub (T.zeros a)).π ∧
      ∀ z, (X.closedSub (T.zeros a)).π.rdim z = d := by
  filter_upwards [T.cuts_into gen hU low, T.snc hU sm jet n] with a ha hs
  let I := T.zeros a
  have hin (z : I.subscheme) : I.subschemeι z ∈ U :=
    ha (I.range_subschemeι.le (Set.mem_range_self _))
  refine ⟨ha, smooth_iff_forall_smoothAt.mpr fun z => ?_, fun z => ?_⟩
  · exact ((hs _ (hin z)).stratum_range (m := Empty.elim) Function.injective_id
      (Function.injective_of_subsingleton _) (fun _ b => b.elim) I.ker_subschemeι).smoothAt
  · have e := (hs _ (hin z)).rdim_stratum_range Function.injective_id I.ker_subschemeι
    rw [Nat.card_fin, dim _ (hin z)] at e
    exact Nat.add_right_cancel e.symm

end Transverse

/-- Nonemptiness of ample complete intersections. -/
lemma nonempty [IsProper X.π] (ha : T.line.IsAmple)
    (hne : Nonempty X.X) (dim : n ≤ topologicalKrullDim X.X)
    (a : Fin n → ι → k) : Nonempty (X.closedSub (T.zeros a)).X := by
  by_contra hempty
  have hg (x : X.X) : ∃ i, IsUnit (T.eval (a i) x) := by
    by_contra! h
    obtain ⟨z, -⟩ := (T.zeros a).range_subschemeι.ge (T.support_zeros.mpr h)
    exact hempty ⟨z⟩
  obtain _ | n := n
  · exact (hg hne.some).choose.elim0
  have he : T.line.Generates (fun i => T.eval (a i)) :=
    ⟨fun _ => T.reg_eval _, hg⟩
  have := he.isFinite X.π ha
  have h : (n.succ : WithBot ℕ∞) ≤ n := dim.trans (calc
    _ ≤ topologicalKrullDim ↥(Sp k ⨯ PSpace (Fin (n + 1))) := by
          rw [Scheme.topologicalKrullDim_eq, Scheme.topologicalKrullDim_eq]
          exact Order.krullDim_le_of_strictMono _
            (strictMono_of_locallyQuasiFinite (prod.lift X.π he.hom))
    _ = _ := by simp [PSpace.dim])
  exact (Nat.not_succ_le_self n) (by exact_mod_cast h)

end System

namespace System

/-- Coordinates on a projective monomorphism. -/
def GivesMono (T : System X ι) : Prop :=
  ∃ g : X.X ⟶ PSpace ι, Mono (prod.lift X.π g) ∧ PSpace.HasCoords g T.s

lemma GivesMono.pull {T : System X ι} (h : T.GivesMono)
    (f : Y ⟶ X) [Mono f.hom] : (T.pull f).GivesMono := by
  obtain ⟨g, hm, hc⟩ := h
  refine ⟨_, ?_, hc.comp f.hom⟩
  rw [← f.over, ← prod.comp_lift]
  infer_instance

lemma GivesMono.jet {T : System X ι} (h : T.GivesMono)
    (x : X.X) : X.π.JetSeparatesAt x T.s :=
  let ⟨_, _, hc⟩ := h
  hc.jetSeparatesAt X.π x

lemma GivesMono.gen {T : System X ι} (h : T.GivesMono)
    (x : X.X) : ∃ i, IsUnit (T.s i x) :=
  (h.jet x).exists_isUnit

lemma exists_mono {L : X.X.Line} (ha : L.IsVeryAmple X.π) :
    ∃ (ι : Type) (_ : Fintype ι) (T : System X ι), L = T.line ∧ T.GivesMono := by
  obtain ⟨ι, _, s, hs, _⟩ := LineBundle.isVeryAmple_iff.mp ha
  exact ⟨ι, Fintype.ofFinite _, ⟨L, s, hs.reg⟩, rfl, hs.hom, inferInstance, hs.hasCoords⟩

end System

theorem Slicing.assemblyStep : Slicing where
  slice {k} _ _ {X} hs hp hne {d} hd _ ha := by
    obtain ⟨ι, _, T, rfl, hm⟩ := System.exists_mono ha
    obtain ⟨b, ⟨-, sm, dim⟩, avoids⟩ := ((generalCuts_one.mp (T.smooth isOpen_univ
      (fun x _ => X.π.smoothAt x) (fun x _ => hm.jet x) hm.gen d (by simp)
      (fun x _ => hd x))).and (T.avoids_isMax hm.gen)).exists
    refine ⟨_, _, T.reg_eval b, ?_, T.nonempty ha.isAmple hne ?_ _, sm, dim, avoids⟩
    · intro x
      rw [System.zeros_one, System.stalk_ideal]
    · refine le_trans ?_ (X.π.smoothAt hne.some).rdim_le
      rw [hd]
      exact_mod_cast Nat.succ_pos d

end OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles
