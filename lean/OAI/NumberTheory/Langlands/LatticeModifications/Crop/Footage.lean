module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Singer
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.Stage
public import OAI.NumberTheory.Langlands.Digit.ShellAPI
import OAI.NumberTheory.Langlands.Digit.MovesBound
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.JensenMarks

/-!
# Raw digit colors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

open Real

open BLine ArithmeticIntersections.Reel FB Digit EN Lab
open scoped Ac

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

/-- Tilt abbreviation in this stage proof. -/
abbrev Hall (p : Nat.Primes) := Tilt p.val (Cp p.val)

variable (q : Singer R p C)
  (w : PosReal) (D : ALab finiteKit) [PPower p.val D]

abbrev Singer.footage (d : DShell p D) :=
  q.sing (repeated ((q.choir.model w).read D d))

lemma Singer.distance {d e : DShell p D} (hd : IsShell d) (he : IsShell e) :
    dist (q.footage w D d) (q.footage w D e) ^ 2 = w.val * (physical p D).dSq d e := by
  rw [Singer.footage,Singer.footage,q.isometry.dist_eq,dist_repeated]
  exact ((q.valid.choir.player w).model.laws D).dSq hd he

variable [Digit.ShellAPI]

lemma Singer.same {d e : DShell p D} (hd : IsShell d) (he : IsShell e)
    (s : Set.EqOn d e (slit p)) :
    q.footage w D d = q.footage w D e := by
  have h := q.distance w D hd he
  rw [physical_dSq_zero_of_eqOn hd s,mul_zero] at h
  simpa using h


lemma Singer.motion {T : Theater (Hall p) (system C)} (st : q.vocal.Stage q.choir T)
    {u} (m : MovesOn T.study T.U u) :
    Jensen.MarkOn (system C) T.U (T.gens T.U) (fun z => q.footage w D (u z)) ∧
      Still T (fun z => q.footage w D (u z)) := by
  refine ⟨st.motions w D _ m (q.active _), fun z hz => ?_⟩
  filter_upwards [m.presented.locallyConstant st.valid.sub st.valid.isOpen hz,
    continuous_pt.continuousAt (st.valid.isOpen.mem_nhds hz)] with y e hy
  exact q.same w D (m.isShell hy) (m.isShell hz) e

section
omit [Digit.ShellAPI]

lemma Singer.chord {u : ℝ → DShell p D}
    (ok : ∀ i ∈ span, IsShell (u i))
    (lin : ∃ a : ℝ, ∀ i ∈ span, ∀ j ∈ span, (physical p D).dSq (u i) (u j) = a*(i-j)^2)
    {i j a t} (c : Chord i j a t) :
    q.footage w D (u a) = interp (q.footage w D (u i)) (q.footage w D (u j)) t := by
  obtain ⟨s,h⟩ := lin
  apply eq_interp c.parameter.1 c.parameter.2
  · apply le_of_sq_le_sq _ (mul_nonneg c.parameter.1 dist_nonneg)
    rw [mul_pow,q.distance _ _ (ok _ c.center) (ok _ c.left),
      q.distance _ _ (ok _ c.left) (ok _ c.right),h _ c.center _ c.left,
      h _ c.left _ c.right,← c.eq]
    exact le_of_eq (by ring)
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr c.parameter.2) dist_nonneg)
    rw [mul_pow,q.distance _ _ (ok _ c.center) (ok _ c.right),
      q.distance _ _ (ok _ c.left) (ok _ c.right),h _ c.center _ c.right,
      h _ c.left _ c.right,← c.eq]
    exact le_of_eq (by ring)

end

lemma Singer.record {P : Pool} {v : Season (Hall p) (system C) P} (u : P.X → DShell p D)
    (ok : ∀ x, P.active x → IsShell (u x))
    (same : ∀ x y, P.same x y → Set.EqOn (u x) (u y) (slit p))
    (lin : ∀ x, P.path x → ∃ a : ℝ, ∀ i ∈ span, ∀ j ∈ span,
      (physical p D).dSq (u (x i)) (u (x j)) = a*(i-j)^2)
    (mov : ∀ T x, v.arc T x →
      q.vocal.Stage q.choir T ∧ MovesOn T.study T.U (u ∘ x)) :
    (q.ink v).bright (fun x => repeated ((q.choir.model w).read D (u x))) := by
  intro s
  exact
    { same := fun e => (q.same w D (ok _ (P.same_level e).1) (ok _ (P.same_level e).2.1)
        (same _ _ e)).symm
      bends := fun {x} px {i j a t} c => by
        have h := q.chord w D (u := fun i => u (x i))
          (fun i hi => ok _ (P.path_active px hi)) (lin _ px) c
        cases s
        · exact h.le
        · exact h.ge
      signed := fun a => (q.motion w D (mov _ _ a).1 (mov _ _ a).2).1.signed _
      still := fun a => (q.motion w D (mov _ _ a).1 (mov _ _ a).2).2 }

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
