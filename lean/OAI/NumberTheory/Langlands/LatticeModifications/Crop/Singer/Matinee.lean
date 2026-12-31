module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Footage
public import OAI.NumberTheory.Langlands.LatticeModifications.Traj.Bracket
import OAI.NumberTheory.Langlands.JensenMarks
import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
import OAI.NumberTheory.Langlands.EN.CapPair
import OAI.NumberTheory.Langlands.MovesBasic
import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Digit film at earlier harmonic times
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open CategoryTheory.Langlands

open Real

open BLine ArithmeticIntersections.Reel FB Digit EN Lab Traj
open scoped Ac

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
variable [GenericKit.{0}] [LMS.CompletionTheory.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

namespace Singer

variable {ι : Type} [Fintype ι] [DecidableEq ι] (q : Singer R p C)
    (w : PosReal) (E : Env p ι)

abbrev frame (N : ℝ → Fr p ι) (t : ℝ) :=
  q.footage w E.lab (E.path N t)

variable [PlayedAPI] {N : ℝ → Fr p ι} {s t : ℝ}

lemma frame_zero (h : Fr.Bounds E.g E.b N 0) :
    q.frame w E N 0 = 0 := by
  have c := (((q.valid.choir.player w).play ι).caps E le_rfl h).eq_anchor
  change q.sing (repeated (E.point _ _ _)) = _
  rw [c,anchor_zero,repeated_zero,q.sing₀]

lemma frame_dist (hs : 0 ≤ s) (hle : s ≤ t) (h : Fr.Bounds E.g E.b N t) :
    dist (q.frame w E N t) (q.frame w E N s) ^ 2 =
      (t-s)^2 * w.val * Fr.rate E.g N := by
  unfold frame footage
  rw [q.isometry.dist_eq,dist_repeated]
  exact ((q.valid.choir.player w).play ι).dist_sq E hs hle h

lemma frame_norm (ht : 0 ≤ t) (h : Fr.Bounds E.g E.b N t) :
    dist 0 (q.frame w E N t) ^ 2 = t^2 * w.val * Fr.rate E.g N := by
  rw [← q.frame_zero w E (h.mono ht),dist_comm,q.frame_dist w E le_rfl ht h,sub_zero]

lemma frame_interp (hs : 0 ≤ s) (ht : 0 < t) (hle : s ≤ t) (h : Fr.Bounds E.g E.b N t) :
    q.frame w E N s = interp 0 (q.frame w E N t) (t⁻¹*s) := by
  have h₁ : t⁻¹*s ≤ 1 := by rwa [← div_eq_inv_mul,div_le_one ht]
  apply eq_interp (by positivity) h₁
  · apply le_of_sq_le_sq _ (by positivity)
    rw [dist_comm,q.frame_norm w E hs (h.mono hle),mul_pow,q.frame_norm w E ht.le h]
    apply le_of_eq; field_simp
  · apply le_of_sq_le_sq _ (mul_nonneg (sub_nonneg.mpr h₁) dist_nonneg)
    rw [dist_comm,q.frame_dist w E hs hle h,mul_pow,q.frame_norm w E ht.le h]
    apply le_of_eq; field_simp

lemma frame_dCost (ht : 0 ≤ t) (h : Fr.Bounds E.g E.b N t)
    (hshell : IsShell (E.path N t)) :
    dist 0 (q.frame w E N t) ^ 2 = t*(w.val*E.geom.cost (E.path N t)) := by
  let : PPower p.val E.lab := inferInstanceAs (PPower p.val E.Rel)
  have h₁ : lon (E.point (q.choir.model w) N t) = w.val*E.geom.cost (E.path N t) :=
    ((q.valid.choir.player w).model.laws E.lab).lon hshell
  rw [q.frame_norm w E ht h,← h₁,((q.valid.choir.player w).play ι).lon E ht h]; ring

lemma matinee [Digit.ShellAPI]
    {T : Theater (Hall p) (system C)} (st : q.vocal.Stage q.choir T)
    {z : Hall p → Traj p ι} (ht : 0 < t)
    (h : ∀ x, pt x ∈ T.U → E.Bounds (z x) t)
    (m : MovesOn T.study T.U (fun x => E.path (z x).M t))
    {a} (ha : HarmOn T.U a) (bd : ∀ x, pt x ∈ T.U → a x ∈ Set.Icc 0 t) :
    Jensen.MarkOn (system C) T.U (T.gens T.U) (fun x => q.frame w E (z x).M (a x)) ∧
      Still T (fun x => q.frame w E (z x).M (a x)) := by
  let : PPower p.val E.lab := inferInstanceAs (PPower p.val E.Rel)
  obtain ⟨mr,si⟩ := q.motion w E.lab st m
  have b := ha.const_mul (t⁻¹)
  have eq x hx := (q.frame_interp w E (bd x hx).1 ht (bd x hx).2 (h x hx).bounds).symm
  refine ⟨(mark_interp (.const 0) mr b ?_ ?_).congr st.valid.isOpen eq,
    (si.map₂ (harm_still T b) (interp 0)).congr st.valid.isOpen eq⟩
  · exact fun x hx => ⟨mul_nonneg (by positivity) (bd x hx).1, by
      rw [← div_eq_inv_mul,div_le_one ht]; exact (bd x hx).2⟩
  · refine ((m.harm.const_mul w.val).const_mul t).congr fun y hy =>
      Filter.mem_of_superset ⟨_,st.valid.isOpen.mem_nhds hy,Set.Subset.rfl⟩ ?_
    exact fun x hx => (q.frame_dCost w E ht.le (h x hx).bounds (m.isShell hx)).symm

end Singer

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
