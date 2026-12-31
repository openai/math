module

import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Theory
public import OAI.NumberTheory.Langlands.LatticeModifications.Length
public import OAI.NumberTheory.Langlands.EN.Metric
public import OAI.NumberTheory.Langlands.PathGap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalEmit
public import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.GradeSplit
public import OAI.NumberTheory.Langlands.LatticeModifications.Period.PPower
public import OAI.NumberTheory.Langlands.Fr.FramedBasic
import OAI.NumberTheory.Langlands.Fr.Span
import OAI.NumberTheory.Langlands.Fr.Shell
import OAI.NumberTheory.Langlands.Digit.Geometry.RayGeometry

/-!
# Framed path emitters
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.ShellProof
open Period Traj EN Digit Compression ArithmeticIntersections.Meters

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Geo finiteKit} {P : PhysicalModel p H} {w : ℝ} (k : Player P w)
    {M : Lab finiteKit} {z : Msg ι Unit M}
    {E F : Env p ι} {N N' : ℝ → Fr p ι} {s t : ℝ}

/-- Emitter of a digit state (when defined). -/
def emOf (D : ALab finiteKit) (x : State H D.lab) : Em H D :=
  Classical.epsilon fun y => y.state = x

abbrev pt (P : PhysicalModel p H) (E : Env p ι) (N : ℝ → Fr p ι) (t : ℝ) :=
  emOf E.lab (E.point P N t)

abbrev Holds (E : Env p ι) (N : ℝ → Fr p ι) (t : ℝ) := Fr.Bounds E.g E.b N t

variable [Digit.API]

lemma emulates (E : Env p ι) (k : Player P w) : Emulates w E.lab E.geom (E.read P) :=
  k.model.emulates _

include k

lemma state_emOf {x} (hx : E.geom.valid x) :
    (emOf E.lab (E.read P x)).state = E.read P x :=
  Classical.epsilon_spec (p := fun y : Em H E.lab => y.state = E.read P x)
    ⟨(emulates E k).em hx,rfl⟩

variable [Fr.API p.val]

omit k in
lemma valid (ht : 0 ≤ t) (h : Holds E N t) : E.geom.valid (E.path N t) :=
  h.path_valid ht

lemma state (ht : 0 ≤ t) (h : Holds E N t) :
    (pt P E N t).state = E.point P N t :=
  state_emOf k (valid ht h)

lemma caps (ht : 0 ≤ t) (h : Holds E N t) : Caps E.lab (E.point P N t) 0 t :=
  ((emulates E k).caps (valid ht h) 0 t).mpr ⟨ht,h.path_window ht⟩

lemma range (ht : 0 ≤ t) (h : Holds E N t) :
    Em.c H E.lab 0 ≤ pt P E N t ∧ pt P E N t ≤ Em.c H E.lab t := by
  have x := caps k ht h
  rw [← state k ht h] at x
  exact ((Em.caps_iff ..).mp x).2

lemma length (ht : 0 ≤ t) (h : Holds E N t) :
    lon (E.point P N t) = t * w * Fr.rate E.g N := by
  refine ((emulates E k).lon (valid ht h)).trans ?_
  have eq : E.geom.cost (E.path N t) = _ := (Fr.path_ray h).cost ⟨ht,le_rfl⟩
  rw [eq]; ring

lemma distance (hs : 0 ≤ s) (le : s ≤ t) (h : Holds E N t) :
    dist (E.point P N t) (E.point P N s) ^ 2 = (t-s)^2 * w * Fr.rate E.g N := by
  refine ((emulates E k).dSq (valid (hs.trans le) h) (valid hs (h.mono le))).trans ?_
  rw [(Fr.path_ray h).dSq_of_le hs le le_rfl]; ring

lemma path_le (ht : 0 ≤ t) (h : Holds E N t) (h' : Holds E N' t)
    (hs : Fr.SubTo t N N') : pt P E N' t ≤ pt P E N t := by
  rw [Em.le_def, state k ht h, state k ht h']
  exact ((emulates E k).emit (valid ht h) (valid ht h')).mpr (hs.path_gap h h' ht)

open Matrix in
lemma emit (ht : 0 ≤ t) (h : Holds E N t) (h' : Holds F N' t)
    (m : GL ι ℚ_[p.val]) (f : E.lab.Hom F.lab)
    (hm : ∀ x : lat E.g, ∃ y : lat F.g,
      y.val = m.val *ᵥ x.val ∧ f (digit _ _ x) = digit _ _ y)
    (hs : Fr.SubTo t (fun u => Fr.rat m * N u) N') :
    Emit F.lab f.toMap (pt P E N t).state (pt P F N' t).state := by
  rw [state k ht h, state k ht h']
  refine k.model.emit E.lab F.lab f.addHom (valid ht h) (valid ht h') ?_
  intro u hu
  refine Fr.shape_map_le m.val f.addHom hm ?_
  intro x hx
  refine Fr.mulVec_mem_span _ ?_ hx
  rw [mul_assoc]
  exact hs u hu

lemma dist_pt (hs : 0 ≤ s) (ht : 0 ≤ t) (h : Holds E N s) (h' : Holds E N t) :
    dist (pt P E N s) (pt P E N t) ^ 2 = (s-t)^2 * w * Fr.rate E.g N := by
  rw [← Em.dist_state, state k hs h, state k ht h']
  rcases le_total t s with l|l
  · exact distance k ht l h
  · rw [dist_comm, distance k hs l h', sub_sq_comm]

lemma interp_pt (hs : 0 ≤ s) (ht : 0 ≤ t) (h : Holds E N s) (h' : Holds E N t)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    interp (pt P E N s) (pt P E N t) a = pt P E N ((1-a)*s+a*t) := by
  let r := (1-a)*s+a*t
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : Holds E N r := by
    rcases le_total t s with hst|hst
    · exact h.mono (by unfold r; nlinarith)
    · exact h'.mono (by unfold r; nlinarith)
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  refine le_antisymm ((dist_interp_sq_le _ _ (pt P E N r) ha ha').trans ?_) (sq_nonneg _)
  rw [dist_pt k hs hr h hr', dist_pt k ht hr h' hr', dist_pt k hs ht h h']
  unfold r; exact le_of_eq (by ring)

omit k [Digit.API] [Fr.API p.val] in
lemma mark (E : Env p ι) : E.dest.Valid := mark_valid ..

lemma mono_emit (ht : 0 ≤ t) (h : Holds E N t) (h' : Holds F N t)
    (hg : lat E.g ≤ lat F.g) (hb : lat E.b ≤ lat F.b) :
    Emit F.lab (shearMap (D := E.lab) (relMono hg hb).toAddMonoidHom)
      (pt P E N t).state (pt P F N t).state := by
  refine emit k ht h h' 1 ⟨_, trivial⟩ (fun x => ⟨_, ?_, relMono_digit hg hb x⟩) ?_
  · simp
  · simpa using (Fr.SubTo.refl (d := t) N)

omit [Digit.API] [Fr.API p.val] in
lemma rate_eq (E : Env p ι) (h : lat E.b ≤ lat E.g) :
    rate H E.lab.lab = w * (ld E.g - ld E.b) := by
  rw [← log_card_rel h]
  exact k.good.rate _

variable [ShellBaseAPI] [EmPaddingTheorem]

theorem transfer (f : E.Finer F) (ht : 0 ≤ t) {a : Bool → ℝ → Fr p ι}
    (h : ∀ i, Holds F (a i) t) :
    Transfer E.dest F.dest t (fun i => pt P E (a i) t) (fun i => pt P F (a i) t) := by
  rcases E with ⟨_,g,b⟩
  rcases f with ⟨rfl,hg,hb⟩
  let G : Env p ι := ⟨F.Λ,g,F.b⟩
  let E : Env p ι := ⟨F.Λ,g,b⟩
  change lat F.g ≤ lat G.g at hg
  change lat E.b ≤ lat G.b at hb
  have j i : Holds G (a i) t := (h i).widen hg le_rfl
  have e i : Holds E (a i) t := (j i).widen le_rfl hb
  let := k.good.control
  let := k.good.split
  refine Transfer.trans (K := G.dest) (b := fun i => pt P G (a i) t) ?_ ?_

  · refine transferP ⟨(relMono (le_refl (lat E.g)) hb).toAddMonoidHom,trivial⟩
      (relMono_surjective hb) (mark E) rfl (F.Λ.mark_digit_mono le_rfl hb)
      (fun i => (range k ht (e i)).1)
      (fun i => mono_emit k ht (e i) (j i) le_rfl hb) ?_
    intro i
    rw [state k ht (e i), state k ht (j i), length k ht (e i), length k ht (j i)]

  · have per : G.dest.J0 = F.dest.J0 :=
      (mark_J0 _ (j false).le).trans (mark_J0 _ (h false).le).symm
    refine transferI ⟨(relMono hg (le_refl (lat F.b))).toAddMonoidHom,trivial⟩
      (relMono_injective hg) (mark F) (F.Λ.ml_atP_mono hg) per.le
      (F.Λ.mark_digit_mono hg le_rfl)
      (fun i => (range k ht (j i)).2) (fun i => mono_emit k ht (h i) (j i) hg le_rfl) ?_
    intro i
    rw [rate_eq k G (j i).le, rate_eq k F (h i).le, state k ht (j i), state k ht (h i),
      length k ht (j i), length k ht (h i), ShellBaseAPI.rate G, ShellBaseAPI.rate F]
    rw [show G.b = F.b from rfl]
    exact le_of_eq (by ring)

lemma refines (f : E.Finer F) (ht : 0 ≤ t) (h : Holds F N t) :
    Refines E.dest F.dest t (E.point P N t) (F.point P N t) := by
  have e : Holds E N t := h.widen f.top f.bot
  rw [← state k ht e, ← state k ht h]
  exact (transfer k f ht (a := fun _ => N) (fun _ => h)).const

end OAI.NumberTheory.Langlands.LatticeModifications.ShellProof
