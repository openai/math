module
public import OAI.NumberTheory.RankCircuits.Dynamo.Voice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Voice

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (v : Voice E V)

def force (t : ℝˢ) := v.D.cost (.burn (.one v.row t) spring)

/-- The Euler equation on indices 1 to K−1, hot endpoint clock t. -/
structure ArcLaw (K : ℕˢ) (t : ℝˢ) (f : ℕˢ → V.Pt) : Prop where
  legal_f : Legal f
  step (j) : 1 ≤ j → j < K →
    f j = (v.force (t - (j:ℝˢ)*tick)).prox weights
      (triple (f (j-1)) (f (j+1)) (f j))

namespace ArcLaw
variable {v} {K : ℕˢ} {t : ℝˢ} {f g : ℕˢ → V.Pt}
variable (h : v.ArcLaw K t f)
include h

theorem compare (hg : v.ArcLaw K t g) (s : K ≤ spanMax)
    {a u} (left : (f 0).d (g 0) ≤ a) (right : (f K).d (g K) ≤ a + u * rn K)
    {i} (hi : i ≤ K) :
    (f i).d (g i) ≤ a + u * rn i + rn K ^ 2 * (|u| * drift) := by
  have l := h.legal_f
  have m := hg.legal_f
  refine linear s (fun j => (f j).d (g j)) (by legal) ?_ left right i hi
  intro j p q
  rw [h.step j p q,hg.step j p q]
  refine ((Loss.stable _ _).d ..).trans ?_
  rw [weights_E]; exact le_rfl


theorem unique (hg : v.ArcLaw K t g) (s : K ≤ spanMax)
    (left : f 0 = g 0) (right : f K = g K) {i} (hi : i ≤ K) :
    f i = g i := by
  have b := h.compare hg s (a:=0) (u:=0) (by simp [left]) (by simp [right]) hi
  exact (Pt.d_eq_zero ..).mp (by cash)

theorem subarc {p L} (r : p+L ≤ K) :
    v.ArcLaw L (t - (p:ℝˢ)*tick) (fun j => f (p+j)) where
  legal_f := by have lf : Legal f := h.legal_f; legal
  step j lo hi := by
    conv_lhs => rw [h.step (p+j) (by xrtrop +cash) (by xrtrop +cash)]
    rw [show t - ((p+j:ℕˢ):ℝˢ)*tick = t - p*tick - j*tick by push_cast; ring,
        show p+j-1 = p+(j-1) by xrtrop +cash, add_assoc]

end ArcLaw

/-- Execution evaluating all knots of an arc stretching from hot clock t,
with the i-position as designated output (clamped when endpoint). -/
def segment (e : Template) (K : ℕˢ) (t : ℝˢ) (i : ℕˢ) :=
  v.D.path (arc K i e) (.one v.row (t-i*tick)) v.X

@[legal] theorem legal_segment : Legal v.segment := by unfold segment; legal

variable {e : Template} {K : ℕˢ} (h : Short e) (s : Size K) (t : ℝˢ) {i : ℕˢ}
include h s


omit h s in
private theorem root_arc (e : Template) (K i : ℕˢ) :
    (arc K i e).root = arcGate K i := Template.root_fork ..

omit h s in
private theorem arcGate_k (K i) : (arcGate K i).k = K := by standardize; rfl

theorem interior (b : i ≤ K) {j} (lo : 1 ≤ j) (hi : j < K) :
    (arc K i e).On ((arc K i e).along j) ∧
    (arc K i e).tag 0 (.one v.row (t-i*tick)) ((arc K i e).along j) =
      .burn (.one v.row (t-j*tick)) spring := by
  obtain ⟨a,m,u,_⟩ := (h.arc s b).knot (root_arc ..) lo (by rwa [arcGate_k])
  refine ⟨a,?_⟩
  rw [Template.tag,m,ite_eq_right (by standardize; simp), (h.arc s b).scale_zero a,
    Template.power,m,ite_eq_right (by standardize; simp),ite_eq_right (by standardize; simp),
    Template.fuel,Fuel.shift_one,u,
    show (arcGate K i).offset j = ((i:ℝˢ)-j)*tick by standardize; rfl,
    sub_mul,show t-i*tick + (i*tick-j*tick) = t-j*tick by ring]

theorem law (b : i ≤ K) :
    v.ArcLaw K t (v.segment e K t i) where
  legal_f := by legal
  step j lo hi := by
    unfold segment weights force
    rw [← (v.interior h s t b lo hi).2]
    refine v.D.knot _ _ (h.arc s b) (root_arc ..) lo (by rwa [arcGate_k]) ?_ _ _
    simp_rw [show ∀ k, (arcGate K i).edge k = edge k by standardize; intro; rfl]
    exact edge_ratio lo


theorem segment_ends (b : i ≤ K) :
    v.segment e K t i 0 = v.knot e t ∧
      v.segment e K t i K = v.knot e (t-K*tick) := by
  have shifted j (k : j ≤ K) : (e.shift (off i j)).Good :=
    let ⟨_,a,d⟩ := h
    (a.shift (b.trans s.2) (k.trans s.2)).good d
  have z := shifted 0 (by xrtrop +cash)
  have k := shifted K le_rfl
  have q := v.D.path_ends (.one v.row (t-i*tick)) v.X z k (h.arc s b)
    (by standardize; simp)
  rw [v.D.out_shift _ _ h.good z,v.D.out_shift _ _ h.good k,
      Fuel.shift_one,Fuel.shift_one,
      show t-i*tick + off i 0 = t by unfold off; push_cast; ring,
      show t-i*tick + off i K = t-K*tick by unfold off; ring,arcGate_k] at q
  exact q

theorem segment_posn (b : i ≤ K) :
    v.segment e K t i i = v.guess e K i (t-i*tick) := by
  obtain ⟨l,r⟩ := v.segment_ends h s t b
  by_cases left : i = 0
  · subst i; rw [l,guess_left]; push_cast; simp
  by_cases right : i = K
  · subst i; rw [r,guess_right]
  have mid : (arc K i e).root.mid = i := by
    rw [root_arc,show (arcGate K i).mid = posn K i by standardize; rfl]
    xrtrop +cash unfold [posn]
  rw [guess,pred,ite_eq_left (by xrtrop +cash),segment,knot,
    ← v.D.path_center _ _ (h.arc s b),mid]


theorem segment_guess (b : i ≤ K) {j} (d : j ≤ K) :
    v.segment e K t i j = v.guess e K j (t-j*tick) := by
  rw [← v.segment_posn h s t d]
  exact (v.law h s t b).unique (v.law h s t d) s.2
    ((v.segment_ends h s t b).1.trans (v.segment_ends h s t d).1.symm)
    ((v.segment_ends h s t b).2.trans (v.segment_ends h s t d).2.symm) d

end Voice
end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
