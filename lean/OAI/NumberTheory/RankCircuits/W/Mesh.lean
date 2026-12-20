module

public import OAI.NumberTheory.RankCircuits.World
public import OAI.NumberTheory.RankCircuits.Spectrum.Test

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set
open scoped Pointwise

section
variable {E : Type} {U V : Set (FloorSpace E)}

lemma HBd.mono (hU : HBd U) (h : V ⊆ U) : HBd V :=
  let ⟨a,b,g⟩ := hU; ⟨a,b,h.trans g⟩

lemma PosBand.mono (hU : PosBand U) (h : V ⊆ U) : PosBand V :=
  let ⟨a,b,ha,g⟩ := hU; ⟨a,b,ha,h.trans g⟩

lemma PosBand.fst_pos (hU : PosBand U) {q} (hq : q ∈ U) : 0 < q.fst :=
  let ⟨_,_,ha,g⟩ := hU; ha.trans (g hq).1

variable [NormedAddCommGroup E]

lemma PosBand.zero_notMem (hU : PosBand U) : 0 ∉ U := fun h => lt_irrefl 0 (hU.fst_pos h)

variable [InnerProductSpace ℝ E]

lemma HBd.smul (hU : HBd U) {t : ℝ} (ht : 0 < t) : HBd (t • U) := by
  obtain ⟨a,b,h⟩ := hU
  refine ⟨t*a,t*b,?_⟩
  rintro _ ⟨q,hq,rfl⟩
  exact ⟨mul_lt_mul_of_pos_left (h hq).1 ht, mul_lt_mul_of_pos_left (h hq).2 ht⟩

end


variable {S : Scene}

namespace Frame
variable (F : Frame S)

@[expose] def below (a : ℝ) : Set F.M := {q | q.fst < a}
@[expose] def above (a : ℝ) : Set F.M := {q | a < q.fst}

lemma below_eq (a : ℝ) : F.below a = half F.H a := by ext; rw [mem_half,F.inner_H]; rfl
lemma above_eq (a : ℝ) : F.above a = half (-F.H) (-a) := by ext; rw [mem_half,inner_neg_left,F.inner_H,neg_lt_neg_iff]; rfl
lemma below_cell {a : ℝ} (ha : a ≠ 0) : IsCell (F.below a) :=
  F.below_eq a ▸ isCell_half _ ha
lemma above_cell {a : ℝ} (ha : a ≠ 0) : IsCell (F.above a) :=
  F.above_eq a ▸ isCell_half _ (neg_ne_zero.mpr ha)

lemma strip_cell {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsCell (strip a b : Set F.M) := (F.above_cell ha).inter (F.below_cell hb)

end Frame

lemma exists_level {a b : ℝ} (h : a < b) : ∃ c ≠ 0, a < c ∧ c < b := by
  obtain ⟨c,hc,hc'⟩ := exists_between h
  by_cases h : c = 0
  · subst c
    obtain ⟨d,g,g'⟩ := exists_between hc
    exact ⟨d,g'.ne,g,g'.trans hc'⟩
  · exact ⟨c,h,hc,hc'⟩

namespace Action
variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
  (p : Action S K A) (F : Frame S) {U V : Set F.M} {x y : A}
  {a b ε : ℝ}


lemma e_subset (hU : IsCell U) (hV : IsCell V) (h : U ⊆ V) (x) :
    p.e F U (p.e F V x) = p.e F U x := by rw [p.inter F hU hV, inter_eq_left.mpr h]

lemma support_mono (hU : IsCell U) (hV : IsCell V) (h : U ⊆ V)
    (hx : p.e F U x = x) : p.e F V x = x := by
  rw [← hx,p.inter F hV hU,inter_eq_right.mpr h]

lemma project_support (hU : IsCell U) (hV : IsCell V) (hx : p.e F U x = x) :
    p.e F U (p.e F V x) = p.e F V x := by
  rw [p.inter F hU hV, inter_comm, ← p.inter F hV hU, hx]

lemma hcut (hU : IsCell U) (ha : a ≠ 0) (x) :
    p.e F (U ∩ F.below a) x + p.e F (U ∩ F.above a) x = p.e F U x := by
  rw [F.above_eq,F.below_eq]
  exact p.cut F ⟨hU,F.H_ne_zero,fun _ => ha⟩ x

lemma hsplit (ha : a ≠ 0) (x) : p.e F (F.below a) x + p.e F (F.above a) x = x := by
  simpa [p.univ] using p.hcut F IsCell.univ ha x

/-- Nonnegative horizontal support. -/
@[expose] def Forward (x : A) : Prop := ∀ a < 0, p.e F (F.above a) x = x

variable {p F}


lemma Forward.add (hx : p.Forward F x) (hy : p.Forward F y) : p.Forward F (x+y) := by
  intro a ha; rw [map_add,hx a ha,hy a ha]

lemma Forward.project (hx : p.Forward F x) (hU : IsCell U) :
    p.Forward F (p.e F U x) :=
  fun a ha => p.project_support F (F.above_cell ha.ne) hU (hx a ha)

lemma Forward.mul (hx : p.Forward F x) (hy : p.Forward F y) : p.Forward F (x*y) := by
  intro a ha
  have g : a/2 < 0 := by linarith
  apply p.mul F (F.above_cell g.ne) (F.above_cell g.ne) (F.above_cell ha.ne)
    _ (hx _ g) (hy _ g)
  rintro _ ⟨q,hq,r,hr,rfl⟩
  change a < q.fst + r.fst
  simpa using add_lt_add (show a/2 < q.fst from hq) (show a/2 < r.fst from hr)

lemma forward_pos (hU : IsCell U) (h : PosBand U) (hx : p.e F U x = x) :
    p.Forward F x :=
  fun _ ha => p.support_mono F hU (F.above_cell ha.ne) (fun _ g => ha.trans (h.fst_pos g)) hx

/-- To compute bounded output of forwarded signals we may truncate. -/
lemma trunc_left (hy : p.Forward F y) (hU : IsCell U) (ha : 0 < a) (h : U ⊆ F.below a)
    (hb : a < b) :
    p.e F U (p.e F (F.below b) x * y) = p.e F U (x*y) := by
  have gd : a-b < 0 := sub_neg.mpr hb

  have gb := (ha.trans hb).ne'
  have eq : p.e F U (p.e F (F.above b) x * y) = 0 := by
    apply p.disjoint_range F hU (F.above_cell ha.ne')
      (disjoint_left.mpr fun q hq => (show q.fst < a from h hq).not_gt)
    apply p.mul F (F.above_cell gb) (F.above_cell gd.ne) (F.above_cell ha.ne')
      _ (p.idempotent F (F.above_cell gb) _) (hy _ gd)
    rintro _ ⟨q,hq,r,hr,rfl⟩
    change a < q.fst + r.fst
    simpa using add_lt_add (show b < q.fst from hq) (show a-b < r.fst from hr)
  conv => rhs; rw [← p.hsplit F gb x,add_mul,map_add,eq,add_zero]

variable (p F)

/-- To prove an additive property on horizontal slab, may check on thin subcells. -/
lemma mesh (hU : IsCell U) (hb : HBd U) (x : A) (hε : 0 < ε)
    (P : A → Prop) (P0 : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (thin : ∀ (V : Set F.M), IsCell V → V ⊆ U → V.Nonempty →
      ∀ c : ℝ, (∀ q ∈ V, |q.fst-c| < ε) → P (p.e F V x)) :
    P (p.e F U x) := by
  obtain ⟨a,b,h⟩ := hb
  suffices aux : ∀ (n : ℕ) (V : Set F.M), IsCell V → V ⊆ U →
      ∀ a, V ⊆ strip a b → b-a < (n:ℝ)*ε → P (p.e F V x) by
    obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/ε)
    exact aux n U hU Subset.rfl a h ((div_lt_iff₀ hε).mp hn)
  intro n
  induction n with
  | zero =>
    intro V _ _ c g h
    push_cast at h
    rw [show V = ∅ from not_nonempty_iff_eq_empty.mp (by
      rintro ⟨q,hq⟩; linarith [(g hq).1,(g hq).2]), p.empty]
    exact P0
  | succ n ih =>
    intro V hV hVU a g h
    obtain ⟨c,hc,c1,c2⟩ := exists_level (show a+ε < a+2*ε by linarith)
    rw [← p.hcut F hV hc]
    apply add
    · rcases (V ∩ F.below c).eq_empty_or_nonempty with e|e
      · rwa [e,p.empty]
      apply thin _ (hV.inter (F.below_cell hc)) (inter_subset_left.trans hVU) e (a+ε)
      rintro q ⟨qv,qc⟩
      rw [abs_lt]
      change q.fst < c at qc
      constructor <;> linarith [(g qv).1]
    · apply ih _ (hV.inter (F.above_cell hc)) (inter_subset_left.trans hVU) c
        (fun _ hq => ⟨hq.2,(g hq.1).2⟩)
      push_cast at h
      linarith

/-- Horizontal convolution mesh lemma. -/
lemma mesh_mul (hx : p.Forward F x) (hy : p.Forward F y)
    (hU : IsCell U) (hb : HBd U) (hε : 0 < ε)
    (P : A → Prop) (P0 : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (thin : ∀ (V W : Set F.M), IsCell V → IsCell W → HBd V → HBd W →
      ∀ c d : ℝ, (∀ q ∈ V, |q.fst-c| < ε) → (∀ q ∈ W, |q.fst-d| < ε) →
      (∃ q ∈ U, |q.fst-(c+d)| < ε) → P (p.e F U (p.e F V x * p.e F W y))) :
    P (p.e F U (x*y)) := by
  obtain ⟨a,ha⟩ : ∃ a > 0, U ⊆ F.below a := by
    obtain ⟨_,b,h⟩ := hb
    exact ⟨max 1 b, lt_of_lt_of_le one_pos (le_max_left ..),
      fun _ g => (h g).2.trans_le (le_max_right ..)⟩
  obtain ⟨ha,h⟩ := ha
  obtain ⟨b,gb⟩ := exists_gt a
  have bh := (ha.trans gb).ne'
  rw [← trunc_left hy hU ha h gb,mul_comm,
    ← trunc_left (hx.project (F.below_cell bh)) hU ha h gb,mul_comm,
    ← hx (-1) (by norm_num),← hy (-1) (by norm_num)]
  have mn : (-1 : ℝ) ≠ 0 := by norm_num
  rw [p.inter F (F.below_cell bh) (F.above_cell mn),p.inter F (F.below_cell bh) (F.above_cell mn),
    inter_comm]
  have hS : HBd (strip (-1) b : Set F.M) := ⟨_,_,Subset.rfl⟩
  have t : 0 < ε/4 := by positivity
  refine p.mesh F (F.strip_cell mn bh) hS x t (fun z =>
    P (p.e F U (z * p.e F (strip (-1) b) y))) (by simpa)
    (by intros; rw [add_mul,map_add]; exact add _ _ (by assumption) (by assumption)) ?_
  intro V hV v _ c hc
  refine p.mesh F (F.strip_cell mn bh) hS y t (fun z =>
    P (p.e F U (p.e F V x * z))) (by simpa)
    (by intros; rw [mul_add,map_add]; exact add _ _ (by assumption) (by assumption)) ?_
  intro W hW w _ d hd
  obtain ⟨l,hl,hl1,hl2⟩ := exists_level (show c+d-ε < c+d-ε/2 by linarith)
  obtain ⟨r,hr,hr1,hr2⟩ := exists_level (show c+d+ε/2 < c+d+ε by linarith)
  by_cases g : Disjoint U (strip l r)
  · have m : V + W ⊆ strip l r := by
      rintro _ ⟨q,hq,s,hs,rfl⟩
      change q.fst + s.fst ∈ Ioo l r
      constructor <;> linarith [abs_lt.mp (hc _ hq),abs_lt.mp (hd _ hs)]
    have hs := F.strip_cell hl hr
    rwa [p.disjoint_range F hU hs g (p.mul F hV hW hs m (p.idempotent F hV x)
      (p.idempotent F hW y))]
  · obtain ⟨q,hq,hs⟩ := not_disjoint_iff.mp g
    have t' : ε/4 < ε := by linarith
    refine thin _ _ hV hW (hS.mono v) (hS.mono w) c d (fun q h => (hc q h).trans t')
      (fun q h => (hd q h).trans t') ⟨q,hq,abs_lt.mpr ?_⟩
    constructor <;> linarith [hs.1,hs.2]

end Action

lemma mul_cont (d : ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ ε > 0, ∀ a b : ℝ, |a-b| < ε → |a*d-b*d| < t := by
  have h : 0 < |d| + 1 := by positivity
  refine ⟨t / (|d|+1), by positivity, fun a b g => ?_⟩
  rw [← sub_mul, abs_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (abs_nonneg _)) ((lt_div_iff₀ h).mp g)

end OAI.NumberTheory.RankCircuits.Spectrum
