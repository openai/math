module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Policy.SitePolicy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Day

/-!
# Gates in the bunker: rational nonnegative fees; support geometry
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
open VDivR
variable {R : Roster} {S : Shape R}
variable {B : Bunker S}
variable {i j : B.I} {f : (B.M i).Transplant (B.M j)}

/-- A gate already modelled at i. -/
structure Jamb (B : Bunker S) (i : B.I) (a) : Prop where
  has : B.Has i a
  eff : Eff (B.rep i a)

def Latch (B : Bunker S) (a) := ∃ i, B.Jamb i a

/-- The closed side, on stages modeling a gate. -/
def side (B : Bunker S) (i : B.I) (a) := (B.M i).supp (B.rep i a)

variable {a b : B.Site → ℝ}

lemma Jamb.nonneg (h : B.Jamb i a) : 0 ≤ a :=
  h.has ▸ nonneg_fee h.eff.effective

lemma Jamb.latch (h : B.Jamb i a) : B.Latch a := ⟨i, h⟩

lemma Latch.mem (h : B.Latch a) : a ∈ B.costs :=
  h.elim fun _ d => d.has.mem

lemma Latch.nonneg (h : B.Latch a) : 0 ≤ a :=
  h.elim fun _ d => d.nonneg

namespace Policy
variable (p : B.Policy)
include p

lemma jamb {d : B.Fee i} (h : Eff d) : B.Jamb i (B.fee i d) :=
  ⟨B.has_fee .., by rwa [p.rep_fee]⟩

lemma latch {d : B.Fee i} (h : Eff d) : B.Latch (B.fee i d) := (p.jamb h).latch

lemma jamb_zero (i) : B.Jamb i 0 := by simpa using p.jamb (i := i) eff_zero

lemma latch_zero : B.Latch 0 :=
  (p.jamb_zero p.inhabited.some).latch


lemma jamb_scale (i : B.I) {q : ℚ} (hq : 0 ≤ q) :
    B.Jamb i (fun _ => q * B.depth i) := by
  simpa only [map_rat_smul, B.fee_scalar, Pi.smul_def, Rat.smul_def] using
    p.jamb (i := i) ((eff_scalar _).smul hq)

lemma jamb_depth (i : B.I) : B.Jamb i (fun _ => B.depth i) := by
  simpa only [B.fee_scalar] using p.jamb (i := i) (eff_scalar _)

lemma small_jamb (i : B.I) {ε : ℝ} (hε : 0 < ε) :
    ∃ c, B.Jamb i (fun _ => c) ∧ 0 < c ∧ c < ε := by
  obtain ⟨q,hq,h⟩ := exists_rat_btwn (div_pos hε (p.positive i))
  exact ⟨_,p.jamb_scale i (by exact_mod_cast hq.le),
    mul_pos hq (p.positive i), (lt_div_iff₀ (p.positive i)).mp h⟩

lemma jamb_above (ha : B.Jamb i a) (h : B.Below i j) : B.Jamb j a := by
  refine ⟨ha.has.above h,?_⟩
  obtain ⟨_,hf⟩ := h
  rw [p.rep_move ha.has hf]
  exact (p.transfer hf).eff ha.eff

lemma eventually_jamb (ha : B.Latch a) : ∀ᶠ i in B.skyfilter, B.Jamb i a := by
  obtain ⟨i,ha⟩ := ha
  exact (B.eventually_below i).mono fun _ => p.jamb_above ha

lemma jamb_add (ha : B.Jamb i a) (hb : B.Jamb i b) : B.Jamb i (a+b) := by
  refine ⟨ha.has.add hb.has,?_⟩
  rw [p.rep_add ha.has hb.has]
  exact ha.eff.add hb.eff

lemma jamb_smul (ha : B.Jamb i a) {q : ℚ} (hq : 0 ≤ q) : B.Jamb i (q • a) := by
  have e : B.fee i (q • B.rep i a) = q • a := by rw [map_rat_smul,ha.has]
  exact e ▸ p.jamb (ha.eff.smul hq)

lemma eff_fee {d : B.Fee i} (h : RealCoeff.Rational d) (g : 0 ≤ B.fee i d) : Eff d := by
  let r := (p.day i).rows.some
  exact r.eff h (r.nonneg ((p.fee_nonneg d).mp g))

lemma jamb_sub (ha : B.Jamb i a) (hb : B.Jamb i b) (h : b ≤ a) : B.Jamb i (a-b) := by
  refine ⟨ha.has.sub hb.has,p.eff_fee ?_ ?_⟩
  · rw [p.rep_sub ha.has hb.has]
    exact ha.eff.rational.sub hb.eff.rational
  · rwa [ha.has.sub hb.has,sub_nonneg]

lemma latch_add (ha : B.Latch a) (hb : B.Latch b) : B.Latch (a+b) := by
  have := p.neBot
  obtain ⟨_,ha,hb⟩ := ((p.eventually_jamb ha).and (p.eventually_jamb hb)).exists
  exact (p.jamb_add ha hb).latch

lemma latch_sub (ha : B.Latch a) (hb : B.Latch b) (h : b ≤ a) : B.Latch (a-b) := by
  have := p.neBot
  obtain ⟨_,ha,hb⟩ := ((p.eventually_jamb ha).and (p.eventually_jamb hb)).exists
  exact (p.jamb_sub ha hb h).latch

lemma latch_smul (ha : B.Latch a) {q : ℚ} (hq : 0 ≤ q) : B.Latch (q • a) :=
  ha.elim fun _ hi => (p.jamb_smul hi hq).latch


lemma latch_inf (ha : B.Latch a) (hb : B.Latch b) : B.Latch (a ⊓ b) := by
  have := p.neBot
  obtain ⟨i,ha,hb⟩ := ((p.eventually_jamb ha).and (p.eventually_jamb hb)).exists
  obtain ⟨j,f,hf,c,l,r,hc,hl,hr,ea,eb,ne⟩ := p.split i ha.eff hb.eff
  have apart : Disjoint (supp l) (supp r) := by
    refine Set.disjoint_left.mpr fun z h g => ?_
    obtain ⟨x,rfl⟩ := (p.day j).sees hl h
    exact Set.disjoint_left.mp ne (show x ∈ (B.M j).supp l from h) g
  have eq : a ⊓ b = B.fee j c := by
    rw [← ha.has,← hb.has,← fee_move hf,← fee_move hf (B.rep i b),
      ea,eb,map_add,map_add]
    funext x
    change min (B.fee j c x + B.fee j l x) (B.fee j c x + B.fee j r x) = _
    have n : B.fee j l x = 0 ∨ B.fee j r x = 0 := (x.gauge j).apart hl hr apart
    rcases n with h|h
    · rw [h,add_zero,min_eq_left (le_add_of_nonneg_right (nonneg_fee hr.effective x))]
    · rw [h,add_zero,min_eq_right (le_add_of_nonneg_right (nonneg_fee hl.effective x))]
  exact eq.symm ▸ p.latch hc

lemma side_move (ha : B.Jamb i a) (hf : f ∈ B.moves i j) :
    B.side j a = Space.ptMap f.sp ⁻¹' B.side i a := by
  unfold side
  rw [p.rep_move ha.has hf]
  exact (p.transfer hf).supp ha.eff

end Policy

/-- Site touching a special point, detecting support of all gates
and ensuring free correction of curvature by any effective fee
with zero reading there. -/
structure Clasp (B : Bunker S) (i : B.I) (x : (B.M i).special.space.Pt) (s : B.Site) :
    Prop where
  side {a : _} : B.Jamb i a → (x ∈ B.side i a ↔ 0 < a s)
  free {d} : Effective d → B.fee i d s = 0 →
    (B.M i).cl d ∈ (B.M i).special.gd.weakAt x

namespace Policy
variable (p : B.Policy)
include p

lemma clasp (i : B.I) (x) : ∃ s, B.Clasp i x s := by
  obtain ⟨t,ht⟩ := (p.day i).center x
  obtain ⟨s,hs⟩ := p.realize i t
  have mem {d} (hd : Eff d) : x ∈ (B.M i).supp d ↔ 0 < B.fee i d s := by
    rw [(p.day i).mem_supp_iff ht hd, hs, mul_pos_iff_of_pos_left (p.positive i)]
  refine ⟨s,?_,?_⟩
  · intro a ha
    exact (mem ha.eff).trans (by rw [ha.has])
  · intro d hd h
    induction hd with
    | eff hd =>
      exact (p.day i).weakAt hd (by rw [mem hd,h]; exact lt_irrefl _)
    | add hd he dd de =>
      rw [map_add,Pi.add_apply] at h
      obtain ⟨h,h'⟩ := (add_eq_zero_iff_of_nonneg (nonneg_fee hd s) (nonneg_fee he s)).mp h
      rw [map_add]
      exact add_mem (dd h) (de h')
    | smul hd ht dd =>
      rcases ht.eq_or_lt with h0|ht
      · rw [← h0,zero_smul,map_zero]
        exact zero_mem _
      · rw [map_smul,Pi.smul_apply,smul_eq_mul] at h
        rw [map_smul]
        exact PointedCone.smul_mem _ ht.le (dd ((mul_eq_zero.mp h).resolve_left ht.ne'))

lemma side_sub (ha : B.Jamb i a) (hb : B.Jamb i b) (h : ∀ s, 0 < a s → 0 < b s) :
    B.side i a ⊆ B.side i b := by
  intro x
  obtain ⟨s,g⟩ := p.clasp i x
  rw [g.side ha,g.side hb]
  exact h s

lemma side_disjoint (ha : B.Jamb i a) (hb : B.Jamb i b)
    (h : ∀ s, 0 < a s → ¬0 < b s) : Disjoint (B.side i a) (B.side i b) := by
  refine Set.disjoint_left.mpr fun x => ?_
  obtain ⟨s,g⟩ := p.clasp i x
  rw [g.side ha,g.side hb]
  exact h s

end Policy
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
