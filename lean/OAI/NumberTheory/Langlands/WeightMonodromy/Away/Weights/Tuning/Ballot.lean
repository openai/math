module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Tuning
import OAI.NumberTheory.Langlands.SplitFinite
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.IncidenceLaw.AtlasGraph

/-!
# Marking walk edges with primes

Prime-weighted vertical band poll from a full route.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open Incidence PNT Finset Real RankMotion

namespace Tuning

variable (s : Tuning)

def zone : Set ℝ := Set.Icc (max (s.T/2) ((1-s.δ)*s.T)) ((1+s.δ)*s.T)

abbrev Sites (G : Type) [Fintype G] : s.ID → Type := fun b => (s.U G b).Vert

def token {G : Type} [Fintype G] (x : Sigma (s.Sites G)) : G :=
  (s.U G x.1).label x.2

variable {V G : Type} [Fintype V]

structure Bulk (P : Route V G) (q : V → Nat.Primes) (tracked : Finset Nat.Primes) : Prop where
  size : P.toScale = s.size
  cover (p) : primes.L p ∈ s.zone → p ∈ tracked
  active (v) : primes.L (q v) ∈ s.zone → v ∈ P.active
  logP (v) : primes.L (q v) = P.logP v
  sum (f : Nat.Primes → ℝ) : ∑ v, P.n v * f (q v) = ∑ p ∈ tracked, f p

variable [Fintype G]

lemma zone_mem {i : s.Row} {b : s.ID} {x t : ℝ}
    (hx : x ∈ (s.U G b).I) (ht : x + t ∈ (s.Q G i).I) :
    t ∈ s.zone := by
  change s.y s.T b - s.L ≤ x ∧ x < s.y s.T b at hx
  change s.x s.T i - 2*s.L ≤ x+t ∧ x+t < s.x s.T i at ht
  constructor
  · linarith [s.tuned.valid.early i b]
  · linarith [s.tuned.valid.late i b]

variable [Nonempty G] {s}

lemma rep_mem {b : s.ID} (h : s.Sites G b) :
    ((s.U G b).seg h).rep ∈ (s.U G b).I := by
  have a := s.good G b
  exact ⟨(a.seg_le h).1.trans (a.seg_pos h).lt_rep.le,
    (a.seg_pos h).rep_lt.trans_le (a.seg_le h).2⟩

namespace Bulk

variable {P : Route V G} {q : V → Nat.Primes} {t : Finset Nat.Primes}
  (a : s.Bulk P q t) (hp : P.Ranged)

include a hp

lemma zone {i : s.Row} {b : s.ID} {v h z}
    (l : P.Link (s.Q G i) (s.U G b) z h v) : primes.L (q v) ∈ s.zone := by
  have c := s.connect hp a.size i b
  have e := (l.pred c.lowGood c.back).mem_highStar (c.highGood.seg_pos h).rep_mem
  rw [a.logP]
  exact s.zone_mem (rep_mem h) (Route.mem_highStar.mp e).2.1

lemma marks (i : s.Row) :
    ∃ m : Sigma (s.Sites G) → (s.coarse G i).Vert → Nat.Primes,
      ∀ b h z v, P.Link (s.Q G i) (s.U G b) z h v → m ⟨b,h⟩ (s.group G i z) = q v := by
  have one (x : Sigma (s.Sites G)) (y : (s.coarse G i).Vert) :
      ∃ p, ∀ z v, P.Link (s.Q G i) (s.U G x.1) z x.2 v →
        s.group G i z = y → p = q v := by
    by_cases h : ∃ z v, P.Link (s.Q G i) (s.U G x.1) z x.2 v ∧ s.group G i z = y
    · obtain ⟨z,v,l,e⟩ := h
      refine ⟨q v, fun z' v' l' e' => ?_⟩
      have c := s.connect hp a.size i x.1
      have r := c.unique z z' x.2 v v' (e.trans e'.symm)
        (l.overlap c.lowGood) (l'.overlap c.lowGood)
      rw [← a.logP, ← a.logP] at r
      have eq : ((q v).val : ℝ) = (q v').val :=
        log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast (q v).prop.pos))
          (Set.mem_Ioi.mpr (by exact_mod_cast (q v').prop.pos)) r
      exact Subtype.ext (by exact_mod_cast eq)
    · exact ⟨⟨2, Nat.prime_two⟩, fun z v l e => (h ⟨z,v,l,e⟩).elim⟩
  choose m hm using one
  exact ⟨m, fun b h z v l => hm _ _ z v l rfl⟩

open scoped Classical in
lemma band (i : s.Row) (j : s.Col) (h : s.Sites G (i,j))
    (m : (s.coarse G i).Vert → Nat.Primes)
    (hm : ∀ z v, P.Link (s.Q G i) (s.U G (i,j)) z h v → m (s.group G i z) = q v) :
    ∃ u, Band s.L (timeAt s.L s.T j) u ∧
      ∀ w : Nat.Primes → ℝ, ∑ y,
        P.highProb (s.Q G i) (s.U G (i,j)) (s.group G i) h y * w (m y) = avg w u := by
  let x := ((s.U G (i,j)).seg h).rep
  have hx : x ∈ _ := rep_mem h
  have he : s.x s.T i - timeAt s.L s.T j - s.L ≤ x ∧
      x < s.x s.T i - timeAt s.L s.T j := hx
  let ok (p) := x + primes.L p ∈ (s.Q G i).I
  have test (p) : ok p ↔ s.x s.T i - 2*s.L ≤ x + primes.L p ∧ x + primes.L p < s.x s.T i :=
    Iff.rfl
  refine ⟨t.filter ok, ⟨?_,?_⟩, ?_⟩
  · intro p lo hi
    have h := (test p).mpr (by constructor <;> linarith)
    exact mem_filter.mpr ⟨a.cover _ (s.zone_mem hx h),h⟩
  · intro p hp
    have h := (test p).mp (mem_filter.mp hp).2
    constructor <;> linarith
  let star := P.highStar (s.Q G i).toSide x ((s.U G (i,j)).label h)
  have f : star = univ.filter (fun v => ok (q v)) := by
    ext v
    rw [show v ∈ star ↔ _ from Route.mem_highStar, mem_filter, and_iff_right (mem_univ _), ← a.logP]
    exact ⟨fun e => e.2.1, fun r => ⟨a.active _ (s.zone_mem hx r),r,mem_univ _⟩⟩
  have bulk (w : Nat.Primes → ℝ) :
      ∑ v ∈ star, P.n v * P.logP v * w (q v) = ∑ p ∈ t.filter ok, primes.L p * w p := by
    rw [f, sum_filter, sum_filter, ← a.sum]
    simp only [mul_ite, ← a.logP, mul_assoc, mul_zero]
    rfl
  intro w
  refine ((s.connect hp a.size i (i,j)).high_avg hp h (w ∘ m) (w ∘ q)
    (fun z v l => congrArg w (hm z v l))).trans ?_
  exact congrArg₂ _ (bulk w) (show _ = ∑ p ∈ t.filter ok, primes.L p by
    simpa using bulk (fun _ => 1))

omit hp

lemma polls {Reg : Finset G → Prop} (r : P.Regular Reg) (reg : Reg univ)
    {C : Ac.{0}} [Abel C] [Measured C] {X : C} (l : len C X = 1)
    {A : Atlas G (Sb X)} (law : IncidenceLaw P rk A Reg)
    (c : Chart X (s.Sites G)) (sub : ∀ b h, (c b).block h ≤ A.high (s.U G b) h)
    {Data : Type} {ok : Sigma (s.Sites G) → Data → Nat.Primes → Prop} (store : G → Data)
    (tick : ∀ x g v, primes.L (q v) ∈ s.zone → P.frob v g = s.token x → ok x (store g) (q v)) :
    Polls s.L s.δ s.T c ok := by
  let hp := r.toRanged
  have : Nontrivial s.Row := Fintype.one_lt_card_iff_nontrivial.mp (by
    simpa [Schedule.Row] using (show 1 < s.n from s.hn))
  have v : P.vol = 1 := (congrArg Scale.vol a.size).trans s.vol
  intro i
  obtain ⟨j,ne⟩ := exists_ne i
  obtain ⟨m,hm⟩ := a.marks hp i
  refine ⟨(s.coarse G i).Vert, inferInstance,
    fun x => P.highProb (s.Q G i) (s.U G x.1) (s.group G i) x.2,
    m, store ∘ (s.coarse G i).label, _, le_rfl, ?_, ?_,
    fun k h => a.band hp i k h _ (hm _ _)⟩
  · have : Nonempty s.ID := ⟨(i,0)⟩
    refine law.graph_high (Sb.rk_bot X) (((Sb.rk_top X).trans l).trans v.symm) r ?_ ?_ ?_
      (s.U G) (s.disjoint G ne.symm)
      (s.connect hp a.size i) (s.connect hp a.size j) (fun _ => reg) reg reg sub ?_
    · rw [a.size]
      exact s.tuned.accurate
    · refine inv_le_one_of_one_le₀ (one_le_pow₀ ?_)
      exact_mod_cast (show 0 < scale s.T by unfold scale; positivity)
    · simp [Schedule.ID, BandID]
    · intro b
      rw [Split.sup_block, Sb.rk_top, l, v, sub_self]
      positivity
  · rintro ⟨b,h⟩ y p
    obtain ⟨z,rfl,v,l⟩ := Route.highProb_link p
    rw [hm b h z v l]
    have e := a.zone hp l
    exact ⟨tick ⟨b,h⟩ ((s.Q G i).label z) v e l.label,
      (le_max_right _ _).trans e.1, e.2⟩

end Bulk
end Tuning

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
