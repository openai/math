module

public import OAI.NumberTheory.ShaAV.Bridge.Catalog
public import OAI.NumberTheory.ShaAV.Bridge.Branch

/-!
# Term tables for each job

Adapted from `ShaFiniteness.Spec.{Terms,Heights}`. Each job uses
all ordinary points and one switch point, as horizontal points on
twists. Combine the ordinary points into a vertical point on the same
twist as the switch point. Ordinary terms also allow scaling and
vertical torsion-offsetting, as specified by rows of the encoding.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

variable {X : AV} {F : Amb} {d : X.Defined F}
variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes} {m : Mark X u}
variable {K : Amb}

def Job.restrict (j : Job u) : Option (Fin u.d) → Requests u
  | none => .inr j
  | some i => .inl i

namespace Catalog

variable (C : Catalog d S p m)

def twist (i : Requests u) : Twist (X.auto d) := C.T.scale (scale i)

def ordinary (r : Row u) : Term (X.auto d) where
  T := (C.twist (.inl r.i)).scale r.c
  hor := r.c • C.point (.inl r.i)
  ver := r.c • C.point (.inl r.i) + mark m r.t

def fekete (j : Job u) : Term (X.auto d) where
  T := C.twist (.inr j)
  hor := C.point (.inr j)
  ver := ∑ i, j.edge i • C.point (.inl i)

def terms (j : Job u) : u.Index → Term (X.auto d)
  | none => C.fekete j
  | some k => C.ordinary (C.code.row k)

lemma defined (i) : (C.twist i).Defined (C.L i) (C.point i) :=
  (C.fine i).defined

lemma ordinary_over (r : Row u) :
    (C.ordinary r).T.Defined (C.L (.inl r.i)) (C.ordinary r).hor := by
  intro g hg
  simp only [ordinary, Twist.scale_act, C.defined _ g hg]

/-- For a given job, horizontal points of **all** terms are individually
defined over fields from the list of just d+1 requests. -/
lemma over_terms (j : Job u) (k) :
    ∃ i, (C.terms j k).T.Defined (C.L (j.restrict i)) (C.terms j k).hor := by
  cases k with
  | none => exact ⟨none, C.defined (.inr j)⟩
  | some k => exact ⟨some _, C.ordinary_over (C.code.row k)⟩

lemma killed_terms (j : Job u) (k) : (C.terms j k).T.Killed C.period := by
  cases k with
  | none => exact C.killed.scale _
  | some _ => exact (C.killed.scale _).scale _

lemma hor (h : C.Holds K) (j : Job u) (k) :
    (C.terms j k).T.Defined K (C.terms j k).hor := by
  obtain ⟨_, hd⟩ := C.over_terms j k
  exact hd.mono (h _)

lemma ver (h : C.Holds K) (j : Job u) (k) :
    (C.terms j k).T.Defined K (C.terms j k).ver := by
  cases k with
  | none =>
    intro g hg
    simp only [terms, fekete, twist, Twist.act_apply, ← GAction.actHom_apply,
      map_sum, map_zsmul, Twist.scale_coc, scale, Sum.elim_inr, Job.weight,
      Finset.sum_smul, mul_smul, ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have he := C.defined (.inl i) g (hg.mono (h _))
    rwa [twist, Twist.act_apply, Twist.scale_coc] at he
  | some k =>
    exact (C.hor h j (some k)).add_auto (h.fix _)

/-- Finite roster for the subsequent pole choice. -/
def Z : Set X :=
  Set.range (mark m) ∪ ⋃ (j : Job u) (k : u.Index), Set.range (C.terms j k).arg

lemma full (x : X) (hx : u.D • x = 0) : x ∈ C.Z := by
  obtain ⟨t, ht⟩ := m.surjective ⟨_, hx⟩
  exact .inl ⟨t, congrArg Subtype.val ht⟩

lemma mem [NumberField K] (j : Job u) (k) (σ : Gal(K/ℚ)) :
    (C.terms j k).z σ ∈ C.Z := by
  unfold Term.z
  split
  · exact .inr (Set.mem_iUnion₂.mpr ⟨j, k, _, rfl⟩)
  · exact C.full _ (smul_zero _)

lemma rat [IsGalois ℚ K] (h : C.Holds K) :
    ∀ z ∈ C.Z, X.Rat K z := by
  rintro z (⟨t, rfl⟩|hz)
  · exact h.grid t
  · obtain ⟨j, k, g, rfl⟩ := Set.mem_iUnion₂.mp hz
    exact (X.auto_defined_of_le d h.le).mp
      ((C.terms j k).arg_defined (C.hor h j k) (C.ver h j k) g)

lemma finite : C.Z.Finite := by
  refine (Set.finite_range _).union
    (Set.finite_iUnion (fun j => Set.finite_iUnion (fun k => ?_)))
  obtain ⟨_, hd⟩ := C.over_terms j k
  apply ((hd.smooth.finite_orbit F).image ((C.terms j k).ver - ·)).subset
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g⁻¹, (g⁻¹).property, rfl⟩, rfl⟩

section Heights

variable (facts : Facts X)
include facts

private lemma bits (i : Fin u.d) (c : ℤ) (hc : |c| ≤ u.W) :
    X.height (c • C.point (.inl i)) ≤ 1 / u.D := by
  rw [facts.zsmul _ (C.fine _).algebraic]
  grw [C.bound]
  rw [targetHeight]
  money only [hc]

variable [NumberField F]

omit facts in
private lemma scaled_alg (i : Fin u.d) (c : ℤ) :
    X.Rat alg (c • C.point (.inl i)) := by
  rw [← X.auto_smooth_iff d]
  exact ((X.auto_smooth_iff d).mpr (C.fine _).algebraic).zsmul _

private lemma vertical (j : Job u) : X.height (C.fekete j).ver ≤ 1 := by
  simp only [fekete]
  refine (facts.sum (fun i => C.scaled_alg i (j.edge i))).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum
    (fun i _ => C.bits facts i _ ((j.valid.1 i).trans (by exact_mod_cast u.W_pos))))
      (by positivity)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  money only

private lemma arg_height (t : Term (X.auto d)) {n} (hn : 0 < n) (k : t.T.Killed n)
    (h : t.T.Smooth t.hor) (v : t.T.Smooth t.ver) (g) :
    X.height (t.arg g) ≤ 2 * (X.height t.ver + X.height t.hor) := by
  have rat {x} (hx : t.T.Smooth x) : X.Rat alg x :=
    (X.auto_smooth_iff d).mp (t.T.smooth_iff.mp hx)
  refine (facts.sub (rat v) (rat (h.act g⁻¹))).trans ?_
  rw [Twist.act_apply, add_comm (t.T.coc _), facts.tors n
    ((X.auto_smooth_iff d).mp ((t.T.smooth_iff.mp h).act _))
    ((X.auto_smooth_iff d).mp (t.T.coc_smooth _)) hn (k _),
    X.auto_act, facts.act (d (g⁻¹).property) (rat h)]

lemma height [NumberField K] (h : C.Holds K) (j : Job u) (k) (σ : Gal(K/ℚ)) :
    X.height ((C.terms j k).z σ) ≤ u.allowance k := by
  unfold Term.z
  split
  · have hp : 0 < C.period := p.property.pos.trans_le C.timing.ple
    refine (arg_height facts _ hp (C.killed_terms j k)
      (C.hor h j k).smooth (C.ver h j k).smooth _).trans ?_
    cases k with
    | none =>
      rw [terms, ParamV.allowance]
      grw [C.vertical facts]
      simp only [fekete]
      grw [C.bound]
      rw [targetHeight]
      money only
    | some k =>
      simp only [terms, ordinary, ParamV.allowance]
      rw [facts.tors _ (C.scaled_alg _ _) ((h.grid _).mono (le_alg _)) u.D_pos (mark_tors ..)]
      grw [C.bits facts _ _ (C.code.row k).bound]
      money only
  · rw [facts.zero]
    cases k <;> rw [ParamV.allowance] <;> money only

end Heights

end Catalog

end SAV.Bridge
