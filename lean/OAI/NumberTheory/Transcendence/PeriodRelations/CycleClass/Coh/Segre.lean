module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Numerical
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Actions
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.ProjectiveTrace
import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Grassmannian

/-!
# Segre generation and closure of algebraic classes
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

namespace Core

open RationalCycle

variable [IsAlgClosed k] [CharZero E] [CycleIntersection] [ChernIdentities.{u}]
variable (r : H.Core c t)
include r

section

variable (p : PC X d) (τ : Tests X)
include p

/-- Recover BundleFormula coefficients of all powers, by triangularity. -/
lemma coefficient (V : SheafM X.X) (n) (h : V.VBOfRank (n+1))
    (m : ℕ) (a : Fin (n+1) → H.Total X) :
    let D := τ V n h
    H.pbfTotal D.π (n+1) (c D.space D.L) a = (H.cTotal c D.space D.L)^m →
    ∀ j, a j ∈ polys c τ := by
  intro D eqn
  have hp := pb_sp p.sp D.pb
  have := D.pb.smooth
  let z := H.cTotal c D.space D.L
  let s (i : ℕ) := H.push t D.π (z ^ i)
  have lo (i : ℕ) (hi : i < n) : s i = 0 := r.segre_neg p hp D.pb.family hi
  have eq : s n = 1 := r.segre_zero p hp D.pb.family
  have mem (i : ℕ) : s i ∈ polys c τ := by
    rcases lt_trichotomy i n with h'|rfl|h'
    · rw [lo i h']; exact zero_mem _
    · rw [eq]; exact one_mem _
    · rw [show i = n + ((i-n-1)+1) by omega]
      exact r.segre_mem p.sp τ V n h _
  have system (i : ℕ) :
      s (i + m) = ∑ j : Fin (n+1), s (i+j) * a j := by
    unfold s z
    rw [pow_add, ← eqn, pbfTotal_apply, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_assoc, r.push_pull r.toLaw hp p.sp, pow_add]; rfl
  refine fun j => wellFounded_gt.induction (C := fun j => a j ∈ polys c τ) j fun j ih => ?_
  let i := n - j
  have he := system i
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), show i+j = n by omega,
    eq, one_mul] at he
  rw [← sub_eq_of_eq_add he]
  refine sub_mem (mem _) (sum_mem fun k hk => ?_)
  rcases (Finset.mem_erase.mp hk).1.lt_or_gt with h'|h'
  · rw [lo _ (by omega), zero_mul]; exact zero_mem _
  · exact mul_mem (mem _) (ih _ h')

variable [TraceThm.{u}]

lemma psum_mem (e : K0 X.X) (i : ℕ) :
    H.incl X _ (H.psum c X i e) ∈ polys c τ := by
  induction e using KGroup.induction with
  | zero => simp
  | add _ _ hi hj => rw [map_add, map_add]; exact add_mem hi hj
  | neg _ hi => rw [map_neg, map_neg]; exact neg_mem hi
  | mk V hv =>
    obtain ⟨n,h⟩ : ∃ n, V.VBOfRank n := by
      obtain ⟨x,g⟩ := p.generic
      have (x : (TopSite X.X).pt) : Nontrivial (X.X.𝒪 x) :=
        inferInstanceAs (Nontrivial (X.X.Os x))
      refine ⟨rk V x, ModSh.vbOfRank_iff_vb_finrank.mpr ⟨hv, fun y => ?_⟩⟩
      have hy := (g.specializes (Set.mem_univ y)).map (rk_continuous hv)
      exact hy.eq.symm
    cases n with
    | zero =>
      rw [KGroup.mk_zero hv, map_zero, map_zero]
      · exact zero_mem _
      intro x
      exact (h.exists_basis x).some.repr.injective.subsingleton
    | succ n =>
      let D := τ V n h
      have hp := pb_sp p.sp D.pb
      choose a ha using fun j : Fin (n+1) =>
        (r.pbfTotal_bijective p.sp hp D.π D.pb.family).2
          (H.cTotal c D.space D.L ^ (i+j))
      rw [show KGroup.mk _ hv = K0.mk h.vb from rfl,
        TraceThm.trace r.splitting p.sp h D.π D.pb i a ha]
      exact sum_mem fun j _ => r.coefficient p τ V n h _ _ (ha j) j

lemma ch_mem_poly (e : K0 X.X) (i : ℕ) :
    H.incl X _ (H.ch c X i e) ∈ polys c τ := by
  have h := polys_rat (i.factorial:ℚ)⁻¹ (r.psum_mem p τ e i)
  rwa [← factorial_ch, map_nsmul, Rat.cast_inv, Rat.cast_natCast,
    ← Nat.cast_smul_eq_nsmul E, inv_smul_smul₀ (by exact_mod_cast i.factorial_ne_zero)] at h

lemma polys_of_alg {x} (h : x ∈ H.alg (H.cycle c) X) : x ∈ polys c τ := by
  obtain ⟨z,rfl⟩ := (H.alg_iff_qcl c _).mp h
  clear h
  induction z using RationalCycle.induction with
  | zero => simp
  | add _ _ hi hj => rw [map_add]; exact add_mem hi hj
  | smul q _ hi => rw [qcl_smul]; exact polys_rat q hi
  | prime y =>
    rw [qcl_prime, H.prime_eq_ch c X y (coheight_eq X y)]
    exact r.ch_mem_poly p τ _ _

end

omit [IsAlgClosed k] [CharZero E] [CycleIntersection] [ChernIdentities.{u}] in
lemma sum_id (p : Parts X) (x : H.Total X) :
    ∑ i, H.push t (p.f i) (H.pullTotal (p.f i) x) = x := by
  refine r.ext_left p.sp fun z => ?_
  conv => rhs; rw [r.trace_partition p.sp p.f p.part]
  rw [Finset.sum_mul, map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [r.trace_push_mul p.sp, r.pullTotal_mul (p.good i) p.sp]

omit [IsAlgClosed k] in
lemma alg_parts (p : Parts X) (x : H.Total X) :
    x ∈ H.alg (H.cycle c) X ↔
      ∀ i, H.pullTotal (p.f i) x ∈ H.alg (H.cycle c) (p.U i) := by
  constructor
  · intro h i
    obtain ⟨z,rfl⟩ := (H.alg_iff_qcl c _).mp h
    rw [← r.pull_cycle (p.good i) p.sp _ inferInstance]
    exact H.qcl_alg c _
  · intro h
    rw [← r.sum_id p x]
    exact sum_mem fun i _ => r.alg_push (p.good i) p.sp _ (h i)

variable [ProjectiveBundles] [TraceThm.{u}]

lemma ch_alg (hx : SP X) (i : ℕ) (e : K0 X.X) :
    H.incl X _ (H.ch c X i e) ∈ H.alg (H.cycle c) X := by
  let p := hx.parts
  refine (r.alg_parts p _).mpr fun j => ?_
  rw [pullTotal_incl, r.splitting.power.pull_ch (p.good j) hx]
  obtain ⟨τ⟩ := tests (p.good j)
  exact r.alg_of_polys (p.good j) (r.ch_mem_poly (p.pc j) τ _ _)

lemma alg_mul (hx : SP X) {x y} (h : x ∈ H.alg (H.cycle c) X)
    (g : y ∈ H.alg (H.cycle c) X) : x * y ∈ H.alg (H.cycle c) X := by
  let p := hx.parts
  rw [r.alg_parts p] at h g ⊢
  intro i
  obtain ⟨τ⟩ := tests (p.good i)
  rw [r.pullTotal_mul (p.good i) hx]
  exact r.alg_of_polys (p.good i) (mul_mem (r.polys_of_alg (p.pc i) τ (h i))
    (r.polys_of_alg (p.pc i) τ (g i)))

lemma alg_pull (hx : SP X) (hy : SP Y) (f : X ⟶ Y) {y} (h : y ∈ H.alg (H.cycle c) Y) :
    H.pullTotal f y ∈ H.alg (H.cycle c) X := by
  obtain ⟨z,rfl⟩ := (H.alg_iff_qcl c _).mp h
  clear h
  induction z using RationalCycle.induction with
  | zero => simp
  | add _ _ hi hj => rw [map_add, map_add]; exact add_mem hi hj
  | smul q _ hi => rw [qcl_smul, map_smul]; exact alg_rat q hi
  | prime y =>
    rw [qcl_prime, H.prime_eq_ch c Y y (coheight_eq Y y), pullTotal_incl,
      r.splitting.power.pull_ch hx hy]
    exact r.ch_alg hx _ _

lemma theory : H.Theory c (H.cycle c) t where
  __ := r
  trace_pt hx _ x h cx := by rw [incl_cycle_prime, r.trace_prime hx x cx]
  alg_mul := r.alg_mul
  alg_pull := r.alg_pull
  alg_push := r.alg_push
  trace_alg := r.trace_alg
  alg_one hx := by rw [← r.unit hx]; exact H.qcl_alg c _
  alg_c1 hx L := by
    rw [← r.splitting.power.ch_one_line hx L]
    exact r.ch_alg hx 1 _

end Core

/-! ## Numerical criterion -/

open RationalCycle

variable [IsAlgClosed k] [CharZero E] [CycleIntersection] [ChernIdentities.{u}]

namespace Strong

variable (s : H.Strong c t)
include s

omit [IsAlgClosed k] in
lemma trace_test (hx : SP X) {τ : Tests X} {u} (h : u ∈ testers τ) (z : RationalCycle X) :
    t X (H.qcl c X z * H.qcl c X (u (RationalCycle.unit X))) = RationalCycle.degree X (u z) := by
  rw [commute_alg (H.qcl_alg c z), ← s.core.test hx h z, s.core.trace_cycle hx]

variable [TraceThm.{u}]

lemma generates (hx : SP X) (conn : ConnectedSpace X.X) (τ : Tests X)
    {x} (h : x ∈ H.alg (H.cycle c) X) :
    ∃ u ∈ testers τ, H.qcl c X (u (RationalCycle.unit X)) = x := by
  obtain ⟨d,p⟩ := hx.pc conn
  obtain ⟨u,hu,act⟩ := s.core.polys_of_alg p τ h
  exact ⟨_,hu,act.unit s.weak hx⟩

lemma trivialFor_iff (hx : SP X) (conn : ConnectedSpace X.X)
    (τ : Tests X) (z : RationalCycle X) :
    TrivialFor τ z ↔ H.Radical c t (H.qcl c X z) := by
  constructor
  · intro h y hy
    obtain ⟨u,hu,rfl⟩ := s.generates hx conn τ hy
    rw [s.trace_test hx hu, h _ hu, Rat.cast_zero]
  · intro h u hu
    have e := h _ (H.qcl_alg c (u (RationalCycle.unit X)))
    rwa [s.trace_test hx hu, Rat.cast_eq_zero] at e

variable [ProjectiveBundles]

lemma num_iff (hx : SP X) (z : RationalCycle X) :
    NumericallyTrivial z ↔ H.Radical c t (H.qcl c X z) := by
  constructor
  · intro h
    let p := hx.parts
    rw [radical_partition s hx p.f p.part]
    intro i
    obtain ⟨τ⟩ := tests (p.good i)
    rw [← s.weak.pull_cycle (p.good i) hx _ inferInstance,
      ← s.trivialFor_iff (p.good i) inferInstance τ]
    exact h _ (p.good i) inferInstance _ inferInstance τ
  · intro h Y hy conn f hf τ
    rw [s.trivialFor_iff hy conn, s.weak.pull_cycle hy hx _ inferInstance]
    exact h.pull s hy hx f

lemma show_numbers : H.Numbers c t where
  cuts := cuts
  tests := tests
  push := s.core.push_cycle
  pull := s.weak.pull_cycle
  unit := s.weak.unit
  trace := s.core.trace_cycle
  divisor := s.weak.divisor
  cut := s.weak.cut
  test hx _ _ h := s.core.test hx h
  generates := s.generates
  iff := s.num_iff
  iff_connected hx conn τ z := (s.num_iff hx z).trans (s.trivialFor_iff hx conn τ z).symm
  iff_partition hx _ _ _ f hf z := by
    rw [s.num_iff hx, radical_partition s hx f hf]
    refine forall_congr' fun i => ?_
    have := hf.isOpenImmersion i
    rw [s.num_iff (hx.piece f hf i),
      s.weak.pull_cycle (hx.piece f hf i) hx _ inferInstance]

end Strong

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u

theorem NumericalCriterion.assemblyStep [CycleIntersection] [ProjectiveBundles] [ChernIdentities.{u}]
    [TraceThm.{u}] : NumericalCriterion.{u} where
  numbers h := h.show_numbers

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
