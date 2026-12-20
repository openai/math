module

public import OAI.NumberTheory.RankCircuits.Torque.Sticky.Machine

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sticky

open Velo Filter
open scoped Topology

variable {P : Type*} [Lattice P] [Zero P] [Kit P]

variable {q : Round} {S : Screen P} {reach : ℝ → P → Prop}

lemma Machine.band (M : Machine q S reach) (V : Finset ℝ) :
    ∀ r : ℝ, 0 < r → ∃ x, reach q.c x ∧ ∀ v ∈ V, q.Band S q.c v r x := by
  let G t := ∀ r : ℝ, 0 < r → ∃ x, reach t x ∧ ∀ v ∈ V, q.Band S t v r x
  let A : Set ℝ := {t | 0 ≤ t ∧ t ≤ q.c ∧ G t}
  have start : 0 ∈ A := by
    obtain ⟨x,rx,hx⟩ := M.start
    exact ⟨le_rfl,q.c_pos.le, fun r hr =>
      ⟨x,rx, fun v _ => q.band_of_reads le_rfl hx hr.le v⟩⟩
  have ne : A.Nonempty := ⟨0,start⟩
  have ub : ∀ t ∈ A, t ≤ q.c := fun _ h => h.2.1
  have bd : BddAbove A := ⟨q.c, fun t => ub t⟩
  let t := sSup A
  have ht : 0 ≤ t := le_csSup bd start
  have lt : t ≤ q.c := csSup_le ne ub
  have gt : G t := by
    intro r hr
    obtain ⟨u,hu,lu⟩ := exists_lt_of_lt_csSup ne (show t - r/8 < t by linarith)
    have ut : u ≤ t := le_csSup bd hu
    obtain ⟨x,rx,hx⟩ := hu.2.2 (r/2) (by positivity)
    have slack : r/2+4*|u-t| ≤ r := by
      rw [abs_of_nonpos (sub_nonpos.mpr ut)]
      linarith
    exact ⟨x,M.idle hu.1 ut lt _ rx, fun v hv => q.band_slack (hx v hv) ht slack⟩
  change G q.c
  rcases lt.eq_or_lt with e|l
  · rwa [← e]
  have grow : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ v ∈ V, ∀ (T : Tick q S t h) r x, q.Band S t v r x →
      q.Band S (t+h) v r (T.step x) :=
    V.eventually_all.mpr fun v _ => q.band_step S ht lt v
  obtain ⟨h,step,hp,hl⟩ := (grow.and (eventually_mem_set.mpr (Ioo_mem_nhdsGT (sub_pos.mpr l)))).exists
  have end_ : t+h ≤ q.c := by linarith
  obtain ⟨T,tick⟩ := M.run ht hp end_
  have new : t+h ∈ A := by
    refine ⟨add_nonneg ht hp.le, end_, fun r hr => ?_⟩
    obtain ⟨x,rx,hx⟩ := gt r hr
    exact ⟨_,tick x rx, fun v hv => step v hv T r x (hx v hv)⟩
  exact False.elim ((show t < t+h by linarith).not_ge (le_csSup bd new))

private lemma wrap {V : Finset ℝ} (ne : V.Nonempty) {r : ℝ} (hr : 0 ≤ r) {x : P}
    (h : ∀ v ∈ V, q.Band S q.c v r x) :
    ∃ f g l u, S.reads (q.ramp q.c) f l ∧ S.reads (q.ramp q.c) g u ∧
      l ≤ x ∧ x ≤ u ∧
      (∀ i w z, |z| ≤ 1 → f i w z ≤ q.path q.c i w z ∧ q.path q.c i w z ≤ g i w z) ∧
      (∀ v ∈ V, q.lo q.c v r ≤ f ∧ g ≤ q.hi q.c v r) := by
  induction ne using Finset.Nonempty.cons_induction with
  | singleton v =>
    obtain ⟨l,u,hl,hu,a,b⟩ := h v (Finset.mem_singleton_self _)
    exact ⟨_,_,_,_,hl,hu,a,b,q.enclose q.c v hr,by simp⟩
  | cons v V _ _ ih =>
    obtain ⟨f,g,l,u,F,G,L,U,e,p⟩ := ih fun w hw => h w (Finset.mem_cons.mpr (Or.inr hw))
    obtain ⟨_,_,hl,hu,a,b⟩ := h v (by simp)
    refine ⟨_,_,_,_,S.sup F hl, S.inf G hu, sup_le L a, le_inf U b, ?_, ?_⟩
    · intro i w z hz
      obtain ⟨j,k⟩ := e i w z hz
      obtain ⟨m,n⟩ := q.enclose q.c v hr i w z hz
      exact ⟨sup_le j m, le_inf k n⟩
    · intro w hw
      rcases Finset.mem_cons.mp hw with rfl|hw
      · exact ⟨le_sup_right, inf_le_right⟩
      · exact ⟨(p w hw).1.trans le_sup_left, inf_le_left.trans (p w hw).2⟩

private lemma mesh {r K : ℝ} (hr : 0 < r) (hK : 0 < K) :
    ∃ V : Finset ℝ, V.Nonempty ∧ ∀ w, ∃ v ∈ V, K*|w-v| ≤ r*(1+w^2) := by
  obtain ⟨t,_,fin,cov⟩ := (isCompact_Icc (a := -(K/r)) (b := K/r)).finite_cover_balls (div_pos hr hK)
  refine ⟨insert 0 fin.toFinset, Finset.insert_nonempty .., fun w => ?_⟩
  rcases le_or_gt |w| (K/r) with h|h
  · obtain ⟨v,hv,near⟩ := Set.mem_iUnion₂.mp (cov (abs_le.mp h))
    refine ⟨v, Finset.mem_insert_of_mem (fin.mem_toFinset.mpr hv), ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ hK] at near
    linear_combination near.le + mul_nonneg hr.le (sq_nonneg w)
  · refine ⟨0, Finset.mem_insert_self .., ?_⟩
    rw [div_lt_iff₀ hr] at h
    rw [sub_zero]
    linear_combination |w| *h.le + hr.le + r*(sq_abs w)


private lemma nested {x y z : P} (a : x ≤ y) (b : y ≤ z) :
    D x y + D y z ≤ D x z := by
  simpa [inf_eq_left.mpr a, sup_eq_right.mpr a, inf_eq_right.mpr b,
    sup_eq_left.mpr b] using sorting x y z y

private lemma interval {l u x y : P} (a : l ≤ x) (b : x ≤ u) (c : l ≤ y) (d : y ≤ u) :
    D x y ≤ D l u := by
  rw [← D_sort]
  have e := le_inf a c
  have f := sup_le b d
  have g : x ⊓ y ≤ x ⊔ y := inf_le_left.trans le_sup_left
  linarith [nested e (g.trans f), nested g f, D_nn l (x ⊓ y), D_nn (x ⊔ y) u]


/-- Sticky drive theorem. In any runnable machine,
reach the endpoint label with arbitrary accuracy. -/
theorem Machine.drive (M : Machine q S reach) {y} (hy : S.reads (q.ramp q.c) (q.path q.c) y)
    (ε : ℝ) (he : 0 < ε) : ∃ x, reach q.c x ∧ D x y < ε := by
  obtain ⟨δ,hd,small⟩ := S.control he
  have hr : 0 < δ/4 := by positivity
  obtain ⟨V,ne,net⟩ := mesh hr q.lip_pos
  obtain ⟨x,rx,hx⟩ := M.band V _ hr
  obtain ⟨f,g,l,u,F,G,L,U,b,e⟩ := wrap ne hr.le hx
  have a := S.mono F hy fun i w z hz => (b i w z hz).1
  have d := S.mono hy G fun i w z hz => (b i w z hz).2
  refine ⟨x, rx, (interval L U a d).trans_lt (small F G ?_)⟩
  intro i w z hz
  obtain ⟨p,r⟩ := b i w z hz
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (p.trans r))]
  obtain ⟨v,hv,near⟩ := net w
  apply (sub_le_sub ((e v hv).2 i w z) ((e v hv).1 i w z)).trans
  rw [q.lo_eq, q.hi_eq]
  linear_combination 2*near + (δ/2)*sq_nonneg w

end OAI.NumberTheory.RankCircuits.Sticky
