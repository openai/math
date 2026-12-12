module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.ProjectionBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.Orbit
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Displacement


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds

open OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology SurfaceEnergy
open scoped Classical

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena
open scoped Alphabet

namespace Fan

open Hush

variable [Digit] {A : Arena} {X X' : Type} [AddCommGroup X] [AddCommGroup X']

section
variable (p : Fan X) (u : ℝ)

/-- Projection radius squared. -/
def drag (x : A X) : ℝ :=
  dist (p.spin u x) (A.anchor p.Y u ⊠ x) ^ 2

variable {Z : Type} [Alphabet Z]

def Extends (q : Fan X) (e : q.Y ≃ Z × p.Y) : Prop :=
  ∀ g, ∃ h, q.ctl h = fun a => p.ctl g (e a).2

variable {p} {q : Fan X} {e : q.Y ≃ Z × p.Y}

lemma Extends.bound (h : p.Extends q e) (x : A X) :
    dist ((p.plus e).spin u x) (q.spin u x) ^ 2 ≤ q.drag u x - p.drag u x := by
  have hm : q.spin u x ∈ (p.plus e).fixed := by
    intro g
    obtain ⟨i, hi⟩ := h g
    have hh := (q.projects u x).mem i
    rw [hi] at hh
    exact hh
  have hsq := ((p.plus e).projects u x).sq_le hm
  have a := (dist_comm (A.anchor q.Y u ⊠ x) _).trans (p.plus_distance u e x x)
  rw [drag, drag, ← a, dist_comm (q.spin u x)]
  exact le_sub_iff_add_le'.mpr hsq

lemma Extends.drag (h : p.Extends q e) (x : A X) :
    p.drag u x ≤ q.drag u x :=
  sub_nonneg.mp ((sq_nonneg _).trans (h.bound u x))

variable [Facts] (p)

lemma gap (x : A X) :
    dist (p.spin u x) (A.anchor p.Y u ⊠ reynolds u x) ^ 2 ≤
      dist x (reynolds u x) ^ 2 - p.drag u x := by
  have h := (p.projects u x).sq_le (p.contains u (cap_projects u x).mem)
  rw [dist_pack_left, dist_comm (A.anchor _ _ ⊠ _)] at h
  exact le_sub_iff_add_le'.mpr h

lemma drag_le (x : A X) :
    p.drag u x ≤ dist x (reynolds u x) ^ 2 :=
  sub_nonneg.mp ((sq_nonneg _).trans (p.gap u x))

end

variable [Alphabet X]

section Candidate

variable (p : Fan X) (u : ℝ)

/-- Grade to second register. -/
def seed (x : A X) : A X :=
  gradeQ (Equiv.prodComm ..) (p.spin u x)

/-- Displacement for the test. -/
def debt (y : A X) : ℝ :=
  displacement id (A.anchor X u) y

structure Kicks (q : Fan X) (e : q.Y ≃ X × p.Y) : Prop where
  larger : p.Extends q e
  boost : ∃ h, q.ctl h = fun a => (e a).1

variable [Facts]

omit [Alphabet X] in
lemma dist_seed (x y : A X) :
    dist (p.seed u x) y ≤ dist (p.spin u x) (A.anchor p.Y u ⊠ y) := by
  have hp := gradeQ_pack (Equiv.prodComm p.Y X) y (A.anchor p.Y u)
  have h : run (Equiv.prodComm p.Y X).symm (y ⊠ A.anchor p.Y u) =
      A.anchor p.Y u ⊠ y := run_swap ..
  rw [h] at hp
  simpa only [hp, seed] using dist_gradeQ (Equiv.prodComm p.Y X)
    (p.spin u x) (A.anchor p.Y u ⊠ y)

lemma Kicks.debt_le {p q : Fan X} {e : q.Y ≃ X × p.Y}
    (h : p.Kicks q e) (x : A X) :
    debt u (p.seed u x) ≤ 2 * dist ((p.plus e).spin u x) (q.spin u x) := by
  let c := zipChart (allQ X) (Equiv.prodComm p.Y X)
  obtain ⟨g,hg⟩ := h.boost
  let T := ((layout e X).symm.trans (shear (q.ctl g))).trans (layout e X)
  have hc : ∀ b k, c (T (c.symm (b,k))) =
      (shear id b, Equiv.refl _ k) := by
    dsimp only [c, T]
    rw [hg]
    intros
    simp [layout]
  let pull (z : A (q.Y × X)) := gradeQ c (run (layout e X) z)
  have fix : pull (q.spin u x) = run (shear id) (pull (q.spin u x)) := by
    dsimp only [pull]
    rw [← gradeQ_run c c T _ _ hc]
    change gradeQ c _ = gradeQ c (run (Equiv.trans (Equiv.trans ..) _) _)
    rw [run_trans, run_trans, undo, (q.projects u x).mem g]
  have hcand : pull ((p.plus e).spin u x) = A.anchor X u ⊠ p.seed u x := by
    dsimp only [pull,c]
    rw [spin_plus, place, undo', gradeQ_zip, gradeQ_allQ]
    rfl
  have hd : dist (A.anchor X u ⊠ p.seed u x) (pull (q.spin u x)) ≤
      dist ((p.plus e).spin u x) (q.spin u x) := by
    rw [← hcand]
    exact (dist_gradeQ ..).trans_eq (dist_run ..)
  rw [debt, displacement, two_mul]
  refine (dist_triangle _ (pull (q.spin u x)) _).trans (add_le_add ?_ ((dist_comm ..).trans_le hd))
  rw [fix, dist_run]
  exact hd

end Candidate

section

variable [Facts] (u : ℝ)

/-- Decreasing intersection limit, applied to increasingly accurate
upper-cap test. -/
lemma debt_limit (x : A X) (d : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, debt u y ≤ ε ∧ dist y x ^ 2 ≤ d) :
    dist x (reynolds u x) ^ 2 ≤ d := by
  let s := fun t : (Set.Ioi (0 : ℝ))ᵒᵈ => {y : A X | debt u y ≤ (OrderDual.ofDual t).val}
  have ha : Antitone s := fun _ _ h _ hy => le_trans (α := ℝ) hy h
  have hm := isometry_pack_left (B := X) (A.anchor X u)
  have hl := (isometry_run (shear id)).comp hm
  have hc (t) : IsComplete (s t) :=
    (isClosed_le (hl.continuous.dist hm.continuous) continuous_const).isComplete
  have hg (t) : Geoconvex (s t) := by
    intro a ha b hb r
    let g := fun y : A X => A.anchor X u ⊠ y
    let f := run (shear id) ∘ g
    change dist (f _) (g _) ≤ _
    change Isometry f at hl
    change Isometry g at hm
    change dist (f a) (g a) ≤ _ at ha
    change dist (f b) (g b) ≤ _ at hb
    rw [hl.map_chord, hm.map_chord]
    apply (dist_chord_le ..).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr r.property.2))
      (mul_le_mul_of_nonneg_left hb r.property.1)).trans
    exact le_of_eq (by ring)
  have hi : (⋂ t, s t) = {y | Upper u y} := by
    ext y
    simp only [Set.mem_iInter, s, Set.mem_ofPred_eq, upper_iff, ← dist_le_zero]
    constructor
    · intro hh
      apply le_of_forall_pos_le_add
      intro ε he
      rw [zero_add]
      exact hh (OrderDual.toDual ⟨ε,he⟩)
    · exact fun hh t => hh.trans (OrderDual.ofDual t).property.le
  have ht := tendsto_project_iInter ha hc hg (by rw [hi]; exact ⟨_, upper_anchor A _⟩) x
  rw [hi] at ht
  refine le_of_tendsto' ((tendsto_const_nhds.dist ht).pow 2) (fun t => ?_)
  obtain ⟨y,hy,hd⟩ := h _ (OrderDual.ofDual t).property
  rw [dist_comm] at hd
  exact (pow_le_pow_left₀ dist_nonneg (((hg t).projects (hc t) ⟨_, hy⟩ x).dist_le hy) _).trans hd

end

def Builds (p : ℕ → Fan X) : Prop :=
  ∀ m, ∃ e, (p m).Kicks (p (m+1)) e

variable [Facts]

lemma Builds.close {p : ℕ → Fan X} (hp : Builds p)
    (u : ℝ) (x : A X) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ m in atTop, dist x (reynolds u x) ^ 2 - δ < (p m).drag u x := by
  let r := fun m => (p m).drag u x
  have hb : BddAbove (Set.range r) :=
    ⟨_, Set.forall_mem_range.mpr fun m => (p m).drag_le u x⟩
  have hm : Monotone r := monotone_nat_of_le_succ fun m =>
    (hp m).elim fun _ he => he.larger.drag u x
  have hr : dist x (reynolds u x) ^ 2 ≤ ⨆ m, r m := by
    apply debt_limit
    intro ε he
    obtain ⟨m,hm⟩ := exists_lt_of_lt_ciSup (f := r) (sub_lt_self _ (pow_pos (half_pos he) 2))
    refine ⟨(p m).seed u x, ?_, ?_⟩
    · obtain ⟨e,he'⟩ := hp m
      have hd : (p (m+1)).drag u x - (p m).drag u x ≤ (ε/2)^2 := by
        change r (m+1) - r m ≤ _
        linarith only [hm, le_ciSup hb (m+1)]
      have hs := (he'.larger.bound u x).trans hd
      have hs' := (sq_le_sq₀ dist_nonneg (half_pos he).le).mp hs
      linarith only [hs', he'.debt_le u x]
    · exact (pow_le_pow_left₀ dist_nonneg ((p m).dist_seed u x x) _).trans (le_ciSup hb m)
  exact (tendsto_atTop_ciSup hm hb).eventually (lt_mem_nhds ((sub_lt_self _ hδ).trans_le hr))

lemma Builds.converge {p : ℕ → Fan X} (hp : Builds p)
    (u : ℝ) (x : A X) : Converge p u x := by
  refine tendsto_order.2 ⟨fun _ h => Eventually.of_forall (fun _ => h.trans_le dist_nonneg), ?_⟩
  intro ε he
  filter_upwards [hp.close u x (pow_pos he 2)] with m hm
  exact lt_of_pow_lt_pow_left₀ 2 he.le ((gap ..).trans_lt (sub_lt_comm.mp hm))

omit [Facts] in
lemma builds_row : Builds (row X) := by
  intro m
  let e : (Fin (m+1) → X) ≃ X × (Fin m → X) :=
    (Fin.consEquiv (fun _ => X)).symm
  exact ⟨e,
    fun g => ⟨_, rfl⟩,
    ⟨_, rfl⟩⟩

omit [Facts] [Alphabet X] in
lemma Kicks.pair {p q : Fan X} {e : q.Y ≃ X × p.Y} (h : p.Kicks q e)
    {p' q' : Fan X'} {e' : q'.Y ≃ X' × p'.Y} (h' : p'.Kicks q' e') :
    (p.pair p').Kicks (q.pair q') ((e.prodCongr e').trans (Equiv.prodProdProdComm ..)) where
  larger := fun g => by
    obtain ⟨i, hi⟩ := h.larger g.1
    obtain ⟨j, hj⟩ := h'.larger g.2
    exact ⟨(i,j), funext (fun _ => Prod.ext (congrFun hi _) (congrFun hj _))⟩
  boost := by
    obtain ⟨i, hi⟩ := h.boost
    obtain ⟨j, hj⟩ := h'.boost
    exact ⟨(i,j), funext (fun _ => Prod.ext (congrFun hi _) (congrFun hj _))⟩

omit [Facts] in
lemma builds_pair [Alphabet X'] : Builds (fun m => (row X m).pair (row X' m)) := by
  intro m
  obtain ⟨_,h⟩ := builds_row (X := X) m
  obtain ⟨_,h'⟩ := builds_row (X := X') m
  exact ⟨_, h.pair h'⟩

lemma realization (u : ℝ) : Realization A u X where
  projects := cap_projects u
  colder := colder u
  sound p := p.sound u
  full Y := fullSound u Y
  repeated := builds_row.converge u
  paired x := builds_pair.converge u x

lemma approx (u : ℝ) (x : A X) {ε : ℝ} (he : 0 < ε) :
    ∃ N, ∀ (Y : Type) [Alphabet Y], N ≤ Nat.card Y →
      dist (pool u x Y) (A.anchor Y u ⊠ reynolds u x) < ε := by
  obtain ⟨m,hm⟩ := (builds_row.close u x (pow_pos he 2)).exists
  let p := row X m
  refine ⟨Nat.card p.Y, fun Y _ hY => ?_⟩
  obtain ⟨k,hk⟩ := Alphabet.card (X := p.Y)
  obtain ⟨n,hn⟩ := Alphabet.card (X := Y)
  rw [hk,hn] at hY
  have hkn := (pow_right_strictMono₀ Digit.prime.one_lt).le_iff_le.mp hY
  let e : Y ≃ Fin (Digit.val ^ (n-k)) × p.Y := Classical.choice
    (Finite.card_eq.mp (by rw [hn, Nat.card_prod, Nat.card_fin, hk, ← pow_add, Nat.sub_add_cancel hkn]))
  have h : p.Extends (full X Y) e := fun _ => ⟨_, rfl⟩
  exact lt_of_pow_lt_pow_left₀ 2 he.le (((full X Y).gap u x).trans_lt
    (sub_lt_comm.mp (hm.trans_le (h.drag u x))))

omit [Alphabet X] in
lemma lower {l u : ℝ} {x : A X} (hx : Lower l x) (hl : l ≤ u) :
    Lower l (reynolds u x) := by
  let := A.alphabet x
  have ht : Tendsto (fun m => (row X m).seed u x) atTop (𝓝 (reynolds u x)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun _ => dist_seed ..) (builds_row.converge u x))
  change reynolds u x ∈ {z | Lower l z}
  exact (isClosed_lower l).mem_of_tendsto ht
    (.of_forall fun m => Lower.gradeQ (((sound (row X m) u).lower hl hx).2) _)

def error (p : Fan X) (u : ℝ) (x y : A X) : ℝ :=
  dist (p.spin u x) (A.anchor p.Y u ⊠ y)

omit [Facts] [Alphabet X] in
lemma error_pair (p : Fan X) (q : Fan X') (u : ℝ) (x y : A X) (x' y' : A X') :
    (p.pair q).error u (x ⊠ x') (y ⊠ y') ≤ p.error u x y + q.error u x' y' := by
  unfold error
  rw [paired]
  change dist _ (A.anchor (p.Y × q.Y) u ⊠ _) ≤ _
  rw [← p.pair_initial u q, dist_run]
  exact dist_pack_le ..

omit [Facts] [Alphabet X] in
lemma error_dist (p : Fan X) (u : ℝ) (x y z : A X) :
    dist y z ≤ p.error u x y + p.error u x z := by
  unfold error
  rw [← dist_pack_left (A.anchor p.Y u) y z]
  exact dist_triangle_left ..

omit [Alphabet X] in
lemma pack_eq (u : ℝ) (x : A X) (x' : A X') :
    reynolds u (x ⊠ x') = reynolds u x ⊠ reynolds u x' := by
  let := A.alphabet x
  let := A.alphabet x'
  apply dist_le_zero.mp
  have hr := builds_row.converge u x
  have hs := builds_row.converge u x'
  have ht := builds_pair.converge u (x ⊠ x')
  unfold Converge at hr hs ht
  rw [show (0 : ℝ) = 0 + (0 + 0) from by simp]
  exact ge_of_tendsto' (ht.add (hr.add hs)) fun m =>
    (error_dist ..).trans (add_le_add le_rfl (error_pair ..))

end Fan

theorem Baffle.of_prerequisites [Facts] : Baffle where
  law _ := {
    upper_reynolds := fun u x => (Fan.cap_projects u x).mem
    dist_reynolds := fun u x y => (Fan.cap_projects u x).contract (Fan.cap_projects u y)
    reynolds_proj := fun x _ hy => (Fan.cap_projects _ x).dist_le hy
    lower_reynolds := fun hx hl => Fan.lower hx hl
    length_reynolds := Fan.length_le
    reynolds_pack := Fan.pack_eq
    approx_pool := Fan.approx
  }
  realization _ u _ := Fan.realization u

theorem toReynoldsFact.of_prerequisites [Baffle] : ReynoldsFact where
  law := Baffle.law _

end OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds
