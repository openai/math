module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.ReplicaClosure

/-!
# Models: convergence of stage points on the full replica sequence
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reel

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

variable {R : Type 1} [GateSystem R] [Coherent R]
variable {X : R → Type 1} [Wires X] [∀ A, MetricSpace (X A)] [IsometricGates X] [Nice X] [∀ A, Nonempty (X A)]
variable {A B : Reel R}
variable {m n : ℕ}

lemma put_pack (a : A.birth ≤ m) (b : B.birth ≤ m)
    (x : X (A.obj m)) (y : X (B.obj m)) :
    put (A := A ◇ B) (max_le a b) (x ⊠ y) = put a x ⊠ put b y := by
  have h := ((grows_plant a x).pack (grows_plant b y)).put
  rw [plant_self, plant_self] at h
  exact h.trans ((grows_plant a x).seed.point_pack (grows_plant b y).seed)

lemma put_run (g : A ⇝ B) (a : A.birth ≤ m) (b : B.birth ≤ m)
    (s : ∀ n, m ≤ n → Square (g.g n) (g.g (n+1))) (x : X (A.obj m)) :
    put b (run (g.g m) x) = run g (put a x) := by
  have h := ((grows_plant a x).run g b s).put
  rw [plant_self] at h
  exact h.trans ((grows_plant a x).seed.point_run g)

lemma put_tick (a : A.birth ≤ m) (x : X (A.obj m)) :
    put (Nat.le_succ_of_le a) (tick a x) = put a x := by
  have h := ((grows_plant a x).mono (Nat.le_succ m)).put
  rw [← (grows_plant a x).tick, plant_self] at h
  exact h

/-- Total map, arbitrary before birth. -/
def place (n : ℕ) (x : X (A.obj n)) : Rep X A :=
  if a : A.birth ≤ n then put a x else (A.seed_basis X).point

lemma place_of_le (a : A.birth ≤ n) (x : X (A.obj n)) : place n x = put a x :=
  dite_eq_left a

lemma dist_place (a : A.birth ≤ n) (x y : X (A.obj n)) :
    dist (place n x) (place n y) = shrink n * dist x y := by
  rw [place_of_le a, place_of_le a, dist_put]

variable {x y : ∀ n, X (A.obj n)} {p q : Rep X A}

/-- Representation by a sequence of stage points: convergence after
placement. -/
def Model (x : ∀ n, X (A.obj n)) (p : Rep X A) : Prop :=
  Tendsto (fun n => place n (x n)) atTop (𝓝 p)

lemma Seed.eventually_place (t : Seed x) :
    ∀ᶠ n in atTop, place n (x n) = t.point :=
  t.eventually_grows.mono fun _ h => (place_of_le h.birth _).trans h.put

lemma Seed.model (t : Seed x) : Model x t.point :=
  tendsto_const_nhds.congr' (t.eventually_place.mono fun _ => Eq.symm)

lemma model_put (a : A.birth ≤ m) (x : X (A.obj m)) :
    Model (plant a x) (put a x) :=
  (grows_plant a x).seed.model

lemma Model.tendsto (h : Model x p) :
    Tendsto (fun n => place n (x n)) atTop (𝓝 p) := h

lemma Model.unique (h : Model x p) (k : Model x q) : p = q :=
  tendsto_nhds_unique h.tendsto k.tendsto

lemma Model.dist (h : Model x p) (k : Model y q) :
    Tendsto (fun n => shrink n * dist (x n) (y n)) atTop (𝓝 (dist p q)) :=
  (h.tendsto.dist k.tendsto).congr'
    ((eventually_ge_atTop A.birth).mono fun _ a => dist_place a _ _)

lemma Model.congr (h : Model x p) (k : ∀ᶠ n in atTop, x n = y n) : Model y p :=
  h.tendsto.congr' (k.mono fun _ => congrArg _)

lemma Model.congr_dist (h : Model x p)
    (k : Tendsto (fun n => shrink n * Dist.dist (x n) (y n)) atTop (𝓝 0)) :
    Model y p :=
  h.tendsto.congr_dist (k.congr' ((eventually_ge_atTop A.birth).mono fun _ a =>
    (dist_place a _ _).symm))

lemma Model.pack (h : Model x p) {z : ∀ n, X (B.obj n)} {r : Rep X B}
    (k : Model z r) : Model (fun n => x n ⊠ z n) (p ⊠ r) := by
  apply Tendsto.congr' _
    ((continuous_pack.tendsto _).comp (h.tendsto.prodMk_nhds k.tendsto))
  filter_upwards [eventually_ge_atTop A.birth, eventually_ge_atTop B.birth] with n a b
  simp only [Function.comp_apply, place_of_le a, place_of_le b]
  rw [place_of_le (A := A ◇ B) (max_le a b), put_pack a b]

lemma Model.run (h : Model x p) (g : A ⇝ B) : Model (fun n => run (g.g n) (x n)) (run g p) := by
  apply Tendsto.congr' _ (((continuous_run g).tendsto _).comp h.tendsto)
  obtain ⟨m,s⟩ := eventually_atTop.1 g.eventual
  filter_upwards [eventually_ge_atTop A.birth, eventually_ge_atTop B.birth,
    eventually_ge_atTop m] with n a b mn
  rw [Function.comp_apply, place_of_le a, place_of_le b, put_run g a b (fun i e => s i (mn.trans e))]

lemma model_vac : Model (fun _ => vac) (vac : Rep X unitR) := by
  have t := seed_vac (X := X)
  have e : t.point = vac := Subtype.ext (t.lim.unique (UL.lim_vac (o := frame X)))
  rw [← e]
  exact t.model

lemma exists_model (p : Rep X A) : ∃ x, Model x p := by
  obtain ⟨ε,_,he,hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have H (n : ℕ) : ∃ x : X (A.obj n), ∀ y,
      dist (place n x) p < dist (place n y) p + ε n := by
    let d (x : X (A.obj n)) := dist (place n x) p
    obtain ⟨x,h⟩ := exists_lt_of_ciInf_lt
      (show (⨅ z, d z) < (⨅ z, d z) + ε n from lt_add_of_pos_right _ (he n))
    exact ⟨x, fun y => h.trans_le <| add_le_add_left
      (ciInf_le (f := d) ⟨0, Set.forall_mem_range.2 fun _ => dist_nonneg⟩ y) _⟩
  choose x hx using H
  refine ⟨x, Metric.tendsto_nhds.mpr fun δ hδ => ?_⟩
  obtain ⟨y,t,d⟩ := approx_point p (half_pos hδ)
  filter_upwards [t.eventually_place, hε.eventually (gt_mem_nhds (half_pos hδ))] with n e en
  apply (hx n (y n)).trans
  rw [e, dist_comm]
  exact (add_lt_add d en).trans_eq (add_halves δ)

def render (p : Rep X A) : ∀ n, X (A.obj n) :=
  (exists_model p).choose

lemma model_render (p : Rep X A) : Model (render p) p :=
  (exists_model p).choose_spec

end OAI.NumberTheory.Transcendence.PeriodBounds.Reel
