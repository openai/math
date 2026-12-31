module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Studio.Glaze
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Spindle.Deck
import OAI.NumberTheory.Langlands.Study.StudyWittModule

/-!
# Motion quality for FF coefficients
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands OAI.ArithmeticGeometry.Langlands.FF Witt Filter Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Paint

open Spindle Store Studio

variable {p : ℕ} [Fact p.Prime]

/-- An isometric tilt substitution. -/
structure Stroke (p : ℕ) [Fact p.Prime] where
  sub : Fiber p →+* Fiber p
  iso : ∀ x, ‖sub x‖ = ‖x‖

instance : One (Stroke p) := ⟨⟨RingHom.id _, fun _ => rfl⟩⟩

@[simp] lemma stroke_one : (1 : Stroke p).sub = RingHom.id _ := rfl

def gstroke (g : Gp p) : Stroke p := ⟨Tilt.galois g, Tilt.norm_smul_galois g⟩

def patch (a : Gauge p) : Set (Stroke p) := {j | a.Near j.sub (RingHom.id _)}

lemma patch_anti : Antitone (patch (p:=p)) :=
  fun _ _ h _ k x hx => (k x (h.1 hx)).mono h.2

/-- Low test filter around the identity. -/
def germ (p : ℕ) [Fact p.Prime] : Filter (Stroke p) where
  sets := {s | ∃ a, patch a ⊆ s}
  univ_sets := ⟨Classical.ofNonempty, Set.subset_univ _⟩
  sets_of_superset := fun ⟨a, h⟩ k => ⟨a, h.trans k⟩
  inter_sets := by
    rintro _ _ ⟨a, h⟩ ⟨b, k⟩
    obtain ⟨c, u, v⟩ := exists_ge_ge a b
    exact ⟨c, fun _ l => ⟨h (patch_anti u l), k (patch_anti v l)⟩⟩

lemma mem_germ {U} : U ∈ germ p ↔ ∃ a, patch a ⊆ U := Iff.rfl

lemma one_mem_germ {U} (h : U ∈ germ p) : 1 ∈ U := by
  obtain ⟨a, k⟩ := h
  apply k
  intro x _
  simp

lemma patch_mem (a : Gauge p) : patch a ∈ germ p := ⟨a, subset_rfl⟩

/-- Analytic test of a given precision. -/
structure Sample (a : Gauge p) where
  hall : Hall p
  study : Study (Fiber p)
  dom : Set (BLine (Fiber p))
  good : hall.ch.Good hall.low a
  within : Within hall study dom

def Sample.Hit {a : Gauge p} (s : Sample a) (z : Fiber p) (j : Stroke p) : Prop :=
  BLine.pt z ∈ s.dom ∧ s.hall.ch.mv z = j.sub

variable [Theory] [WittData] {d : Deck}

/-- Uniform determination by tests and approximability on moving discs. -/
structure Scent (U : Set (Stroke p)) (f : Stroke p → Bath p d) : Prop where
  bound : ∃ C, ∀ j ∈ U, ‖f j‖ ≤ C
  close (ε) : 0 < ε → ∀ᶠ a : Gauge p in atTop,
    ∀ i ∈ U, ∀ j ∈ U, a.Near i.sub j.sub → dist (f i) (f j) ≤ ε
  approx (ε) : 0 < ε → ∀ᶠ a : Gauge p in atTop, ∀ s : Sample a,
    ∃ g, s.study.MRegOn s.dom g ∧
      ∀ z j, j ∈ U → s.Hit z j → dist (load d (g z)) (f j) ≤ ε

section Estimates
omit [Theory] [WittData]
variable {R : Type} [SeminormedRing R] [IsUltrametricDist R]
variable {x y z u v : R} {C : ℝ}

lemma stride (h : dist x y ≤ C) (k : dist y z ≤ C) : dist x z ≤ C :=
  (IsUltrametricDist.dist_triangle_max ..).trans (max_le h k)

lemma follow (h : dist x y ≤ C) (k : ‖y‖ ≤ C) : ‖x‖ ≤ C := by
  rw [←dist_zero_right] at k ⊢
  exact stride h k

lemma stride_add (h : dist u x ≤ C) (k : dist v y ≤ C) : dist (u + v) (x + y) ≤ C :=
  stride (y:=x + v) (by simpa using h) (by simpa using k)

lemma stride_mul {ε} (hc : 0 < C) (hx : ‖x‖ ≤ C) (hy : ‖y‖ ≤ C)
    (h : dist u x ≤ min C (ε / C)) (k : dist v y ≤ min C (ε / C)) :
    dist (u * v) (x * y) ≤ ε := by
  have hv := follow (k.trans (min_le_left ..)) hy
  refine stride (y:=x * v) ?_ ?_
  · rw [dist_eq_norm, ←sub_mul]
    refine (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_left hv (norm_nonneg _)).trans ?_)
    rw [←le_div_iff₀ hc, ←dist_eq_norm]
    exact h.trans (min_le_right ..)
  · rw [dist_eq_norm, ←mul_sub]
    refine (norm_mul_le ..).trans ((mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans ?_)
    rw [←le_div_iff₀' hc, ←dist_eq_norm]
    exact k.trans (min_le_right ..)
end Estimates

namespace Scent
variable {U V : Set (Stroke p)} {f g : Stroke p → Bath p d}

lemma const (x : Bath p d) : Scent U (fun _ => x) where
  bound := ⟨_, fun _ _ => le_rfl⟩
  close ε he := Eventually.of_forall fun _ _ _ _ _ _ => by simpa using he.le
  approx ε he := by
    obtain ⟨y, k⟩ := (dense_load p d).exists_mem_open Metric.isOpen_ball
      ⟨x, Metric.mem_ball_self he⟩
    exact Eventually.of_forall fun _ _ => ⟨_, Study.mRegOn_const y, fun _ _ _ _ => k.le⟩

lemma mono (h : Scent U f) (k : V ⊆ U) : Scent V f where
  bound := h.bound.imp fun _ e i a => e i (k a)
  close ε he := (h.close ε he).mono fun _ e i a j b => e i (k a) j (k b)
  approx ε he := (h.approx ε he).mono fun _ e s =>
    (e s).imp fun _ r => ⟨r.1, fun z j b => r.2 z j (k b)⟩

lemma limit (h : ∀ ε, 0 < ε → ∃ g, Scent U g ∧ ∀ i ∈ U, dist (g i) (f i) ≤ ε) :
    Scent U f where
  bound := by
    obtain ⟨g, k, r⟩ := h 1 one_pos
    obtain ⟨C, e⟩ := k.bound
    refine ⟨max 1 C, fun i a => follow ?_ ((e i a).trans (le_max_right ..))⟩
    rw [dist_comm]
    exact (r i a).trans (le_max_left ..)
  close ε he := by
    obtain ⟨g, k, r⟩ := h ε he
    filter_upwards [k.close ε he] with _ e i a j b u
    refine stride ?_ (stride (e i a j b u) (r j b))
    rw [dist_comm]
    exact r i a
  approx ε he := by
    obtain ⟨g, k, r⟩ := h ε he
    filter_upwards [k.approx ε he] with _ e s
    obtain ⟨x, u, v⟩ := e s
    exact ⟨_, u, fun z j b k => stride (v z j b k) (r j b)⟩

lemma congr (h : Scent U f) (e : Set.EqOn f g U) : Scent U g :=
  limit fun _ k => ⟨_, h, fun _ b => by simpa [e b] using k.le⟩

lemma add (h : Scent U f) (k : Scent U g) : Scent U (fun i => f i + g i) where
  bound := by
    obtain ⟨A, a⟩ := h.bound
    obtain ⟨B, b⟩ := k.bound
    exact ⟨A + B, fun i l => (norm_add_le ..).trans (add_le_add (a i l) (b i l))⟩
  close ε he := by
    filter_upwards [h.close ε he, k.close ε he] with _ u v i a j b r
    exact stride_add (u i a j b r) (v i a j b r)
  approx ε he := by
    filter_upwards [h.approx ε he, k.approx ε he] with _ u v s
    obtain ⟨_, c, r⟩ := u s
    obtain ⟨_, d, t⟩ := v s
    refine ⟨_, c.add d, fun z j b e => ?_⟩
    simpa only [map_add] using stride_add (r z j b e) (t z j b e)

lemma mul (h : Scent U f) (k : Scent U g) : Scent U (fun i => f i * g i) := by
  obtain ⟨C, hc, b⟩ : ∃ C, 0 < C ∧ ∀ i ∈ U, ‖f i‖ ≤ C ∧ ‖g i‖ ≤ C := by
    obtain ⟨A, a⟩ := h.bound
    obtain ⟨B, b⟩ := k.bound
    refine ⟨max 1 (max A B), by positivity, fun i e => ?_⟩
    exact ⟨le_max_of_le_right (le_max_of_le_left (a i e)),
      le_max_of_le_right (le_max_of_le_right (b i e))⟩
  refine ⟨⟨C * C, fun i e => (norm_mul_le ..).trans (mul_le_mul (b i e).1 (b i e).2
    (norm_nonneg _) hc.le)⟩, ?_, ?_⟩
  · intro ε he
    have q : 0 < min C (ε / C) := by positivity
    filter_upwards [h.close _ q, k.close _ q] with _ u v i a j e r
    exact stride_mul hc (b j e).1 (b j e).2 (u i a j e r) (v i a j e r)
  · intro ε he
    have q : 0 < min C (ε / C) := by positivity
    filter_upwards [h.approx _ q, k.approx _ q] with _ u v s
    obtain ⟨_, l, r⟩ := u s
    obtain ⟨_, m, t⟩ := v s
    refine ⟨_, l.mul m, fun z j e a => ?_⟩
    simpa only [map_mul] using stride_mul hc (b j e).1 (b j e).2 (r z j e a) (t z j e a)

lemma neg (h : Scent U f) : Scent U (fun i => - f i) := by simpa using (const (-1)).mul h

lemma sub (h : Scent U f) (k : Scent U g) : Scent U (fun i => f i - g i) := by
  simpa [sub_eq_add_neg] using h.add k.neg

lemma pow (h : Scent U f) (n : ℕ) : Scent U (fun i => f i ^ n) := by
  induction n with
  | zero => simp; exact const _
  | succ _ ih => simpa [pow_succ] using ih.mul h

lemma sum {I : Type} (s : Finset I) {F : I → Stroke p → Bath p d}
    (h : ∀ i ∈ s, Scent U (F i)) : Scent U (fun j => ∑ i ∈ s, F i j) := by
  classical
  induction s using Finset.induction with
  | empty => simp; exact const _
  | @insert i s r ih =>
    simp only [Finset.sum_insert r]
    exact (h i (by simp)).add (ih fun k l => h k (Finset.mem_insert_of_mem l))

lemma tendsto (h : Scent U f) (g : U ∈ germ p) : Tendsto f (germ p) (𝓝 (f 1)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨a, k⟩ := (h.close (ε / 2) (by positivity)).exists
  filter_upwards [g, patch_mem a] with i l u
  exact lt_of_le_of_lt (k i l 1 (one_mem_germ g) u) (half_lt_self he)

lemma restrict {e} (l : e ≤ d) (h : Scent U f) : Scent U (fun i => pour l (f i)) := by
  have q (x y : Bath p d) : dist (pour l x) (pour l y) ≤ dist x y := by
    rw [dist_eq_norm, dist_eq_norm, ←map_sub]; exact norm_pour ..
  obtain ⟨C, b⟩ := h.bound
  exact {
    bound := ⟨C, fun i k => (norm_pour ..).trans (b _ k)⟩
    close ε g := (h.close _ g).mono fun _ r i a j e k => (q ..).trans (r i a j e k)
    approx ε g := by
      filter_upwards [h.approx _ g] with _ r s
      obtain ⟨_, u, v⟩ := r s
      refine ⟨_, u, fun z j k h => ?_⟩
      simpa using (q ..).trans (v z j k h)
  }

end Scent

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Paint
