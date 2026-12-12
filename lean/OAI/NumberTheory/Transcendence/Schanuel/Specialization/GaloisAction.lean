module

public import OAI.NumberTheory.Transcendence.Schanuel.Specialization.Diagram
public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Vertices
public import OAI.NumberTheory.Transcendence.Schanuel.MomentPacking.Evaluation
public import OAI.NumberTheory.Transcendence.Schanuel.ArithmeticPlane.Displacements
import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.Analytic
import OAI.NumberTheory.Transcendence.Schanuel.Holonomy.GaloisMoment

/-!
# Galois transport at sampled vertices

Each slope in the path diagram determines a vertex. Evaluating at the samples and their
conjugates gives the required height and approximation bounds. The Galois action on labels
commutes with the diagram maps and induces the prescribed action on moments.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram

open Holonomy Flags PathTransport ArithmeticPlane MomentPacking Kummer Places Filter

open scoped Topology

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]
variable {K : IntermediateField ℚ ℂ} {y z : Option ι → K} {U : Ultrafilter ℕ}
variable {d m : ℕ} (e : PathDiagram y z d m) (P : ApproxData J y z U)

/-- Main vertex, one per slope. -/
def target (j : e.g.D) : Vertex e.c.pole (Slots (Option ι) m) :=
  ⟨e.base, algebraMap K ℂ ∘ e.slope j⟩

/-- Site at a sampled conjugate. -/
def test (n : ℕ) (σ : Arch) :=
  bigSite m (Center.shadow P e.c n σ)

def trial (j : e.g.D) (n : ℕ) (σ : Arch) : Vertex e.c.pole (Slots (Option ι) m) :=
  ⟨e.test P n σ, echo P (e.slope j) n σ⟩

private abbrev coords (y : Option ι → K) (m) : Coord (Slots (Option ι) m) → K :=
  stem (Sum.elim y 1)

private lemma base_z : e.base.z = K.val ∘ coords y m := by
  funext ⟨i, b⟩
  cases b
  · simp [base, bigSite, Holonomy.Site.z, coords]
  · cases i <;> simp [base, bigSite, Holonomy.Site.z, coords, e.c.points]

private lemma test_snap (n) (σ) :
    e.test P n σ = snap P e.base (coords y m) n σ := by
  have h : (1 : Dot e.c.pole) = (1 : Dot e.c.pole).go (σ (P.eval 1 n)) := by
    simpa [eval_one] using (Dot.go_self (1 : Dot e.c.pole)).symm
  funext ⟨i, b⟩
  cases b
  · exact h
  · cases i
    · rfl
    · exact h

private lemma test_z :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      (e.test P n σ).z = echo P (coords y m) n σ := by
  simp only [e.test_snap]
  exact snap_z P _ _ e.base_z

lemma test_rel :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      Holonomy.Site.Rel σ (e.test P n 1) (e.test P n σ) := by
  filter_upwards [e.test_z P] with n h
  intro u σ hσ i
  change σ ((e.test P n 1).z i) = (e.test P n σ).z i
  rw [h 0 1 (P.center n), h u σ hσ]
  rfl

lemma trial_rel (j) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      Vertex.Rel σ (e.trial P j n 1) (e.trial P j n σ) :=
  (e.test_rel P).mono fun _ h u σ hσ => ⟨h u σ hσ, fun _ => rfl⟩

lemma trial_eventually (j) {q : Vertex e.c.pole (Slots (Option ι) m) → Prop}
    (hq : ∀ᶠ x in 𝓝 (e.target j), q x) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      q (e.trial P j n σ) := by
  change ∀ᶠ x in 𝓝 (e.base, K.val ∘ e.slope j), q x at hq
  rw [nhds_prod_eq] at hq
  obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.mp hq
  filter_upwards [snap_eventually P _ _ e.base_z ha, echo_eventually P _ hb]
    with n h g
  intro u σ hσ
  rw [trial, e.test_snap]
  exact hab ⟨h u σ hσ, g u σ hσ⟩

lemma trial_close (j) (C : ℝ) :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      dist (e.trial P j n σ).state (e.target j).state ≤ Real.exp (-C * P.k n) := by
  filter_upwards [close_echo P (coords y m) C, close_echo P (e.slope j) C,
    e.test_z P] with n h g he
  intro u σ hσ
  refine max_le ?_ (g u σ hσ)
  change dist (e.test P n σ).z e.base.z ≤ _
  rw [he u σ hσ, e.base_z]
  exact h u σ hσ

lemma trial_height (j) (c : ℝ) (hc : 0 < c) :
    ∀ᶠ n in U, ∀ i,
      (P.μ n).h ((e.trial P j n 1).z i) ≤ (P.k n : ℝ) ^ c ∧
      (P.μ n).h ((e.trial P j n 1).slope i) ≤ (P.k n : ℝ) ^ c := by
  filter_upwards [height_echo P (coords y m) c hc, height_echo P (e.slope j) c hc,
    e.test_z P] with n h g he
  intro i
  refine ⟨?_, g i⟩
  change (P.μ n).h ((e.test P n 1).z i) ≤ _
  rw [he 0 1 (P.center n)]
  exact h i

/-- Transport on the solo seed, common to all the vertices. -/
def route (n : ℕ) (σ : Arch) :=
  gal e.n σ (e.test P n 1) (e.test P n σ)

private abbrev main (n : ℕ) (σ : Arch) :=
  site (Center.shadow P e.c n σ)

private lemma main_log :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      (e.main P n σ).log = P.L n σ := by
  filter_upwards [Center.shadow_truth P e.c Dot.continuous_log] with n h
  intro u σ hσ
  funext i
  simp only [main, Holonomy.Site.log, site, stem_tgt, stem_src, Dot.log_one, sub_zero]
  exact (h i u σ hσ).2

lemma links [Curves.ProGalois] :
    ∀ᶠ n in U, ∀ u σ, σ ∈ P.packet n u →
      e.g.Links (e.route P n σ)
        (momentTransport d (χ σ) ((χ σ) ^ (m+1)) (P.b n σ)).val := by
  have hn : 1 ≤ e.n := Nat.one_le_iff_ne_zero.mpr (Nat.ne_zero_of_lt e.hm)
  filter_upwards [e.test_rel P, e.main_log P] with n h g
  intro u σ hσ
  specialize h u σ hσ
  rw [momentTransport_val, Units.val_pow_eq_pow_val]
  unfold route gal
  apply e.gen.arithmetic hn e.hd
  · intro i
    exact gradedScaling_gal1 _ (h _) (h _)
  · intro j
    rw [gal1_short_empty (h _) (h _)]
    simp [test, bigSite]
  · have hm : Holonomy.Site.Rel σ (e.main P n 1) (e.main P n σ) :=
      fun ⟨i, b⟩ => by cases b <;> exact h (.inl i, _)
    have eq := bettiMoment_gal hm e.hd
    rw [g 0 1 (P.center n), g u σ hσ] at eq
    exact eq.symm

end OAI.NumberTheory.Transcendence.Schanuel.Specialization.PathDiagram
