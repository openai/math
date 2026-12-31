module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Contrast

/-!
# Sleeve diamonds

Transfer preservation of a two-cut diamond via contrast of reels.
Works even on unlimited vehicles (before length restrictions), in
the absolute Era category. Quantitatively, the loss on the join and
on the meet is the *same*, and any positive loss is seen as a
strict drop in a score, so could be witnessed on a contrasting Reel.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bulk.Rinse

open scoped Ac Topology
open Filter

section

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
  [Lattice M] [BoundedOrder M] [Ranked M]
  (w : RankMono L M) (a b : L)

private theorem sup_gap :
    gap (w (a ⊔ b)) (w a ⊔ w b) = w.scale * gap a b - gap (w a) (w b) := by
  have h : w a ⊔ w b ≤ w (a ⊔ b) :=
    sup_le (w.monotone le_sup_left) (w.monotone le_sup_right)
  rw [gap_eq, sup_eq_left.mpr h, gap_eq, gap_eq, w.rk_apply, w.rk_apply]
  ring

private theorem inf_gap :
    gap (w a ⊓ w b) (w (a ⊓ b)) = w.scale * gap a b - gap (w a) (w b) := by
  have h : w (a ⊓ b) ≤ w a ⊓ w b :=
    le_inf (w.monotone inf_le_left) (w.monotone inf_le_right)
  rw [gap, inf_eq_right.mpr h, gap, gap, w.rk_apply, w.rk_apply]
  ring

end


variable {I : Type} {U : UFrame I} {C D : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)]
  [∀ i, Abel (D i)] [∀ i, Measured (D i)]
  [Serre.Available.{0}]
  {m : Bulk U C} {n : Bulk U D} (r : m.Rinse n)

/-- A tested join is preserved; need not hold for arbitrary pairs. -/
def Diamond (a b : Sb r.X) := r.down (a ⊔ b) = r.down a ⊔ r.down b

def loss (a b : ∀ i, Sb (r.X.rep i)) (i : I) : ℝ :=
  n.factor i * ((r.w i).scale * gap (a i) (b i) - gap (r.w i (a i)) (r.w i (b i)))

lemma diamond_sub (a b : ∀ i, Sb (r.X.rep i)) :
    r.Diamond (m.plan.sub _ a) (m.plan.sub _ b) ↔
      Tendsto (r.loss a b) U.f (𝓝 0) := by
  have key (a b : Sb r.X) : r.down a ⊔ r.down b ≤ r.down (a ⊔ b) :=
    sup_le (r.mono le_sup_left) (r.mono le_sup_right)
  rw [Diamond, eq_comm, ← (key ..).ge_iff_eq, ← ULPlan.sub_sup, down_sub, down_sub, down_sub,
    ← ULPlan.sub_sup, sub_le_iff]
  simp only [sup_gap]
  rfl


lemma diamond_iff_inf (a b : Sb r.X) :
    r.Diamond a b ↔ r.down (a ⊓ b) = r.down a ⊓ r.down b := by
  have key (a b : Sb r.X) : r.down (a ⊓ b) ≤ r.down a ⊓ r.down b :=
    le_inf (r.mono inf_le_left) (r.mono inf_le_right)
  obtain ⟨a, rfl⟩ := m.plan.sub_surjective _ a
  obtain ⟨b, rfl⟩ := m.plan.sub_surjective _ b
  rw [diamond_sub, ← (key ..).ge_iff_eq, ← ULPlan.sub_inf, down_sub, down_sub,
    down_sub, ← ULPlan.sub_inf, sub_le_iff]
  simp only [inf_gap]
  rfl

variable {r} {a b c : Sb r.X}

lemma Diamond.down_inf (h : r.Diamond a b) :
    r.down (a ⊓ b) = r.down a ⊓ r.down b := r.diamond_iff_inf a b |>.mp h

lemma Diamond.fill (h : r.Diamond a b) (h₁ : b ≤ c) (h₂ : c ≤ a ⊔ b) :
    r.Diamond a c := by
  apply le_antisymm
  · exact (r.mono (sup_le le_sup_left h₂)).trans
      (h.le.trans (sup_le_sup_left (r.mono h₁) _))
  · exact sup_le (r.mono le_sup_left) (r.mono le_sup_right)

end OAI.NumberTheory.Langlands.LatticeModifications.Bulk.Rinse


namespace OAI.NumberTheory.Langlands.LatticeModifications.Coat

open scoped Ac Topology
open Filter

variable {I : Type} {U : UFrame I}
variable {b : I → Bench} {H D : I → Heart}
variable {e : ∀ i, (b i).Eye (H i)}
variable {G : Type} [AddCommGroup G] {R : ∀ i, Graded (b i).N G}
variable {m : Air U H} {n : Air U D} {p : Paper R}
variable [Serre.Available.{0}]

variable (v : Reel e m p n) (X : ∀ i, (b i).N)

/-- Same as `Reel.rinse` at the underlying wire of a Strip. -/
abbrev Reel.dip : m.Rinse n where
  X := m.obj fun i => (e i).eval (X i)
  Y := n.obj fun i => (v.film i).v (X i)
  w i := (v.film i).wash (X i)
  bound := (v.level X).rises

omit [Serre.Available.{0}] in
private def index (e : ∀ i, (b i).Eye (H i)) (p : Paper R) (i : I) (X : (b i).N)
    (s t : Sb ((e i).eval X)) : Score (e i) (p.ink i) where
  X := X
  Y := X
  src := s
  tgt := t
  a := aid _
  ok := (p.ink i).id X


private theorem loss_nonneg (s t : ∀ i, Sb ((e i).eval (X i))) (i : I) :
    0 ≤ (v.dip X).loss s t i :=
  mul_nonneg (n.nonneg _) (sub_nonneg.mpr (RankMono.gap_le _ _ _))

private theorem loss_ae (s t : ∀ i, Sb ((e i).eval (X i))) :
    ∀ᶠ i in U.f, (v.dip X).loss s t i = m.factor i * gap (s i) (t i) -
      n.factor i * (index e p i (X i) (s i) (t i)).weight (v.film i) := by
  filter_upwards [v.level X] with i hi
  rw [Bulk.Rinse.loss, mul_sub, ← hi, mul_assoc]
  simp only [index, Score.weight, Film.id, Mor.aid_push]
  rfl


variable {D' : I → Heart} {n' : Air U D'}
variable {v} {P : Program e m p n'} {full : Prop}

omit [Serre.Available.{0}] in
private theorem exists_score (h : P.Contrast v full)
    (s : ∀ i, Score (e i) (p.ink i)) {ε : ℝ} (he : 0 < ε) :
    ∃ x : P.Pick, ∀ᶠ i in U.f, n'.factor i * (s i).weight ((P.play x).film i) <
      n.factor i * (s i).weight (v.film i) + ε := by
  have k : ∀ᶠ i in U.f, ∃ y, n'.factor i * (s i).weight (P.film i y) <
      n.factor i * (s i).weight (v.film i) + ε := by
    let l : (Unit → ℝ) →ₗ[ℝ] ℝ := {
      toFun := fun f => f ()
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    filter_upwards [h Unit l (.inl fun _ _ g => g ())] with i hi
    exact hi (fun _ => s i) _ (lt_add_of_pos_right _ he)
  obtain ⟨a, ha, ka⟩ := eventually_iff_exists_mem.mp k
  have := P.nonempty
  choose! x hx using ka
  refine ⟨x, ?_⟩
  filter_upwards [ha] with i hi
  exact hx i hi

/-- Preservation of a join follows by contrast against picks preserving
that join. No restriction on the size of the surrounding wire. -/
theorem Program.Contrast.diamond (h : P.Contrast v full)
    (s t : Sb (m.obj fun i => (e i).eval (X i)))
    (g : ∀ x, ((P.play x).dip X).Diamond s t) : (v.dip X).Diamond s t := by
  obtain ⟨s, rfl⟩ := m.plan.sub_surjective _ s
  obtain ⟨t, rfl⟩ := m.plan.sub_surjective _ t
  apply ((v.dip X).diamond_sub s t).mpr

  apply tendsto_order.mpr
  refine ⟨fun _ hb => .of_forall fun i => hb.trans_le (loss_nonneg v X s t i), ?_⟩
  intro ε he
  obtain ⟨x, hx⟩ := exists_score h (fun i => index e p i (X i) (s i) (t i)) (half_pos he)
  have l := (((P.play x).dip X).diamond_sub s t).mp (g x)
  filter_upwards [l.eventually (gt_mem_nhds (half_pos he)), hx,
    loss_ae (P.play x) X s t, loss_ae v X s t] with i k h₁ h₂ h₃
  change ((P.play x).dip X).loss s t i < ε / 2 at k
  rw [h₂] at k
  change (v.dip X).loss s t i < _
  rw [h₃]
  linarith only [k, h₁]

end OAI.NumberTheory.Langlands.LatticeModifications.Coat

