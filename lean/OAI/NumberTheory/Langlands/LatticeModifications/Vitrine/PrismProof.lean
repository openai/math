module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.Vitrine.Mirror
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkerProper
public import OAI.NumberTheory.Langlands.LatticeModifications.CrossLaws

/-!
# From Mirror to supported discrepancy
-/

-- Only theorem public.
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vitrine

open _root_.CategoryTheory AG Space Wall

set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
  [ChowBM k] [Biv (Space k)]
  [MarkProper p k 2 Unit] [MarkerProper p k 2 Unit]

lemma post_base {w : List (Step 2 Unit)} (L : SlotLevel w) (a : Op (L.spine p k σ))
    {Y Z : Space k} {q : Z ⟶ Y} {u v} (s : IsPullback v q (L.spine p k σ) u) :
    (a.base s).post q (Category.comp_id _) = A.pull u (a.post _ (Category.comp_id _)) :=
  (a.post_base (MarkerProper.project L.range bounded.ι_mapsBounded (MarkProper.proper ..))
    (BRep.id _) (.id_vert _) s _ s).symm

variable [Orientation k] [ChowCharge k]

lemma apart {w w' : List (Step 2 Unit)} {L : SlotLevel w} {L' : SlotLevel w'}
    {a : Op (L.spine p k σ)} {a' : Op (L'.spine p k σ)}
    {Y Z : Space k} {q : Z ⟶ Y} {u v u' v'}
    {s : IsPullback v q (L.spine p k σ) u} {s' : IsPullback v' q (L'.spine p k σ) u'}
    (lantern : BareLantern p k 2 Unit σ) (n : Neutral σ w) (n' : Neutral σ w')
    (h : A.pull u (a.post _ (Category.comp_id _)) ≠ A.pull u' (a'.post _ (Category.comp_id _))) :
    Apart L L' a a' s s' := by
  rw [← post_base L a s, ← post_base L' a' s'] at h
  refine ⟨h, lantern.lit n L a, lantern.lit n' L' a', fun d d' e => h ?_⟩
  rw [lantern.charge_unique d d' s s' e]

variable [JetOrientation p k 2 Unit] [ChainOrientation p k 2 Unit]
  [MarkerOrientation p k 2 Unit] [Crossing p k 2 Unit]
  [CorrMatrix p k 2 Unit] [CrossingLaws p k 2 Unit]

public theorem discrepancy_of_mirror {hp} (h : Mirror p k hp)
    (lantern : BareLantern p k 2 Unit σ) : Discrepancy p k hp := by
  obtain ⟨d, display, obverse⟩ := h
  intro a t m i j
  obtain ⟨α, deg, e⟩ := display i
  refine ⟨α, deg, bounded.act_degree (Corr.cross_degree [] [] rfl rfl) deg, ?_⟩
  intro _ _ b _ _ _ P k₀ k₁ w
  apply apart lantern ((chord p k hp).r.dst.neutral ()) (chord p k hp).neutral
  erw [e]
  exact obverse b P k₀ k₁ w _

end OAI.NumberTheory.Langlands.LatticeModifications.Vitrine
