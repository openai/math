module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Twin
public import OAI.NumberTheory.Langlands.LatticeModifications.Lustre

/-! # Gauges on affines calibrated by the tube -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory Filter

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {s : Y.special.gd.Pixel} {I : QIdeal Y.space}
variable {A B : CommAlgCat.{0} R.k}
variable {F : FieldOver R.toGround} {Z : Set (Y.space F.ring)}

def tint (Z : Set (Y.space F.ring)) (y : Y.space A) : Set (Shade A) :=
  { l | ∀ x b c, c < Real.exp (-b) →
      (∀ f : A ⟶ F.ring, Y.space.map f y ∈ Z → ‖(f x : unitBall F.K)‖ ≤ c) →
        x ∈ l.dark b }

lemma clear_tint (h : I.Defines (s.inc ≫ Y.spIncl)) (cl : Y.Clings Z s) (y : Y.space A) :
    Shade.clear (tint Z y) (I.val y) := by
  intro a ha
  obtain ⟨c,hc,e⟩ := clings_footprint h cl y ha
  obtain ⟨b,hb,hb'⟩ := exists_between (max_lt hc zero_lt_one)
  obtain ⟨cb,hb⟩ := max_lt_iff.mp hb
  refine ⟨-Real.log b, neg_pos.mpr (Real.log_neg hb hb'),
    fun l hl => hl _ _ _ (by simpa [Real.exp_log hb] using cb) e⟩

lemma tint_here (y : Y.space A) (f : A ⟶ F.ring) (hf : Y.space.map f y ∈ Z) :
    F.lustre.shade.back f ∈ tint Z y :=
  fun _ _ _ hc e => (e _ hf).trans_lt hc

lemma tint_ultra {ι : Type} {Δ : UFrame ι} (T : TwoStage F Δ)
    (y : Y.space A) (f : ι → (A ⟶ F.ring)) (a : A ⟶ CommAlgCat.of R.k T.W)
    (ha : ∀ x, a x = T.coarsen (Δ.cls fun i => f i x))
    (hf : ∀ᶠ i in Δ.f, Y.space.map (f i) y ∈ Z) :
    T.lustre.shade.back a ∈ tint Z y := by
  intro x b c hc e
  change T.lustre.n (a x) < _
  rw [ha]
  exact (le_of_tendsto (T.lustre_lim_coarsen rfl) (hf.mono fun i => e _)).trans_lt hc

lemma trace_tint (h : I.Defines (s.inc ≫ Y.spIncl)) (cl : Y.Clings Z s)
    (y : Y.space A) {l : Shade A} (hl : l ∈ tint Z y)
    (f : A ⟶ B) (hf : l.dark 0 ≤ RingHom.ker f.hom) :
    ∃ x : s.space B, Y.spIncl.app (s.inc.app x) = Y.space.map f y := by
  refine (h.mem _).mpr ?_
  rw [I.naturality, ideal_map_bot_iff]
  intro a ha
  obtain ⟨c,hc,e⟩ := clear_tint h cl y _ ha
  exact hf (l.anti hc.le (e l hl))

lemma tint_field (h : I.Defines (s.inc ≫ Y.spIncl)) (cl : Y.Clings Z s)
    {y : Y.space F.ring} (hy : y ∈ Z) :
    ∃ x : s.space R.home, Y.spIncl.app x.val = Y.space.map F.red y := by
  refine trace_tint h cl y (tint_here y (𝟙 _) (by simpa [Y.space.map_id])) F.red ?_
  intro a e
  change F.lustre.n a < Real.exp (-0) at e
  rw [neg_zero, Real.exp_zero] at e
  exact F.residue_eq_zero.mpr e

lemma tint_root (h : I.Defines (s.inc ≫ Y.spIncl)) (cl : Y.Clings Z s)
    {y : Y.space F.ring} (hy : y ∈ Z) {x}
    (e : Y.space.map F.red y = Y.spIncl.app x) :
    point x ⊥ ∈ s.set := by
  obtain ⟨x',hx⟩ := tint_field h cl hy
  rw [← Y.spIncl_injective (hx.trans e)]
  exact (mem_red_iff _).mp x'.property _

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
