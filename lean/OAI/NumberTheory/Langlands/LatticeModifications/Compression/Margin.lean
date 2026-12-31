module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Good
import OAI.NumberTheory.Langlands.EntropyTensorBasic
public import OAI.NumberTheory.Langlands.EN.LowAll
public import OAI.NumberTheory.Langlands.EN.PredictionAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Controller.ControllerLimit
public import OAI.NumberTheory.Langlands.EN.EntropyHeat
import OAI.NumberTheory.Langlands.Tits.BusemannPairing
import OAI.NumberTheory.Langlands.EN.HeatSolar
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.EN.GradeEntropy

/-!
# From information margin to detector entropy

If every controller choice has a mutual-information margin, then even the
controller-free state (thermal average vertex) enjoys an entropy margin.
This part of the detector proof uses CAT(0) boundary geometry.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

open Controller

variable {A B C : Lab finiteKit} {H : Geo finiteKit} {w T : ℝ}

lemma Good.entropy_nonpos (g : Good H w) {x : State H A} (h : LowAll x 0)
    (p : Piece A B) : entropy p x ≤ 0 := by
  obtain ⟨D, rfl⟩ := LabelKit.Addable.exists_add B
  have := g.control
  have := g.split
  exact Low.entropy_nonpos (h D _)

lemma Good.negative [ReadingComparisonResults] (g : Good H w)
    {x : State H A} (h : LowAll x 0)
    (p : Piece A B) (q : Piece A C)
    {μ} (mi : 2 * μ ≤ (FinLaw.unif A).mutualInfo p q) (ht : 0 ≤ T) :
    entropy p (heat q x T) ≤ -μ * T * w := by
  obtain ⟨H₀, h₀, _, _, f, _⟩ := g.source
  have l : w * μ ≤ pairing (tag H₀ p) (tag H₀ q) := by
    apply le_trans _ (le_pairing_tag h₀.rate p q)
    nlinarith [h₀.pos]
  have s := f.J_dir_ray (tag H₀ p) (tag H₀ q) x ht
  rw [f.J_tag, f.J_tag, f.dir_tag] at s
  change _ ≤ -entropy p (heat q x T) at s
  linear_combination g.entropy_nonpos h p + s + T * l


lemma controller_entropy [Split H] (N : ALab finiteKit)
    (u : State H N.lab) (f : Context H N.lab A) (p : Piece A B)
    {d} (h : ∀ C i, entropy (p.comp (.snd ..)) (f.lift C (orbit N T u C i)) ≤ d) :
    entropy p (f.app (average N T u)) ≤ d := by
  have lim := (tracks_center N T u).lift f
  refine sub_nonpos.mp (by
    rw [← zero_mul (√(rate H B))]
    refine ge_of_tendsto (lim.mul_const _) ?_
    filter_upwards with C
    let p' := p.comp (.snd C A)
    have sub : entropy p' (f.lift C (center N T u C)) ≤ d := by
      refine ((shell N T u C).map (f.isometry_lift C)).mem (S := {x | entropy p' x ≤ d}) ?_
        (isClosed_le (continuous_entropy _) continuous_const) (h C)
      intro x hx y hy t ht ht'
      apply (entropy_interp_le _ _ _ ht ht').trans
      have hx : entropy p' x ≤ d := hx
      have hy : entropy p' y ≤ d := hy
      nlinarith
    rw [← entropy_comp_snd p (anchor H C T)]
    apply (sub_le_sub_left sub _).trans
    rw [dist_comm]
    exact (le_abs_self _).trans (abs_entropy_sub ..))


open Lab

variable {N : ALab finiteKit} {F J K : Lab finiteKit}

def orbitHot (b : Piece N.lab K) (i : C → N) :
    Piece (C.prod N.lab) (C.prod K) :=
  ((Piece.all _).prod b).pull (op _ _ i).symm

lemma orbitHot_apply (b : Piece N.lab K) (i : C → N) (v) :
    orbitHot b i v = (v.1, b (v.2 - i v.1)) := by rw [sub_eq_add_neg]; rfl

lemma orbit_hot (ht : 0 ≤ T) (b : Piece N.lab K) (i : C → N) :
    orbit N T (readLine H b T) C i = heat (orbitHot b i) 0 T := by
  rw [orbit, heat_at_zero _ _ ht, orbitHot, readLine_pull, readLine_prod, readLine_all]
  rfl

/-- Competitor entropy margin criterion. Coordinates: inverse transport
reveals the noise, the outer hot factor, then the remainder (multipliers
including cold/latent, and in particular directory-independent digit signal). -/
lemma margin [ReadingComparisonResults] (g : Good H w) (ht : 0 ≤ T)
    (p : Piece A B)
    (e : Gate A (N.lab.prod (J.prod F))) (b : Piece N.lab K)
    {x : State H F} (low : LowAll x 0)
    {μ : ℝ}
    (mi : ∀ (C : Lab finiteKit) (i : C → N)
      (q : Piece (C.prod A) (C.prod (K.prod J))),
      (∀ v, q v = (v.1, b ((e v.2).1 - i v.1), (e v.2).2.1)) →
      2 * μ ≤ (FinLaw.unif _).mutualInfo (p.comp (.snd ..)) q) :
    entropy p (push e.symm (average N T (readLine H b T) ⊗ₑ anchor H J T ⊗ₑ x))
        ≤ -μ * T * w := by
  have := g.control
  have := g.split
  let f := (Context.right N.lab (anchor H J T ⊗ₑ x)).trans (.gate _ e.symm)
  refine controller_entropy N _ f p ?_
  intro C i
  let d : Gate ((C.prod N.lab).prod (J.prod F)) (C.prod A) :=
    (Gate.assoc ..).trans ((Gate.refl _).prod e.symm)
  let r := (orbitHot b i).prod (.fst J F)
  let q := (r.pull d.symm).relabel (.assoc ..)
  have h := mi C i q (by
    intro v
    change Gate.assoc C K J (orbitHot b i (v.1, (e v.2).1), (e v.2).2.1) = _
    rw [orbitHot_apply]
    rfl)
  have eq : ∀ z y, r z = r y ↔ q (d z) = q (d y) := by
    intro z y
    change _ ↔ Gate.assoc C K J (r (d.symm (d z))) = Gate.assoc C K J (r (d.symm (d y)))
    rw [d.symm_apply_apply, d.symm_apply_apply, (Gate.assoc C K J).injective.eq_iff]
  have base : f.lift C (orbit N T (readLine H b T) C i) =
      heat q (push d (0 ⊗ₑ 0 ⊗ₑ x)) T := by
    rw [orbit_hot ht, ← push_heat d r q eq]
    unfold r d
    rw [heat_prod, heat_fst _ _ ht, push_trans]
    rfl
  rw [base]
  exact g.negative (((lowAll_zero H _).tens ((lowAll_zero H _).tens low)).push d) _ _ h ht

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
