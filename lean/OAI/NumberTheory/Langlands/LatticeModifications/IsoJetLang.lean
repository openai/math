module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtStd
public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.Solution
public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetImprint
public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralLang
import OAI.NumberTheory.Langlands.AG.Cartesian
import OAI.NumberTheory.Langlands.AG.Finite

/-! Lang on the perfected jet group. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.jetPerf
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} (σ : Equiv.Perm E) {t u : ℕ∞} {A : CommAlgCat.{0} k}

variable (p k n t) in
def frob : jetPerf p k n E t ⟶ jetPerf p k n E t := (jet.frob p k n σ t).perfection p

variable (p k n t) in
def lang : jetPerf p k n E t ⟶ jetPerf p k n E t := (jet.lang p k n σ t).perfection p

lemma lang_def (g : jetPerf p k n E t A) :
    (lang p k n σ t).app g = ((frob p k n σ t).app g)⁻¹ * g := by
  have h : lang p k n σ t = Gr.lang (frob p k n σ t) := by
    apply PerfectLocal.hom_ext p
    intro B _ x
    apply raw.injective
    rw [raw_def, raw_def]
    rfl
  rw [h]; rfl

lemma raw_frob [PerfectRing A p] (g : jetPerf p k n E t A) :
    raw ((frob p k n σ t).app g) = Gauge.jf σ (raw g) := by rw [raw_def, raw_def]; rfl

lemma frob_trunc [PerfectRing A p] (g : Gauge n E (WittVector p A)) :
    (frob p k n σ t).app (trunc t g) = trunc t (Gauge.wf σ g) := by
  apply raw.injective
  rw [raw_frob, raw_trunc, raw_trunc, Gauge.trunc_wf]

lemma F_arrow (ht : 0 < t) (g : jetPerf p k n E t A) :
    (F p k n t 1 σ).app ((arrow _ _ _ _ ht).app g) =
      (arrow _ _ _ _ ht).app ((frob p k n σ t).app g) := by
  have h : arrow _ _ _ _ ht ≫ F p k n t 1 σ = frob p k n σ t ≫ arrow _ _ _ _ ht := by
    apply PerfectLocal.hom_ext p
    intro B _ g
    obtain ⟨g,rfl⟩ := trunc_surj ht g
    rw [Space.comp_app, Space.comp_app, arrow_trunc, frob_trunc, arrow_trunc, F_pt]
    congr 1
    · apply Lats.pt_bijective.injective
      rw [← latSpace.F_pt, Lats.pt_std, latSpace.F_std]
    · funext e; apply Units.ext; ext i j : 1
      change Ghost.map (pfrobPow B p 1) (algebraMap _ _ ((g (σ.symm e)).val i j)) = _
      rw [Ghost.map_witt, pfrobPow_one]
      rfl
  exact congrArg (·.app g) h

lemma lang_geo [Finite E] [LangAPI k] (t : ℕ) :
    FiniteMap (lang p k n σ t) ∧ Etale (lang p k n σ t) :=
  let h := jet.lang_cover p k n σ t
  ⟨h.1.base (h.2.1.cartesian p).flip, h.2.1.perfection p⟩

variable [IntegralLang p n E] {K : Type} [Field K] [Algebra k K] [IsAlgClosed K]
  [PerfectRing (CommAlgCat.of k K) p]

lemma lang_solution (h : 0 < t) (b : jetPerf p k n E t (CommAlgCat.of k K)) :
    ∃ x, (lang p k n σ t).app x = b := by
  obtain ⟨b,rfl⟩ := trunc_surj h b
  have : ZeroCast K p := ZeroCast.algebra k K p
  have : PerfectRing K p := inferInstanceAs (PerfectRing (CommAlgCat.of k K) p)
  obtain ⟨x,hx⟩ := IntegralLang.gauge (K := K) σ b
  refine ⟨trunc t x, ?_⟩
  rw [lang_def, frob_trunc, inv_mul_eq_iff_eq_mul, ← map_mul]
  exact congrArg (trunc t) hx

lemma lang_lift (h : 0 < t) (le : t ≤ u) (b : jetPerf p k n E u (CommAlgCat.of k K)) {x}
    (hx : (lang p k n σ t).app x = (lower le).app b) :
    ∃ y, (lang p k n σ u).app y = b ∧ (lower le).app y = x := by
  obtain ⟨z,hz⟩ := lang_solution σ (h.trans_le le) b
  rw [lang_def, inv_mul_eq_iff_eq_mul, ← raw.injective.eq_iff, map_mul, raw_frob] at hx hz
  rw [raw_lower] at hx
  have := ZeroCast.algebra k (CommAlgCat.of k K) p
  obtain ⟨y,hy,e⟩ := Gauge.solve_lower σ h le hx ⟨_,hz⟩
  refine ⟨raw.symm y, ?_, raw.injective ?_⟩
  · rw [lang_def, inv_mul_eq_iff_eq_mul, ← raw.injective.eq_iff, map_mul, raw_frob,
      MulEquiv.apply_symm_apply]
    exact hy
  · rwa [raw_lower, MulEquiv.apply_symm_apply]

end OAI.NumberTheory.Langlands.LatticeModifications.jetPerf
