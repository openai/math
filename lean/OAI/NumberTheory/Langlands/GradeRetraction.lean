module

public import OAI.NumberTheory.Langlands.Harmonic.Feature
import OAI.NumberTheory.Langlands.Hyper.SplitProof

/-!
# Retraction from all hypercohomology can be taken preserving internal grades

Strengthens `Recital.feature` (P3 L7476).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Hyper

namespace Hyper

variable {k : Type} [Field k] [CharZero k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C}
  {A B : Type} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {a : Signed k A} {b : Signed k B}
  {Q : Type} [AddCommGroup Q] [Module k Q] {w : Grade k Q}

/-- Evaluate at zero for new generators (when their differentials map to zero):
factors on cohomology and respects internal grading there with target grading. -/
lemma Attach.evaluate (d : Attach a.dga w)
    (f : a.Hom b) (hf : ∀ q, f (d.d q) = 0) :
    ∃ g : d.dga.coh.Hom b,
      (∀ x : a.dga.closed, g (d.embedding.onCoh (a.dga.q x)) = f x) ∧
      ∀ t x, g ((d.twirl t).act.onCoh x) = b.scale t (g x) := by
  have h : ∀ q, b.dga.d ((0 : Q →ₗ[k] B) q) = f.asD (d.d q) := fun q => (hf q).symm
  let p := d.lift f.asD 0 Grade.degree_zero h
  refine ⟨d.dga.lift (p.toHom.comp d.dga.incl) (fun x => (p.commute x).symm),
    fun x => d.lift_base _ _ _ h _, fun t x => ?_⟩
  obtain ⟨x,rfl⟩ := d.dga.surj_q x
  change p ((d.twirl t).act x) = b.spin t (p x)
  unfold p
  induction x.val using Free.induction a w with
  | base x =>
    rw [Mark.act_base,lift_base,lift_base]
    exact (f.scale t x).symm
  | gen x =>
    rw [Mark.act_gen,lift_gen,lift_gen]
    exact (map_zero _).symm
  | add _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | mul _ _ hx hy => rw [map_mul,map_mul,hx,hy,map_mul,map_mul]

variable
  {L : Type} [AddCommGroup L] [Module k L] {T : Trial k C L}
  {F : Type} [AddCommGroup F] [Module k F]
  {P : Family k Q F L} (r : Attach a.dga P.gr) {W : Submodule k L}

/-- Graded refinement of `Stage`, lemma stage_extend. -/
lemma Family.Slot.grade_extend (s : P.Slot 1)
    (h : T.Detected J W) (hA : a.From 0) (hQ : P.gr.From 1)
    (f : a.Hom b) (hf : ∀ q ∈ P.ker W, f (r.d q) = 0) :
    ∃ u : ((s.stage T r).ambient J).Hom b,
      (∀ x, u ((s.stage T r).base J x) = f x) ∧
      ∀ t x, u (RingH.post ((s.stage T r).internal.actAlg t) x) = b.scale t (u x) := by
  rw [stage_eq]
  have := splitResult
  obtain ⟨c⟩ := P.splitting r h hA hQ
  obtain ⟨g,bg,eg⟩ := (P.kernel T r W).rel.evaluate f (fun q => hf q q.prop)
  refine ⟨g.comp c.p, ?_, ?_⟩
  · intro x
    change g (c.p ((P.ext T r).base.cls J x)) = _
    induction x using a.induction with
    | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy,map_add]
    | homog i x hx =>
      let v : a.dga.closed := ⟨x,rfl⟩
      rw [((P.ext T r).base.rep J hx).eq
        ((P.ext T r).base.rep_q J (x := v) hx) (fun _ => rfl), c.base,bg]
  · intro t x
    change g (c.p (RingH.post ((P.ext T r).act (r.twirl t)) x)) = _
    rw [c.acts]
    exact eg t _

end Hyper

namespace Palette.Input

variable {A : Arena} {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module ℂ L]
  {P : Palette A L} {T : Trial ℂ C L}
  {W : Submodule ℂ L} {R : Arena} {p : A.Hom R}

lemma graded_retract (h : P.Input T J W p) :
    ∃ g : ((P.stage T).ambient J).Hom R.signed, Function.LeftInverse g h.image ∧
      ∀ t x, g (RingH.post ((P.stage T).internal.actAlg t) x) = R.gr.scale t (g x) := by
  obtain ⟨g,bg,eg⟩ := P.slot.grade_extend (a := A.signed) (b := R.signed) (P := P.family)
    A.relation h.detected A.gr.from_zero A.label_from p.signed h.p_d
  refine ⟨g,fun x => ?_,eg⟩
  obtain ⟨x,rfl⟩ := h.surj x
  rw [image_p]
  exact bg x

end Palette.Input

namespace Harmonic

open HeckeLFunctions Arena CompactlySupported

variable {K : Type} [Group K] [TopologicalSpace K]
  {H : Harmonic K} {Y : Type} [TopologicalSpace Y]
  {P : Permission (TimeGroup K)}
  {C : Type 1} [SmallCategory C]
  {T : Trial ℝ C (H.Labels Y P)} {J : GrothendieckTopology C}
  [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {d₀ : C_c(Y, ℝ) →ₗ[ℝ] ℝ} {d : C_c(Y, ℂ) →ₗ[ℂ] ℂ}
  {p : H.Prepared d₀ d J T}

/-- Retraction respecting also the internal grading. -/
public theorem Recital.graded_feature (r : Recital p) :
    ∃ (f : (H.R P.n).signed.Hom (RingH.signed J (H.feature T)))
      (g : (RingH.signed J (H.feature T)).Hom (H.R P.n).signed),
      Function.LeftInverse g f ∧
      (∀ t x, g (RingH.post ((H.movie T).actAlg t) x) = (H.R P.n).gr.scale t (g x)) ∧
      (∀ N x, RingH.post ((H.montage T).eval N) (f x) = p.play N x) ∧
      ∀ i y, y ∈ H.movieTop T J i ↔ ∃ x, (H.R P.n).gr.Homog i x ∧ f x = y := by
  obtain ⟨f,_,_,he,ht⟩ := r.feature
  let M : Cutoff := ⟨2,le_rfl⟩
  obtain ⟨g,hg,h⟩ := (p.input M).graded_retract
  refine ⟨f, g.comp (RingH.post ((H.montage T).eval M)), ?_, ?_, he, ht⟩
  · intro x
    exact (congrArg g (he M x)).trans (hg x)
  · intro t x
    rw [Signed.Hom.comp_apply, Signed.Hom.comp_apply]
    refine Eq.trans (congrArg g ?_) (h t _)
    exact congrArg RingH.ofH (((H.montage T).eval_pres M).comm t (RingH.ofH.symm x)).symm

end Harmonic
end OAI.NumberTheory.Langlands
