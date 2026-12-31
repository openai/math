module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Theater
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Kit
import OAI.NumberTheory.Langlands.VelocityGaussian
import OAI.NumberTheory.Langlands.Tune

/-! Panel selection proof. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Gr _root_.Filter Cardinal ProbabilityTheory MeasureTheory
open scoped _root_.Topology

namespace Sizes

variable {A B : Type}

lemma prod (ha : #A ≤ 𝔠) (hb : #B ≤ 𝔠) : #(A × B) ≤ 𝔠 := by
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' ha hb).trans continuum_mul_self.le

lemma countable [Countable A] : #A ≤ 𝔠 :=
  mk_le_aleph0.trans aleph0_lt_continuum.le

lemma funspace [Countable A] (hb : #B ≤ 𝔠) : #(A → B) ≤ 𝔠 := by
  rw [mk_arrow, lift_id, lift_id]
  exact (power_le_power_right hb).trans
    ((power_le_power_left continuum_ne_zero mk_le_aleph0).trans continuum_power_aleph0.le)

lemma space [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] : #A ≤ 𝔠 := by
  refine (mk_le_of_injective (Module.finBasis ℂ A).equivFun.injective).trans (funspace ?_)
  exact (mk_le_of_injective Complex.equivRealProd.injective).trans (prod mk_real.le mk_real.le)

end Sizes

variable {I : Type} {U : UFrame I}
  {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)] [∀ i, CutOK (L i)]
  {A : Type} [CompleteLattice A] [Ranked A] [CutOK A]
  {Y Z : Film L} {b : I → Bins} {g : GradeAccess L A}

variable [VelocityKit]

namespace Star

variable {d : Film L} (s : Star U d)
include s

omit [VelocityKit] in
lemma approx : Bins.Approx U d := .gaussian tendsto_const_nhds s

omit [CutOK A] in
lemma law_vel (h : g.Tuned U Y b) : (g.vel d).law = gaussianReal 0 1 :=
  h.vel_gaussian tendsto_const_nhds s

lemma law_play (h : g.Tuned U Y b) (r : g.Ready (g.vel d)) :
    (g.play d).law = gaussianReal 0 1 :=
  (h.law r.write).symm.trans (s.law_vel h)

lemma ge_play (h : g.Tuned U Y b) (r : g.Ready (g.vel d)) (t : ℝ) :
    g.Read (fun i => (d i).ge t) ((g.play d).ge t) := by
  have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  exact h.read_play s.approx r (by rw [s.law_vel h]; exact measure_singleton _)

end Star

lemma Twins.rectangle {d d' : Film L} (tw : Twins U d d') (h : g.Tuned U Y b)
    (s : Star U d) (s' : Star U d') (r : g.Ready (g.vel d)) (r' : g.Ready (g.vel d'))
    (t t' : ℝ) :
    rk ((g.play d).ge t) * rk ((g.play d').ge t') ≤ rk ((g.play d).ge t ⊓ (g.play d').ge t') := by
  rw [← sub_le_sub_iff_left (rk ((g.play d).ge t))]
  apply h.read_gap (s.ge_play h r t) (s'.ge_play h r' t')
  rw [← Score.law_real_Ici, ← Score.law_real_Ici, s.law_play h r, s'.law_play h r']
  intro _ hu
  filter_upwards [tw, s] with i eq l
  rw [Pi.one_apply, one_mul, gap, ← Score.law_real_Ici, ← Score.pairLaw_real_Ici_prod_Ici, eq, l]
  simpa only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul] using hu.le

namespace Engine.Realized

variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {e : Engine n M} {tell : Film L → Tits e.X → Prop}
  (r : e.Realized U Z tell) (l : Located U Y Z)
include r l

omit [CutOK A] in
lemma velocity_eq (h : g.Tuned U Y b) {d d' ξ} (f : tell d ξ) (f' : tell d' ξ) :
    g.vel d = g.vel d' :=
  h.twin (r.star f).approx (r.star f').approx l.around zero_lt_one
    (by simpa only [dist_self] using r.rays f f' 1 zero_lt_one)

omit [CutOK A] in
lemma velocity_pair (h : g.Tuned U Y b) {d d' ξ η} (f : tell d ξ) (f' : tell d' η)
    (t : Tracks U Y d d' b) :
    (g.vel d).pair (g.vel d') = ξ.tpair η e.p := by
  have x := (r.star f).approx
  have y := (r.star f').approx
  rw [← h.dPair_eq x y t, dPair_eq_near (x.tame r.mass) (y.tame r.mass) l.around]
  exact dPair_eq_tpair (x.tame r.mass) (y.tame r.mass) (r.speed f) (r.speed f') (r.rays f f')

lemma many [FiniteDimensional ℂ M] :
    ∀ᶠ b in Bins.many U, e.Wins U Y tell b := by
  classical
  let J := Ori × M × {x : VecN n // x ≠ 0}
  have c : #J ≤ 𝔠 := by
    have hc : #Ori ≤ 𝔠 := by
      let f : Ori → Bool
        | .low => true
        | .high => false
      have hi : Function.Injective f := by rintro (_|_) (_|_) <;> simp [f]
      exact (mk_le_of_injective hi).trans Sizes.countable
    exact Sizes.prod hc (Sizes.prod Sizes.space ((mk_subtype_le _).trans Sizes.space))
  let target (j : J) := e.line j.1 j.2.1 j.2.2
  have avail (j) : ∃ d, tell d (target j) := r.single _ _ j.2.2.property
  choose d hd using avail
  have track : ∀ᶠ b in Bins.many U, ∀ i j, Tracks U Y (d i) (d j) b :=
    Bins.many_forall c fun i => Bins.many_forall c fun j =>
      many_tracks r.mass l.bounded (r.star (hd i)).approx (r.star (hd j)).approx
  filter_upwards [track] with b ht
  intro A _ _ _ g hr h z
  let tone (p v x) := if hx : x ≠ 0 then g.play (d (p,v,⟨x,hx⟩)) else 0
  have tone_ok p v x hx : tone p v x = g.play (d (p,v,⟨x,hx⟩)) := dite_eq_left hx
  have reads p v x (hx : x ≠ 0) D (hf : tell D (e.line p v x)) : tone p v x = g.play D := by
    rw [tone_ok p v x hx]
    exact congrArg g.send (r.velocity_eq l h (hd _) hf)
  have ready p v x (hx : x ≠ 0) D (hf : tell D (e.line p v x)) : g.Ready (g.vel D) := by
    obtain ⟨D',hf',vis⟩ := z p v x hx
    rwa [r.velocity_eq l h hf hf']
  have vis (j) := ready _ _ _ j.2.2.property _ (hd j)
  refine ⟨⟨tone, hr, ?_, ?_, ?_⟩, reads⟩
  · intro p v x hx q w y hy
    rw [tone_ok _ _ _ hx, tone_ok _ _ _ hy]
    refine (h.pair (vis _).write (vis _).write).symm.trans ?_
    exact r.velocity_pair l h (hd _) (hd _) (ht ..)
  · intro p v x hx
    rw [tone_ok _ _ _ hx]
    exact (r.star (hd _)).law_play h (vis _)
  · intro v x y hi a u
    have hx : x ≠ 0 := hi.ne_zero 0
    have hy : y ≠ 0 := hi.ne_zero 1
    obtain ⟨_,_,f,f',tw⟩ := r.twins v hi
    rw [reads _ _ _ hx _ f, reads _ _ _ hy _ f']
    exact tw.rectangle h (r.star f) (r.star f') (ready _ _ _ hx _ f) (ready _ _ _ hy _ f') a u

end Engine.Realized

theorem theater : Theater := ⟨fun r l => r.many l⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
