module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Watches
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Shutters

/-!
# The ray curtain is orbital
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections _root_.MeasureTheory

variable {R : Arith}

namespace Seat

open MeasureTheory.Langlands

variable {K : Sky} {k : Seat R K}

theorem Valid.cast {p} (s : k.Valid) (hp : K.good p) (e : k.P.Eval p) :
    k.m.alpha p e = K.disp p 1 (k.castMember p e) := by
  let f := fun x => x * K.frob p * x⁻¹
  have cf : Continuous f := by unfold f; fun_prop
  have cm := s.phase.motion.continuous (s.retained hp)
  have hc := (isCompact_range cf).isClosed
  have mem : k.m.h p e ∈ Set.range f := by
    by_contra he
    have t := (hc.isOpen_compl.preimage cm).measure_pos (k.P.law p) ⟨e, he⟩
    rw [← Measure.map_apply cm.measurable hc.measurableSet.compl] at t
    rw [← k.m.law_eq_map p cm.measurable.aemeasurable] at t
    rw [s.law hp] at t
    change 0 < ((haarProb K.G).map f) (Set.range f)ᶜ at t
    rw [Measure.map_apply cf.measurable hc.measurableSet.compl, Set.preimage_compl] at t
    simp at t
  apply Classical.epsilon_spec (p := fun x => k.m.alpha p e = K.disp p 1 x)
  obtain ⟨x,hx⟩ := mem
  refine ⟨x, ?_⟩
  rw [Sky.disp, pow_one]
  exact Prod.ext rfl hx.symm

theorem Orbital.all {p} {ι : Type} (M : ι → k.Mask p) (h : ∀ i, k.Orbital p (M i))
    (s : Finset ι) :
    k.Orbital p (fun e => {z | ∀ i ∈ s, z ∈ M i e}) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (k.orbital_bot p).compl
  | @insert i s _ ih =>
    have u : (fun e => M i e ∩ {z | ∀ i ∈ s, z ∈ M i e}) =
        fun e => {z | ∀ j ∈ insert i s, z ∈ M j e} := by ext; simp
    exact u ▸ (h i).inter ih

end Seat

namespace Pitch

variable {g : Geo} {k : Seat R g.K} {p : Nat.Primes} {d d' : Arc} {F : Profile g.K.G}

theorem curtain_orbital (s : k.Valid) (hp : g.K.good p) (h : g.C.FiniteSpan)
    (τ : Ray g) : k.Orbital p (curtain g k p d τ) := by
  by_cases ht : TrueAt p d τ
  · let E := fun i => pitched p d i
    let T := fun i => {z : g.K.Z | z.1.toAdd ∈ (E i).region ∧ g.C.tag z = τ i}
    have H : ∀ i, k.Orbital p (k.shadow p (T i)) := by
      intro i
      apply Seat.Orbital.shadow _ (E i).lo (E i).hi ((E i).short.trans_lt (bandwidth_lt p))
        (fun z hz => ⟨hz.1.1.le,hz.1.2⟩)
      exact (measurableSet_Ioc.preimage (by fun_prop)).inter (g.C.borel _)
    obtain ⟨I, I_eq⟩ := visits_shadows h p d
    have e : curtain g k p d τ =
        (fun e => {z | ∀ i ∈ I, z ∈ k.shadow p (T i) e}) := by
      ext e z
      simpa [curtain, Seat.shadow, Seat.hop, s.cast hp e, step, T, E] using
        I_eq τ ht (k.castMember p e) z
    rw [e]
    exact Seat.Orbital.all (fun i => k.shadow p (T i)) H I
  · have e : curtain g k p d τ = ⊥ := by
      ext e z
      simp only [curtain, Set.mem_ofPred_eq, Pi.bot_apply, Set.bot_eq_empty, Set.notMem_empty,
        iff_false]
      exact fun H => ht H.trueAt
    rw [e]
    exact k.orbital_bot _

theorem watches_visit (hw : Watches g.K p d F) (c) :
    ∀ᵐ z ∂g.K.κ, F z ≠ 0 → ∃ τ : Ray g, Visits p d τ c z := by
  filter_upwards [hw] with z hz n
  obtain ⟨i,h⟩ := hz n
  exact ⟨_, (visits_pitch_trace h).mpr rfl⟩

theorem curtains (s : k.Valid) (hp : g.K.good p) (h : g.C.FiniteSpan)
    (hw : Watches g.K p d F) :
    k.Shutters p F (fun τ : Rays g p d => curtain g k p d τ) where
  orbital τ := curtain_orbital s hp h τ
  cover e := by
    filter_upwards [watches_visit hw (k.castMember p e)] with z hz n
    obtain ⟨τ,h⟩ := hz n
    exact ⟨⟨τ,h.trueAt⟩, h, fun _ h' => Subtype.ext (h.unique h').symm⟩

variable (g k p)

theorem curtain_up (le : d ≤ d') (τ : Ray g) :
    curtain g k p d τ ≤ curtain g k p d' τ :=
  fun _ _ h => Visits.up h le

theorem curtain_pitch (d : Arc) (i) (τ : Ray g) :
    curtain g k p (pitched p d i) τ = curtain g k p d (rebase i τ) := by
  ext
  exact visits_pitch

theorem curtain_pitch_tag (i) (τ : Ray g) (e) (z)
    (h : z ∈ curtain g k p d τ e)
    (hz : z.1.toAdd ∈ (pitched p d i).region) :
    g.C.tag z = τ i :=
  Visits.pitch_tag h hz

end Pitch
end OAI.NumberTheory.Langlands.GaloisReciprocity
