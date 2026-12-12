module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Coda
public import OAI.NumberTheory.Transcendence.MixedTate.MT.General
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

/-!
# Identification via the lens

Conclude the identification of the mixed Tate heart. Use fullness and
subobject lifting on effective systems, then apply our recognition
criterion. The proof covers augmented realizations as well (for Nori).
-/

@[expose] public section
noncomputable section

open CategoryTheory MonoidalCategory

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open DAgm MumfordTate Groups RSys Pred

variable {k : Type} [Field k]
variable {I : Type*} {p : Pred qbar I} [Fact p.TensorClosed]

section

variable {a : Type} [DecidableEq a] [Fintype a]
  (X : RSys qbar I a) (t : RSys qbar I Unit)

lemma untwists : (X.tens t).Isomorphic (X.lineTwist t) := by
  rw [lineTwist_eq_tens]; exact isomorphic_reindex ..

lemma line_add (i j : ℤ) : ((t.linePow i).tens (t.linePow j)).Isomorphic (t.linePow (i+j)) := by
  rw [linePow_add]; exact untwists ..

variable {t} (H : EffMixed k ⥤ p.Obj) [H.Braided]

/-- Criterion for a model via twisting. -/
lemma system_model [H.Full] [H.Faithful]
    (e : (H.obj (pureObj (Qpos k) 1)).sys.Isomorphic t)
    (cover : ∀ X : p.Obj, ∃ (n : ℕ) (M : EffMixed k),
      (X.sys.tateTwist t n).Isomorphic (H.obj M).sys) :
    Model k H := by
  have c : p.TensorClosed := Fact.out
  have pt := c.iso (H.obj _).prop e
  let neg (n : ℕ) : p.Obj := ⟨_, c.linePow pt (-(n:ℤ))⟩
  have one : Nonempty (neg 0 ≅ 𝟙_ _) := by
    apply Pred.isomorphic_iff.mp
    change (t.linePow _).Isomorphic _
    rw [Nat.cast_zero, neg_zero, linePow_zero]
    exact .refl _
  have cancel (n : ℕ) :
      Nonempty (neg n ≅ H.obj (pureObj (Qpos k) 1) ⊗ neg (n+1)) := by
    apply Pred.isomorphic_iff.mp
    have w := line_add t 1 (-(n+1:ℕ))
    rw [linePow_one, show (1:ℤ)+ -(n+1:ℕ)= -(n:ℤ) by omega] at w
    exact ((e.tens (.refl _)).trans w).symm
  let N : Denoms _ := ⟨neg, one.some, fun n => (cancel n).some⟩
  refine ⟨N, tensor_model _ _ _ _ fun X => ?_⟩
  obtain ⟨n, M, w⟩ := cover X
  have u := untwists (X.sys.tateTwist t n) (t.linePow (-n))
  change Isomorphic _ (tateTwist _ t (-n)) at u
  rw [tateTwist_tateTwist_neg] at u
  exact ⟨n, M, Pred.isomorphic_iff.mp ((w.symm.tens (.refl _)).trans u)⟩

end

variable [CharZero k] [Algebra.IsAlgebraic ℚ k] {s : k →+* ℂ} [Instruments]

/-- Realization sharing the Hodge realization, identifying Tate
and generating the target. -/
structure SharpLens (L : Lens s p) (r : HT → I) (t : RSys qbar I Unit) : Prop where
  restriction M : (L.sys M).restrict qbar r = (perform s).sys M
  one : (L.sys (Qpos k 1)).Isomorphic t
  minimal : ∀ {p' : Pred qbar I}, p'.TensorClosed →
    (∀ M, Heart (Qpos k) M → p' (L.sys M)) → p ≤ p'

namespace SharpLens

variable {L : Lens s p} {r : HT → I} {t : RSys qbar I Unit} (h : SharpLens L r t)

lemma cross (L : Lens s p) (X Y : EffMixed k) :
    ((L.view.obj X).sys.tens (L.view.obj Y).sys).Isomorphic (L.view.obj (X ⊗ Y)).sys :=
  (Pred.isomorphic_iff.mpr ⟨(asIso (L.δ X Y)).symm⟩)

omit [Fact p.TensorClosed] in
lemma faithful (L : Lens s p) (ok : Success s) : L.view.Faithful := by
  have := ok.clear
  constructor
  intro X Y f g e
  exact (Env _).ι.map_injective ((perform s).faithful X.property Y.property (congrArg Pred.Hom.val e))

include h

omit [Fact p.TensorClosed] in
lemma full (ok : Success s) : L.view.Full := by
  constructor
  rintro X Y ⟨f, m⟩
  have j : ((perform s).sys X.obj).IsHom ((perform s).sys Y.obj) f := by
    rw [← h.restriction, ← h.restriction]
    exact m.restrict le_rfl _
  obtain ⟨g, e⟩ := ok.full X.property Y.property f j
  exact ⟨⟨g⟩, Pred.Hom.ext e⟩

lemma tate : p t :=
  (Fact.out : p.TensorClosed).iso (L.mem (.line _ trivial)) h.one

lemma lines (n : ℕ) : (L.sys (Qpos k n)).Isomorphic (t.linePow n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, linePow_zero]
    exact Pred.isomorphic_iff.mpr ⟨asIso L.η⟩
  | succ n ih =>
    let a := pureObj (Qpos k) n
    let b := pureObj (Qpos k) 1
    let d := pureObj (Qpos k) (n+1)
    let e : a ⊗ b ≅ d := (Env _).isoMk (stepping k n).some
    have w := line_add t n 1
    rw [linePow_one, ← Nat.cast_succ] at w
    exact (Pred.isomorphic_iff.mpr ⟨L.view.mapIso e.symm⟩).trans
      ((cross L a b).symm.trans ((ih.tens h.one).trans w))

abbrev aug : (perform s).Augment r where
  sys := L.sys
  underlying := h.restriction
  hom := L.hom
  t := t
  lines := h.lines

lemma mult : h.aug.Mult := by
  intro M N x y
  let Z := (⟨M, x⟩ : EffMixed k) ⊗ ⟨N, y⟩
  exact ⟨_, Z.property, cross L ⟨M, x⟩ ⟨N, y⟩⟩

lemma generated : p = h.aug.Positive.Generate :=
  le_antisymm (h.minimal (tensorClosed_generate _) (fun _ x => .of (h.aug.positive x)))
    (h.aug.generate_le Fact.out (fun _ => L.mem))

lemma fullOn [Chevalley] (ok : Success s) : p.FullOn r := by
  rw [h.generated]; exact h.aug.fullOn ok.sub h.mult

lemma systems (ok : Success s)
    {a : Type} [DecidableEq a] [Fintype a] (X : RSys qbar I a) :
    p X ↔ ∃ (n : ℕ) (M : EffMixed k), (X.tateTwist t n).Isomorphic (L.view.obj M).sys := by
  conv_lhs => rw [h.generated, h.aug.generate_iff ok.sub h.mult]
  exact ⟨fun ⟨n, M, x, e⟩ => ⟨n, ⟨M, x⟩, e⟩, fun ⟨n, M, e⟩ => ⟨n, M.obj, M.property, e⟩⟩

theorem identification (ok : Success s) : Identification t L.view where
  range := ok.range
  faithful := faithful L ok
  full := h.full ok
  tate := h.one
  stable :=
    have := faithful L ok
    have := h.full ok
    system_model _ h.one (fun X => (h.systems ok _).mp X.prop)
  systems := h.systems ok
  effective_subquotient _ M sq := by
    obtain ⟨X, x, e⟩ := (h.aug.pane ok.sub h.mult).sub (h.aug.positive M.property) sq
    exact ⟨⟨X, x⟩, e⟩

end SharpLens

variable (s)

lemma sharpLens : SharpLens (lens s) id hTate where
  restriction _ := rfl
  one := by
    have e := (perform s).isomorphic_line 1
    rw [Nat.cast_one, linePow_one] at e
    exact e
  minimal := systems_min s

variable {s}

lemma Success.identification (ok : Success s) : Identification hTate (render s) :=
  (sharpLens s).identification ok

lemma Success.frames (ok : Success s) {a : Type} [DecidableEq a] [Fintype a] {X : HSys a}
    (x : Systems s X) : ∃ (i : FI) (P : TMatrix i), X.Isomorphic P.toSys := by
  rw [(sharpLens s).generated] at x
  have := ok.clear
  exact ok.sub.triangular (sharpLens s).mult x

lemma Success.kummer (ok : Success s) (ku : (perform s).Kummer) {z : ℂ}
    (x : Systems s (kummer z)) : z ∈ logSpace := by
  rw [(sharpLens s).generated] at x
  have := ok.clear
  exact ok.full.log (sharpLens s).mult ku x

end OAI.NumberTheory.Transcendence.MixedTate.MT

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

theorem IdentificationTheorem.assemblyStep [Ensemble] : IdentificationTheorem :=
  ⟨inferInstance, inferInstance, inferInstance, standard_success.1.identification⟩

theorem GeneralIdentification.assemblyStep [Ensemble] [ChangeLaw] : GeneralIdentification :=
  ⟨inferInstance, inferInstance, inferInstance, fun s => (success s).identification⟩

end OAI.NumberTheory.Transcendence.MixedTate.MT
namespace OAI.NumberTheory.Transcendence.MixedTate

open MT

theorem MTFrames.assemblyStep [Ensemble] : MTFrames := fun x => standard_success.1.frames x

theorem MTKummer.assemblyStep [Ensemble] (logs : MTLogs) : MTKummer :=
  fun {_} => ⟨standard_success.1.kummer (ensemble_kummer _), logs⟩

end OAI.NumberTheory.Transcendence.MixedTate
