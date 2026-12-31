module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilPaint
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilHinge
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittBox
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.MoveTo
import OAI.NumberTheory.Langlands.LatticeModifications.CompleteDepth.Fixed

/-!
# Temperature control and closure correction

In the variation argument, control a gauge through a depth
and require it to be trivial at selected points. Both are ideal
conditions. They are respected by Frobenius, including when
solving the Frobenius equation to adjust after a variation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {r : S.Reading}


abbrev A0 (A : Arena p) := WittVector p (unitBall A.B)
abbrev AF (A : Arena p) := Witt.Frame p A.B
abbrev AD (A : Arena p) := Tags.depth p A.B
abbrev AJ (A : Arena p) := Tags.integralDepth p A.B

abbrev inc (A : Arena p) := Witt.Frame.map _ A.bound
abbrev see {A : Arena p} (x : A.Point) := Witt.Frame.map _ x.bound
abbrev ic (A : Arena p) : Ainf p →+* A0 A := WittVector.map A.incl
abbrev ev {A : Arena p} (x : A.Point) : A0 A →+* Ainf p := WittVector.map x.eval

variable {A : Arena p} {P : Set A.Point}

lemma anti : Antitone (AD A) := Tags.completeDepth_depth.anti

lemma arena_OK (q : l.Quake) (A : Arena p) (s) :
    (q.arenaTags A s).BoxOK (AD A) p :=
  Tags.ofTag_boxOK ..

lemma see_depth (x : A.Point) (t) : AD A t ≤ (D p t).comap (see x) := by
  intro a ha
  change see x a ∈ D p t
  simpa using Tags.map_depth x.bound ha


lemma see_inc (x : A.Point) : (see x).comp (inc A) = RingHom.id _ := by
  simpa only [x.comp,one_mul,Witt.Frame.map_id] using (Witt.Frame.map_comp x.bound A.bound).symm

lemma ev_ic (x : A.Point) (a) : ev x (ic A a) = a :=
  congrArg (fun f => WittVector.map f a) x.comp

abbrev ker (x : A.Point) := Ideal.comap (see x) ⊥

def Test (P : Set A.Point) (t : ℝ) (I : Ideal (AF A)) : Prop :=
  I = AD A t ∨ ∃ x ∈ P, I = ker x

def Mild {n : ℕ} {E : Type} (P : Set A.Point) (t) (g : Gauge n E (AF A)) :=
  ∀ ⦃I⦄, Test P t I → Gauge.Congr I g 1

variable {t t' : ℝ} {n : ℕ} {E : Type} {g f : Gauge n E (AF A)}

lemma Mild.congr (h : Mild P t g) : Gauge.Congr (AD A t) g 1 := h (.inl rfl)

lemma mild_one (P : Set A.Point) (t) : Mild P t (1 : Gauge n E (AF A)) := fun _ _ => .refl ..

lemma Mild.mono (h : Mild P t g) (le : t' ≤ t) : Mild P t' g := by
  rintro _ (rfl | ht)
  · exact h.congr.mono (anti le)
  · exact h (.inr ht)

lemma Mild.mul (h : Mild P t g) (h' : Mild P t f) : Mild P t (g * f) := by
  intro I ht; simpa using (h ht).mul (h' ht)


lemma Mild.close (h : Mild P t g) {I} (ht : Test P t I) (L : Coset n E (A0 A) (AF A)) :
    Coset.Close I L (g • L) := by
  simpa using (Coset.Close.refl I L).smul (h ht).symm

lemma Mild.anchor (h : Mild P t g) (le : t' ≤ t) {x y} (e : Gauge.Congr (AD A t') x y) :
    Gauge.Congr (AD A t') x (g * y) := by
  simpa using (h.mono le).congr.symm.mul e

private lemma fixed {U R : Type} [CommRing U] [CommRing R] [Algebra U R]
    {P : Profile n E} {T : Tags P U R} {I : ℝ → Ideal R}
    (h : T.DepthOK I p) (c : CompleteDepth I)
    (ht : 0 < t) {g} (hg : Gauge.Congr (I t) g 1) :
    ∃! f : Gauge n E R, Gauge.Congr (I (p*t)) f 1 ∧ T.F (f*g) = f := by
  have pos := mul_pos (one_pos.trans (@pgt p)) ht
  apply c.fixed pgt pos (fun f => T.F (f*g))
  · simpa using h.F_congr ht hg
  · intro x y _ _ s le he
    exact h.F_congr (pos.trans_le le) (he.mul (.refl ..))

/-- Adjustment for closure. -/
lemma cool (q : l.Quake) (ht : 0 < t) {g : Gauge S.n S.Emb (AF A)} (hg : Mild P t g) :
    ∃ f, Mild P (p*t) f ∧ ∀ s, (q.arenaTags A s).F (f*g) = f := by
  obtain ⟨f,⟨cf,hf⟩,_⟩ := fixed (arena_OK q A false).toDepthOK Tags.completeDepth_depth ht hg.congr

  refine ⟨f, ?_, fun _ => hf⟩
  rintro I (rfl | ⟨x,hx,rfl⟩)
  · exact cf
  let h := q.arenaEval x false
  have ge : Gauge.map h.ambient g = 1 := by
    simpa using (Gauge.congr_map h.ambient (L := ⊥)).mpr (hg (.inr ⟨x,hx,rfl⟩))
  apply (Gauge.congr_map h.ambient (L := ⊥)).mp
  rw [Gauge.congr_bot,map_one]
  apply (fixed (boxOK q false).toDepthOK Tags.completeDepth_depth ht
    (Gauge.Congr.refl _ 1)).unique _ ⟨.refl ..,by simp⟩
  refine ⟨?_, ?_⟩
  · simpa using cf.map h.ambient (see_depth x _)
  · rw [← ge, ← map_mul, ← h.F, hf]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil
