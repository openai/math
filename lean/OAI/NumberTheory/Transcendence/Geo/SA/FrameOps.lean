module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiChain
public import OAI.NumberTheory.Transcendence.Geo.Betti.Relative

/-! # Effective enumerable frames

For the internal computation of actual Betti cohomology. We will pass
to smaller models, eventually degreewise finite, via **effective** maps
of frames. In particular we are concerned not just to find the abstract
group type, but to relate the result effectively to actual cohomology
classes in the chosen representation.

This file sets up the notion of effectively presented frame (`frData`).
Later files: reversing weak equivalences, perfection.

Recall (`Geo.Betti.Frame`, `Relative`): a frame specifies the cochain
complex for each coefficient group, degreewise functions on generators.
Maps are natural pullbacks, thus contravariant on cochains. The cone
of a map gives the fiber on cochains.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.FramePerf
open Betti Frame
open scoped BettiEff

/-- Representation typeclasses for frames. -/
abbrev GenReps (F : Frame) := ∀ i, ERep (F.gen i)
class CoReps (F : Frame) where
  term (A : Type) [AddCommGroup A] [ERep A] (i : ℤ) : ERep ((F.cochain A).E i)
attribute [reducible] CoReps.term
attribute [scoped instance low] CoReps.term

/-- Lower bound certificate. -/
def frBound (F : Frame) : ETask :=
  FIND b : ℤ, ∀ i, F.gen i → b ≤ i

/-- The frames we use internally:
effective operations at arbitrary coefficients, effective discrete
enumeration of the generators, explicit lower bound. -/
def frData (F : Frame) [GenReps F] [CoReps F] : ETask :=
  (BCoef A, addGroupOps A ⟶ₑ
    cxOps (F.cochain A) ∧ₑ INPUT i, getE (@Frame.eval F A _ i)) ∧ₑ
  (INPUT i, enumerate (F.gen i) ∧ₑ decEqE (F.gen i)) ∧ₑ
  frBound F

/-- Optional finiteness data. -/
def frFin (F : Frame) [GenReps F] : ETask :=
  INPUT i, finData (F.gen i)

/-- Effective pullback. -/
def frMap {F G : Frame} [CoReps F] [CoReps G] (f : F ⟶ G) : ETask :=
  BCoef A, addGroupOps A ⟶ₑ getE (f.pull A)

scoped macro "RFR " Fs:ident+ ", " t:term : term =>
  Fs.foldrM (init := t) fun F t =>
    `(ALL ($F:ident : Frame) [GenReps $F] [CoReps $F], $t)

scoped macro "EFR " Fs:ident+ ", " t:term : term =>
  Fs.foldrM (init := t) fun F t =>
    `(RFR $F, frData $F ⟶ₑ $t)

example :
    Can (EFR F, cxOps (F.chain ℤ) ∧ₑ
      INPUT i, decEqE ((F.chain ℤ).E i) ∧ₑ enumerate ((F.chain ℤ).E i)) := by eff

/-- Weak equivalence of frames. -/
def Weak {F G : Frame} (f : F ⟶ G) : Prop :=
  ∀ (A : Type) [AddCommGroup A], (f.pull A).Qiso

variable {F G H : Frame}

lemma weak_id (F : Frame) : Weak (𝟙 F) :=
  fun _ _ => Cx.Hom.qiso_id

lemma Weak.comp {f : F ⟶ G} {g : G ⟶ H} (hf : Weak f) (hg : Weak g) : Weak (f ≫ g) :=
  fun A _ => (hf A).comp (hg A)

@[scoped effect] lemma map_id :
    Can (ALL (F : Frame) [CoReps F], frMap (𝟙 F)) := by
  eff_intro' F A +_
  rw [id_pull]
  eff

@[scoped effect] lemma map_comp :
    Can (ALL (F G H : Frame) [CoReps F] [CoReps G] [CoReps H]
      (f : F ⟶ G) (g : G ⟶ H), frMap f ⟶ₑ frMap g ⟶ₑ frMap (f ≫ g)) := by
  eff_intro' F G H f g A +_
  rw [comp_pull]
  eff

/-! ## Cone -/

instance reps_cone [CoReps F] [CoReps G] (f : F ⟶ G) : CoReps (cone f) :=
  ⟨fun _ _ _ _ => inferInstance⟩

@[scoped effect low] lemma data_cone :
    Can (EFR F G, ALL f : F ⟶ G, frMap f ⟶ₑ frData (cone f)) := by
  eff_intro' F G f +_
  eff_split
  · eff_intro' A +_
    eff_split
    · eff_change cxOps (Cx.fiber (f.pull A))
      eff
    eff_intro i
    eff_change getE (coneEval (A := A) (i := i) f)
    unfold coneEval
    eff_split
    · eff_intro x
      dsimp
      eff
    · eff_intro l
      dsimp
      eff
  eff_split
  · eff_intro i
    eff_change enumerate (G.gen i ⊕ F.gen (i-1)) ∧ₑ decEqE (G.gen i ⊕ F.gen (i-1))
    eff
  eff_obtain b hb : frBound F
  · eff
  eff_obtain c hc : frBound G
  · eff
  eff_use min b c
  · eff
  rintro i (x|x)
  · exact min_le_of_right_le (hc i x)
  · exact min_le_of_left_le ((hb _ x).trans (by omega))

@[scoped effect low] lemma fin_cone :
    Can (BFrame F G, frFin F ⟶ₑ frFin G ⟶ₑ ALL f : F ⟶ G, frFin (cone f)) := by
  eff_intro' F G f i
  eff_change finData (G.gen i ⊕ F.gen (i-1))
  eff

@[scoped effect] lemma inclusion :
    Can (ALL (F G : Frame) [CoReps F] [CoReps G] (f : F ⟶ G),
      frMap (cone.inclusion f)) := by
  eff_intro' F G f A +_
  eff_change getE (Cx.fiber.π (f.pull A))
  eff

@[scoped effect] lemma coneMap :
    Can (ALL (F G F' G' : Frame) [CoReps F] [CoReps G] [CoReps F'] [CoReps G']
      (f : F ⟶ G) (f' : F' ⟶ G') (g : G ⟶ G') (h : F ⟶ F') (w : _),
      frMap g ⟶ₑ frMap h ⟶ₑ frMap (cone.map f f' g h w)) := by
  eff_intro' F G F' G' f f' g h w A +_
  dsimp only [cone.map]
  eff

lemma weak_cone_map {F' G' : Frame} (f : F ⟶ G) (f' : F' ⟶ G')
    {g : G ⟶ G'} {h : F ⟶ F'} (hg : Weak g) (hh : Weak h) (w) :
    Weak (cone.map f f' g h w) :=
  fun A _ => Cx.fiber.qiso_map (congrArg (fun k => k.pull A) w) (hg A) (hh A)

example :
    Can (EFR F G H, ALL (f : F ⟶ G) (g : G ⟶ H),
      frMap f ⟶ₑ frMap g ⟶ₑ frData (cone (cone.inclusion (f ≫ g)))) := by eff

/-! ## Shift -/

abbrev shift (F : Frame) (n : ℤ) : Frame where
  cochain A _ := (F.cochain A).shift n
  post p := (F.post p).shift n
  gen i := F.gen (i+n)
  eval := F.eval
  eval_post _ _ _ := F.eval_post ..

def shiftMap (f : F ⟶ G) (n : ℤ) : shift F n ⟶ shift G n where
  pull A _ := (f.pull A).shift n
  naturality p := congrArg (fun k => Cx.Hom.shift k n) (f.naturality p)

lemma Weak.shiftMap {f : F ⟶ G} (hf : Weak f) (n : ℤ) : Weak (shiftMap f n) :=
  fun A _ => (Cx.Hom.qiso_shift _).mpr (hf A)

instance repsShift [CoReps F] (n : ℤ) : CoReps (shift F n) :=
  ⟨fun _ _ _ _ => inferInstance⟩

@[scoped effect low] lemma data_shift :
    Can (EFR F, INPUT n, frData (shift F n)) := by
  eff_intro' F n
  eff_split
  · eff_intro' A +_
    eff_split
    · eff_change cxOps ((F.cochain A).shift n)
      eff
    · eff_intro i
      eff_change getE (@Frame.eval F A _ (i+n))
      eff
  eff_split
  · eff_intro i
    eff_change enumerate (F.gen (i+n)) ∧ₑ decEqE (F.gen (i+n))
    eff
  eff_obtain b hb : frBound F
  · eff
  eff_use b-n
  · eff
  exact fun i x => sub_le_iff_le_add.mpr (hb (i+n) x)

@[scoped effect low] lemma fin_shift :
    Can (BFrame F, frFin F ⟶ₑ INPUT n, frFin (shift F n)) := by
  eff_intro' F n i
  eff_change finData (F.gen (i+n))
  eff

@[scoped effect] lemma map_shift :
    Can (ALL (F G : Frame) [CoReps F] [CoReps G] (f : F ⟶ G),
      frMap f ⟶ₑ INPUT n, frMap (shiftMap f n)) := by
  eff_intro' F G f n A +_
  eff_change getE ((f.pull A).shift n)
  eff

def cancelShift (F : Frame) (n : ℤ) : F ⟶ shift (shift F n) (-n) where
  pull A _ :=
    ((F.cochain A).shiftZero.hom).comp
      ((F.cochain A).shiftAdd (add_neg_cancel n)).hom
  naturality p := by ext i x; simp [shift]

lemma weak_cancelShift (F : Frame) (n : ℤ) : Weak (cancelShift F n) :=
  fun _ _ => (Cx.iso_qiso _).comp (Cx.iso_qiso _)

@[scoped effect] lemma map_cancelShift :
    Can (ALL (F : Frame) [CoReps F], INPUT n, frMap (cancelShift F n)) := by
  eff_intro' F n A i x
  dsimp only [cancelShift]
  simp
  eff

/-! ## Short exact sequences and rotation -/

/-- Short exact sequence (on cochains for each coefficient). -/
def Exact (f : F ⟶ G) (g : G ⟶ H) : Prop :=
  ∀ (A : Type) [AddCommGroup A], Cx.ShortExact (g.pull A) (f.pull A)

variable {f : F ⟶ G} {g : G ⟶ H}

def Exact.arrow (s : Exact f g) : cone f ⟶ H where
  pull A _ := (s A).toFiber
  naturality p := by
    ext i x
    · exact g.post_pull p x
    · simp [cone]

lemma Exact.weak (s : Exact f g) : Weak s.arrow :=
  fun A _ => (s A).qiso_toFiber

@[scoped effect] lemma map_exact :
    Can (EFR F G H, ALL (f : F ⟶ G) (g : G ⟶ H) (s : Exact f g),
      frMap g ⟶ₑ frMap s.arrow) := by
  eff_intro' F G H f g s A i x
  dsimp only [Exact.arrow]
  rw [Cx.ShortExact.toFiber_f_apply]
  eff

def connecting (f : F ⟶ G) : cone f ⟶ shift F (-1) where
  pull A _ := Cx.fiber.ι (f.pull A)
  naturality p := by ext <;> simp [cone, shift]

lemma exact_connecting (f : F ⟶ G) :
    Exact (cone.inclusion f) (connecting f) :=
  fun A _ => Cx.fiber.shortExact (f.pull A)

@[scoped effect] lemma map_connecting :
    Can (EFR F G, ALL f : F ⟶ G, frMap (connecting f)) := by
  eff_intro' F G f A +_
  eff_change getE (Cx.fiber.ι (f.pull A))
  eff

end OAI.NumberTheory.Transcendence.Effective.FramePerf
