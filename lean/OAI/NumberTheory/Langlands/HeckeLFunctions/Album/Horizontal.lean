module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Chatter
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Plays
public import OAI.NumberTheory.Langlands.Harmonic.Vertical

/-!
# Album action on ring coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open LinearAlgebra.Langlands

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}
  {X : (A.D P).Test} {Y : (A.D Q).Test} {Z : (A.D R).Test}

open Harmonic

def Chord.complex {E : (P : Permission G.Z) → Sys ℝ (A.D P).Test} (c : A.Chord E) :
    A.Chord (fun P => (E P).complex) where
  map i := Complexif.map (c.map i)
  up _ _ := Complexif.ext (c.up ..) (c.up ..)
  comp _ _ _ := Complexif.ext (c.comp ..) (c.comp ..)

variable (G H) in
def renameC {P Q : Permission G.Z} (f : P ⟶ Q) :
    Complexif (H.Labels G.Pt Q) →ₗ[ℂ] Complexif (H.Labels G.Pt P) :=
  Complexif.map (relabel G H f)

lemma rename_sigma (N : Cutoff) (f : P ⟶ Q) (x) :
    (H.palette G.Pt P N).σ ((H.pullB le_rfl f.sub).grade 2 x) =
      renameC G H f ((H.palette G.Pt Q N).σ x) := by
  change H.tensLabel G.Pt P (H.sigmaB N P.n (H.pullB (le_refl N) f.sub x.val)) = _
  rw [H.sigmaB_pull _ _ _ (H.pullLegs_single _) (H.pullLegs_J _) x.prop]
  exact Complexif.ext (Prod.ext rfl (map_zero (G.divPull f)).symm)
    (Prod.ext rfl (map_zero (G.divPull f)).symm)

lemma rename_ch (f : P ⟶ Q) (z) : renameC G H f (H.chLabel G.Pt Q z) =
    H.chLabel G.Pt P (Complexif.map (G.divPull f) z) := by
  simp only [chLabel, LinearMap.neg_apply, map_neg, neg_inj]
  exact Complexif.ext (Prod.ext (map_zero (H.pullTens f.sub)) rfl)
    (Prod.ext (map_zero (H.pullTens f.sub)) rfl)

variable (A)

abbrev score (N P) := H.stage N (A.trial P)
abbrev music (N P) := H.algebra N (A.trial P)
abbrev hall (N P) := H.ambient N (A.trial P) (A.D P).J

variable [G.DivPull] [HaveOmega k]

omit [G.DivPull] in
def lowC : A.Chord (fun P => (A.trial P).complex.A) := A.low.complex

def midC : A.Chord (fun P => (A.trial P).complex.M) := A.mid.complex

variable {A}

lemma midC_i (i : A.Hop X Y) (x) :
    A.midC.map i ((A.trial Q).complex.i.app Y x) =
      (A.trial P).complex.i.app X (A.lowC.map i x) :=
  Complexif.ext (mid_i i _) (mid_i i _)

lemma p_midC (i : A.Hop X Y) (x) :
    (A.trial P).complex.p X (A.midC.map i x) =
      renameC G H i.f ((A.trial Q).complex.p Y x) := rfl

/-- Trial comparison by the Chord actions. -/
def trialC (A : Album k G H) (f : P ⟶ Q) :
    Trial.Map (.id ℂ) ((A.trial Q).complex.pull (A.shift f).functor) (A.trial P).complex where
  kern := (A.lowC.shift f).semi
  mid := (A.midC.shift f).semi
  lab := renameC G H f
  incl X := midC_i (.across f X)
  proj _ _ := rfl

variable (N : Cutoff)

lemma fiber (i : A.Hop X Y) :
    (H.palette G.Pt Q N).Bridge (A.trial Q).complex
      (H.palette G.Pt P N) (A.trial P).complex
      (H.pullB le_rfl i.f.sub) (A.midC.map i) :=
  ⟨_, p_midC i, rename_sigma N i.f⟩

variable (A) in
def act : A.Chord (fun P => (A.music N P).coeff.toSys) where
  map i := (fiber N i).map
  up u x := ((fiber N (.up u)).congr (.res u)
    (DFunLike.congr_fun (H.pullB_id _ N)) (A.midC.up u) x).trans (Palette.Bridge.res_map u _)
  comp i j x := ((fiber N j).map_map (fiber N i) x).trans
    (Palette.Bridge.congr ((fiber N i).comp (fiber N j)) (fiber N (i.thenDo j))
      (DFunLike.congr_fun (H.pullB_comp le_rfl j.f.sub le_rfl i.f.sub).symm)
      (A.midC.comp i j) x)

lemma act_isMap (i : A.Hop X Y) :
    ((A.music N Q).str Y).IsMap ((A.music N P).str X) ((A.act N).map i) :=
  (fiber N i).isMap

lemma act_internal (i : A.Hop X Y) :
    ((A.score N Q).internal.gr Y).Degree ((A.score N P).internal.gr X) 0 ((A.act N).map i) :=
  (fiber N i).internal.degree

lemma act_base (i : A.Hop X Y) (x) :
    (A.act N).map i ((A.score N Q).sections.app Y x) =
      (A.score N P).sections.app X (H.pullB (le_refl N) i.f.sub x) :=
  (fiber N i).base x

lemma act_entry (i : A.Hop X Y) (x) :
    (A.act N).map i ((A.score N Q).entry.app Y x) =
      (A.score N P).entry.app X (A.lowC.map i x) :=
  (fiber N i).entry (midC_i i x)

lemma midC_conj (i : A.Hop X Y) (x) :
    A.midC.map i (Complexif.conj x) = Complexif.conj (A.midC.map i x) :=
  Complexif.ext rfl (map_neg (A.mid.map i) _)

lemma act_j (i : A.Hop X Y) (x) :
    (A.act N).map i ((H.jMap (A.trial Q) N).app Y x) =
      (H.jMap (A.trial P) N).app X ((A.act N).map i x) := by
  let e := H.jBridge (A.trial Q) N Y
  let d := H.jBridge (A.trial P) N X
  refine (e.map_map (fiber N i) x).trans
    (Eq.trans ?_ ((fiber N i).map_map d x).symm)
  exact Palette.Bridge.congr _ _ (fun _ => (H.jB_pull le_rfl i.f.sub _).symm)
    (midC_conj i) x

omit [G.DivPull] [HaveOmega k] in
lemma pull_drop {M} (h : M ≤ N) (f : P ⟶ Q) (x) :
    H.pullB (le_refl M) f.sub (H.shrinkB h Q.n x) =
      H.shrinkB h P.n (H.pullB (le_refl N) f.sub x) := by
  have e := H.pullB_comp h (𝟙 _) le_rfl f.sub
  have e' := H.pullB_comp le_rfl f.sub h (𝟙 _)
  rw [Category.comp_id] at e
  rw [Category.id_comp] at e'
  exact DFunLike.congr_fun (e.symm.trans e') x

lemma act_drop {M} (h : M ≤ N) (i : A.Hop X Y) (x) :
    (A.act M).map i ((H.dropMap (A.trial Q) h).app Y x) =
      (H.dropMap (A.trial P) h).app X ((A.act N).map i x) := by
  let e := H.dropBridge (A.trial Q) h Y
  let d := H.dropBridge (A.trial P) h X
  exact (e.map_map (fiber M i) x).trans
    (((fiber M i).comp e).congr (d.comp (fiber N i)) (pull_drop N h i.f) (fun _ => rfl) x |>.trans
      ((fiber N i).map_map d x).symm)

variable (A)

/-- Horizontal morphism on a substitution. -/
def moveArrow (f : P ⟶ Q) :
    Palette.Arrow (.id ℂ) (H.palette G.Pt Q N) (A.trial Q).complex
      (H.palette G.Pt P N) (A.trial P).complex (A.shift f).functor where
  base := H.pullB le_rfl f.sub
  trial := A.trialC f
  compat := rename_sigma N f

def moveMap (f : P ⟶ Q) :
    ((A.music N Q).pull (A.shift f).functor).Hom (A.music N P) :=
  (A.moveArrow N f).map.hom

lemma move_fit (f : P ⟶ Q) :
    Chord.Fits (V := fun P => (A.music N P).coeff)
      (A.act N) f (A.moveMap N f).cycle := fun _ _ => rfl

def moveH (f : P ⟶ Q) : (A.hall N Q).Hom (A.hall N P) :=
  (A.moveArrow N f).hom (A.shift f).lifts

lemma moveH_eq (f : P ⟶ Q) (x) :
    A.moveH N f x = RingH.post (A.moveMap N f) (RingH.pull (A.shift f).lifts x) :=
  RingH.cross_linear (A.shift f).lifts (A.moveArrow N f).map x

lemma moveH_id (x) : A.moveH N (𝟙 P) x = x := by
  rw [moveH_eq]
  exact congrArg RingH.ofH ((A.move_fit N (𝟙 P)).id (RingH.ofH.symm x))

lemma moveH_comp (f : P ⟶ Q) (g : Q ⟶ R) (x) :
    A.moveH N (f ≫ g) x = A.moveH N f (A.moveH N g x) := by
  rw [moveH_eq, moveH_eq, moveH_eq]
  exact congrArg RingH.ofH ((A.move_fit N f).comp (A.move_fit N g) (A.move_fit N (f ≫ g))
    (RingH.ofH.symm x))

lemma moveH_diagonal (f : P ⟶ Q) {x} (hx : x ∈ (A.score N Q).diagonal (A.D Q).J) :
    A.moveH N f x ∈ (A.score N P).diagonal (A.D P).J :=
  (A.moveArrow N f).diagonal _ hx

lemma moveH_j (f : P ⟶ Q) (x) :
    H.jH (A.trial P) N (A.moveH N f x) =
      A.moveH N f (H.jH (A.trial Q) N x) :=
  (A.moveArrow N f).square (A.shift f).lifts
    (H.jArrow (A.trial P) N) (H.jArrow (A.trial Q) N) (A.moveArrow N f)
    (H.jB_pull le_rfl f.sub)
    (fun X _ => (midC_conj (.across f X) _).symm) x

lemma moveH_drop (f : P ⟶ Q) {M} (h : M ≤ N) (x) :
    A.moveH M f (H.dropH (A.trial Q) h x) =
      H.dropH (A.trial P) h (A.moveH N f x) := by
  rw [dropH_eq, dropH_eq]
  exact ((A.moveArrow N f).square (A.shift f).lifts
    (H.dropArrow (A.trial P) h) (H.dropArrow (A.trial Q) h) (A.moveArrow M f)
    (fun _ => (pull_drop N h f _).symm) (fun _ _ => rfl) x).symm

lemma moveH_c₁ (f : P ⟶ Q)
    (a : (A.trial Q).Good (A.D Q).J) (b : (A.trial P).Good (A.D P).J) (l) :
    A.moveH N f (H.c₁ N a l) = H.c₁ N b (Complexif.map (G.divPull f) l) := by
  rw [c₁_apply, c₁_apply, ← rename_ch]
  exact (A.moveArrow N f).on_mark _ a.complex b.complex _

variable {A}
open CompactlySupported

lemma Plays.move_play {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ} {d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ}
    (p : A.Plays d₀ d) (f : P ⟶ Q) (x) :
    A.moveH N f (p.play Q N x) = p.play P N (H.pullR f.sub x) := by
  obtain ⟨x,rfl⟩ := ((p.prepared Q).input N).surj x
  rw [← H.toR_pull (le_refl N), Prepared.play_toR, Prepared.play_toR]
  exact (A.moveArrow N f).on_base _ _

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
