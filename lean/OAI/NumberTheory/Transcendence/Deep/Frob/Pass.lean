module

public import OAI.NumberTheory.Transcendence.Deep.Frob.Op
public import Mathlib.Data.Matrix.Mul

/-!
# Relative Frobenius operations

Evaluate finite-level Frobenius operations between two fibers of a
framed family, when the two specializations are related by Frobenius on
reductions.
* `LogFam.IsFrame` etc.
* `Pass.matrix`: transition, naturality, compatibility with absolute.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Deep.Crys

section
variable {I J K R S M N : Type*} [CommRing R] [CommRing S]
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module S N]

/-- Express `y` as a column list in the generators `x`. -/
def Columns [Fintype I] (x : I → M) (y : J → M) (A : Matrix I J R) : Prop :=
  ∀ j, y j = ∑ i, A i j • x i

namespace Columns

variable [Fintype I] {x : I → M} {y : J → M} {A : Matrix I J R}

lemma map (h : Columns x y A)
    (σ : R →+* S) (f : M →+ N) (hf : ∀ r m, f (r • m) = σ r • f m)
    {x' : I → N} {y' : J → N} (hx : ∀ i, f (x i) = x' i) (hy : ∀ j, f (y j) = y' j) :
    Columns x' y' (A.map σ) := by
  intro j
  rw [← hy, h, map_sum]
  simp only [hf, hx, Matrix.map_apply]

lemma sum [Fintype J] (h : Columns x y A) (v : J → R) :
    ∑ j, v j • y j = ∑ i, A.mulVec v i • x i := by
  simp_rw [h _, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_smul]

lemma trans [Fintype J] (h : Columns x y A)
    {z : K → M} {B : Matrix J K R} (k : Columns y z B) :
    Columns x z (A * B) := fun j =>
  (k j).trans (h.sum (fun i => B i j))

lemma unique (h : Columns x y A) {B : Matrix I J R} (k : Columns x y B)
    (hx : LinearIndependent R x) : A = B := by
  ext i j
  exact Fintype.linearIndependent_iffₛ.mp hx
    (fun i => A i j) (fun i => B i j) ((h j).symm.trans (k j)) i

lemma unique_sum [Fintype J] (h : Columns x y A) (hx : LinearIndependent R x)
    {u : I → R} {v : J → R} (e : ∑ i, u i • x i = ∑ j, v j • y j) :
    u = A.mulVec v :=
  funext (Fintype.linearIndependent_iffₛ.mp hx _ _ (e.trans (h.sum v)))

lemma exists_basis (b : Module.Basis I R M) (y : J → M) :
    ∃ A : Matrix I J R, Columns b y A :=
  ⟨Matrix.of (fun i j => b.repr (y j) i), fun j => (b.sum_repr (y j)).symm⟩

end Columns
end

/-- Canonical scalar structure on an affine specified literally. -/
inductive ExactSec {R : Type} [CommRing R] : (S : LogSch) → (R →+* S.X.𝒪.Sections) → Prop
  | refl {P : PrelogSh (Sp R).𝒪} {h : P.IsLog} :
      ExactSec (.mk (Sp R) P h) (scalars R)

def Base.Exact (a : Base) : Prop := ExactSec a.S a.sec

lemma Data.exact {R k : Type} [CommRing R] [CommRing k] (a : Data R k) :
    a.base.Exact := ExactSec.refl

end OAI.NumberTheory.Transcendence.Deep.Crys

namespace OAI.NumberTheory.Transcendence

attribute [local irreducible] DiffSpace.derived LogFam.space LogFam.Map.space LogFam.spaceScalar

variable {J : Type} [SmallCategory J] {T : LogSch} {F : J ⥤ LogFam T}
variable {I : Type} {A : Cell J} {i : ℤ}

namespace LogFam

open Deep.Crys

/-- These vectors form a basis on any affine strict specialization. -/
def IsFrame (v : I → hcell F A i) : Prop :=
  ∀ {R : Type} [CommRing R] {P : PrelogSh (Sp R).𝒪} {h : P.IsLog}
    {u : LogSch.mk (Sp R) P h ⟶ T}
    {G : J ⥤ LogFam (LogSch.mk (Sp R) P h)} (g : DMap G F u), g.IsBC →
    letI := drScalar G (scalars R)
    ∃ b : Module.Basis I R (hcell G A i), ∀ j, b j = g.hcell A i (v j)

variable {S : LogSch} {G : J ⥤ LogFam S} {u : S ⟶ T}

/-- Specialize vectors. -/
def DMap.spec (g : DMap G F u) (v : I → LogFam.hcell F A i) (j : I) :
    LogFam.hcell G A i :=
  g.hcell A i (v j)

lemma DMap.spec_naturality (g : DMap G F u)
    {S' : LogSch} {G' : J ⥤ LogFam S'} {u' : S' ⟶ T} {c : S' ⟶ S}
    (g' : DMap G' F u') (f : DMap G' G c)
    (h : ∀ j, (f.app j).hom ≫ (g.app j).hom = (g'.app j).hom)
    (v : I → LogFam.hcell F A i) (j : I) :
    f.hcell A i (g.spec v j) = g'.spec v j := by
  rw [DMap.spec, ← AddMonoidHom.comp_apply, ← hcell_comp, hcell_congr _ g' h]
  rfl

variable {v : I → hcell F A i} {R : Type} [CommRing R] {α : R →+* S.X.𝒪.Sections}

lemma IsFrame.bc (h : IsFrame v) {g : DMap G F u} (hg : g.IsBC) :
    IsFrame (g.spec v) := by
  intro R _ P hp u' G' f hf
  obtain ⟨b, hb⟩ := h (g.comp f) (hg.comp hf)
  exact ⟨b, fun j => (hb j).trans (by rw [DMap.hcell_comp]; rfl)⟩

lemma IsFrame.exists_basis (h : IsFrame v) (ha : ExactSec S α) {g : DMap G F u} (hg : g.IsBC) :
    letI := drScalar G α
    ∃ b : Module.Basis I R (hcell G A i), (b : I → hcell G A i) = g.spec v := by
  cases ha
  obtain ⟨b, hb⟩ := h g hg
  exact ⟨b, funext hb⟩

lemma IsFrame.linearIndependent (h : IsFrame v) (ha : ExactSec S α)
    {g : DMap G F u} (hg : g.IsBC) :
    letI := drScalar G α
    LinearIndependent R (g.spec v) := by
  let := drScalar G α
  obtain ⟨b, hb⟩ := h.exists_basis ha hg
  rw [← hb]
  exact b.linearIndependent

lemma IsFrame.exists_columns [Fintype I] (h : IsFrame v) (ha : ExactSec S α)
    {g : DMap G F u} (hg : g.IsBC) {K : Type*} (y : K → hcell G A i) :
    letI := drScalar G α
    ∃ M : Matrix I K R, Columns (g.spec v) y M := by
  let := drScalar G α
  obtain ⟨b, hb⟩ := h.exists_basis ha hg
  rw [← hb]
  exact Columns.exists_basis ..

end LogFam

namespace Deep.Crys

open LogFam LogSch

variable {p : ℕ} [Fact p.Prime] {a b : Base}

/-- A pair of fiber parameters related by Frobenius on reductions,
over a PD-compatible map. -/
structure Pass (p : ℕ) [Fact p.Prime] (u : a ⟶ b) (s : a.S ⟶ T) (t : b.S ⟶ T) : Prop where
  modp : a.S₀.IsMod p
  w : a.ι ≫ u.hom ≫ t = frob p modp ≫ a.ι ≫ s
  fst : s.IsStrict
  snd : t.IsStrict
  exact : a.Exact

namespace Pass

variable {u : a ⟶ b} {s : a.S ⟶ T} {t : b.S ⟶ T}

abbrev rel (g : Pass p u s t)
    {D : J ⥤ LogFam a.S} {E : J ⥤ LogFam b.S}
    (X : Model a D) (Y : Model b E)
    (x : DMap D F s) {y : DMap E F t} (hy : y.IsBC) : X.Map Y :=
  X.relFrob Y g.modp u x hy g.w

variable [Fintype I]

def IsMatrix (g : Pass p u s t) (o : Op) (h : HasCoord F)
    (v : I → hcell F A i) (M : Matrix I I a.B.A) : Prop :=
  ∀ {D : J ⥤ LogFam a.S} {E : J ⥤ LogFam b.S}
    (X : Model a D) (Y : Model b E)
    (x : DMap D F s) {y : DMap E F t} (hy : y.IsBC),
    letI := drScalar D a.sec
    Columns (x.spec v) (fun j => o.pull (g.rel X Y x hy) (h.bc hy) A i (y.spec v j)) M

variable {v : I → hcell F A i}
variable {c d : Base} {u' : c ⟶ d} {s' : c.S ⟶ T} {t' : d.S ⟶ T}

lemma transfer (g : Pass p u s t) (g' : Pass p u' s' t') (o : Op) (h : HasCoord F)
    (m : c ⟶ a) (n : d ⟶ b) (eq : u' ≫ n = m ≫ u)
    (e : m.hom ≫ s = s') (e' : n.hom ≫ t = t')
    {D : J ⥤ LogFam a.S} {E : J ⥤ LogFam b.S}
    (X : Model a D) (Y : Model b E)
    {x : DMap D F s} (hx : x.IsBC) {y : DMap E F t} (hy : y.IsBC)
    {M : Matrix I I a.B.A}
    (hM : letI := drScalar D a.sec
          Columns (x.spec v) (fun j => o.pull (g.rel X Y x hy) (h.bc hy) A i (y.spec v j)) M) :
    g'.IsMatrix o h v (M.map m.scal.ring) := by
  intro D' E' X' Y' x' y' hy'
  let := drScalar D a.sec
  let := drScalar D' c.sec
  apply hM.map m.scal.ring ((hx.lift x' _ e).hcell A i)
    ((hx.lift x' _ e).hcell_smul m.scal.ring m.map_sec A i)
    (x.spec_naturality x' _ (hx.lift_hom x' _ e) v)
  intro j
  have sq := Model.relFrob_naturality X' Y' X Y g'.modp g.modp u' u x' hy' x hy
    g'.w g.w m n eq (hx.lift x' _ e) (hy.lift y' _ e') (hx.lift_hom x' _ e) (hy.lift_hom y' _ e')
  rw [← y.spec_naturality y' (hy.lift y' _ e') (hy.lift_hom y' _ e')]
  exact (o.pull_square sq (h.bc hy') (h.bc hy) ..).symm

lemma model_exists (h : HasCoord F) {s : a.S ⟶ T} (hs : s.IsStrict) :
    ∃ (D : J ⥤ LogFam a.S) (_X : Model a D) (x : DMap D F s), x.IsBC :=
  ⟨_, .standard _ _ (h.bc (dCart_isBC F hs)), _, dCart_isBC F hs⟩

lemma matrix_exists (g : Pass p u s t) (o : Op) (h : HasCoord F) (hv : IsFrame v) :
    ∃ M, g.IsMatrix o h v M := by
  obtain ⟨D, X, x, hx⟩ := model_exists h g.fst
  obtain ⟨E, Y, y, hy⟩ := model_exists h g.snd
  obtain ⟨M, hM⟩ := hv.exists_columns g.exact hx
    (fun j => o.pull (g.rel X Y x hy) (h.bc hy) A i (y.spec v j))
  exact ⟨_, g.transfer g o h (𝟙 _) (𝟙 _) (by simp) (by simp) (by simp) X Y hx hy hM⟩

def matrix (g : Pass p u s t) (o : Op) (h : HasCoord F) (hv : IsFrame v) : Matrix I I a.B.A :=
  (g.matrix_exists o h hv).choose

lemma spec (g : Pass p u s t) (o : Op) (h : HasCoord F) (hv : IsFrame v) :
    g.IsMatrix o h v (g.matrix o h hv) :=
  (g.matrix_exists o h hv).choose_spec

lemma IsMatrix.unique {g : Pass p u s t} {o : Op} {h : HasCoord F}
    {M} (hM : g.IsMatrix o h v M) (hv : IsFrame v) :
    M = g.matrix o h hv := by
  obtain ⟨D, X, x, hx⟩ := model_exists h g.fst
  obtain ⟨E, Y, y, hy⟩ := model_exists h g.snd
  let := drScalar D a.sec
  exact (hM X Y x hy).unique (g.spec o h hv X Y x hy) (hv.linearIndependent g.exact hx)

lemma naturality (g : Pass p u s t) (g' : Pass p u' s' t') (o : Op) (h : HasCoord F)
    (hv : IsFrame v) (m : c ⟶ a) (n : d ⟶ b) (eq : u' ≫ n = m ≫ u)
    (e : m.hom ≫ s = s') (e' : n.hom ≫ t = t') :
    (g.matrix o h hv).map m.scal.ring = g'.matrix o h hv := by
  obtain ⟨D, X, x, hx⟩ := model_exists h g.fst
  obtain ⟨E, Y, y, hy⟩ := model_exists h g.snd
  exact IsMatrix.unique (g.transfer g' o h m n eq e e' X Y hx hy (g.spec o h hv X Y x hy)) hv

lemma matrix_congr (g : Pass p u s t) {u₂ s₂ t₂} (g' : Pass p u₂ s₂ t₂)
    (o : Op) (h : HasCoord F) (hv : IsFrame v) (eu : u = u₂) (es : s = s₂) (et : t = t₂) :
    g.matrix o h hv = g'.matrix o h hv := by subst_vars; rfl

lemma diagonal (l : a.Lift p) (hs : s.IsStrict) (ha : a.Exact) :
    Pass p l.φ s s where
  modp := l.modp
  w := by rw [← l.sp, Base.Hom.w_assoc]
  fst := hs
  snd := hs
  exact := ha

lemma diagonal_spec (l : a.Lift p) (g : Pass p l.φ s s) (o : Op)
    (h : HasCoord F) (hv : IsFrame v) {D : J ⥤ LogFam a.S}
    {x : DMap D F s} (hx : x.IsBC) :
    letI := drScalar D a.sec
    Columns (x.spec v) (fun j => o.abs l (h.bc hx) A i (x.spec v j)) (g.matrix o h hv) := by
  let X := Model.standard _ _ (h.bc hx)
  have eq : g.rel X X x hx = l.map X :=
    Model.Map.ext_bc hx rfl (fun j => X.relFrob_app X _ _ x hx _ j)
  have e := g.spec o h hv X X x hx
  rw [eq] at e
  exact e

lemma matrix_mulVec (g : Pass p u s t) (o : Op) (h : HasCoord F) (hv : IsFrame v)
    {D : J ⥤ LogFam a.S} {E : J ⥤ LogFam b.S}
    (X : Model a D) (Y : Model b E)
    {x : DMap D F s} (hx : x.IsBC) {y : DMap E F t} (hy : y.IsBC)
    (α : I → a.B.A) (β : I → b.B.A)
    (w :
      letI := drScalar D a.sec
      letI := drScalar E b.sec
      ∑ j, α j • x.spec v j =
        o.pull (g.rel X Y x hy) (h.bc hy) A i (∑ j, β j • y.spec v j)) :
    α = (g.matrix o h hv).mulVec (fun j => u.scal.ring (β j)) := by
  let := drScalar D a.sec
  let := drScalar E b.sec
  apply (g.spec o h hv X Y x hy).unique_sum (hv.linearIndependent g.exact hx)
  rw [w, map_sum]
  exact Finset.sum_congr rfl fun j _ => o.pull_smul ..

end Pass
end Deep.Crys

namespace LogFam.DMap.IsBC

variable {S U : LogSch} {K : Type*} [Category* K]
variable {D : K ⥤ LogFam S} {E : K ⥤ LogFam T} {G : K ⥤ LogFam U}
variable {s : S ⟶ T} {t : T ⟶ U} {u : S ⟶ U}

lemma afterCast {f : DMap D E s} (h : f.IsBC) {s' : S ⟶ T} (e : s = s') :
    (f.castBase e).IsBC := by subst e; exact h

lemma lifted {g : DMap E G t} {f : DMap D G u} (h : g.IsBC) (k : f.IsBC)
    (e : s ≫ t = u) : (h.lift f s e).IsBC := by
  subst u
  have b := k.base.of_comp h.base
  refine ⟨b, fun j => ⟨.of_comp ?_ (h.app j).strict, b, ?_⟩⟩
  · rw [lift_hom]
    exact (k.app j).strict
  · refine IsPullback.of_right ?_
      (congrArg LogSch.Hom.hom (((h.lift f s rfl).app j).w)) (h.app j).sq
    rw [← LogSch.comp_hom, lift_hom]
    exact (k.app j).sq

end LogFam.DMap.IsBC

namespace Deep.Crys

open LogFam LogSch

variable {T' T₀ : LogSch} {F' : J ⥤ LogFam T'} {F₀ : J ⥤ LogFam T₀}
variable {r : T ⟶ T₀} {r' : T' ⟶ T₀} {I' : Type}

/-- Witness that frames are related by a matrix at an affine specialization
where the two parameter charts refer to the same fiber. -/
def Transition {S : LogSch} {R : Type} [CommRing R] [Fintype I]
    (f : DMap F F₀ r) (f' : DMap F' F₀ r')
    (v : I → hcell F A i) (v' : I' → hcell F' A i)
    (s : S ⟶ T) (s' : S ⟶ T') (α : R →+* S.X.𝒪.Sections) (L : Matrix I I' R) : Prop :=
  ∃ (D : J ⥤ LogFam S) (x : DMap D F s) (x' : DMap D F' s'), x.IsBC ∧ x'.IsBC ∧
    (∀ j, (x.app j).hom ≫ (f.app j).hom = (x'.app j).hom ≫ (f'.app j).hom) ∧
    letI := drScalar D α
    Columns (x.spec v) (x'.spec v') L

variable {f : DMap F F₀ r} {f' : DMap F' F₀ r'}
variable {v : I → hcell F A i} {v' : I' → hcell F' A i}

section

variable {S U : LogSch} {R R' : Type} [CommRing R] [CommRing R'] [Fintype I]
variable {s : S ⟶ T} {s' : S ⟶ T'} {α : R →+* S.X.𝒪.Sections}

lemma transition_exists (hf : f.IsBC) (hf' : f'.IsBC)
    (hv : IsFrame v) (v' : I' → hcell F' A i)
    (hs : s.IsStrict) (eq : s ≫ r = s' ≫ r') (ha : ExactSec S α) :
    ∃ L, Transition f f' v v' s s' α L := by
  let x := dCart F hs
  let x' := hf'.lift (f.comp x) s' eq.symm
  have hx : x.IsBC := dCart_isBC F hs
  obtain ⟨L, hL⟩ := hv.exists_columns ha hx (x'.spec v')
  exact ⟨L, _, x, x', hx, hf'.lifted (hf.comp hx) eq.symm,
    fun j => (hf'.lift_hom (f.comp x) _ eq.symm j).symm, hL⟩

lemma Transition.map {L} (h : Transition f f' v v' s s' α L)
    {β : R' →+* U.X.𝒪.Sections} (σ : R →+* R') {w : U ⟶ S}
    (hw : w.IsStrict) (e : ∀ r, w.mapSec (α r) = β (σ r)) :
    Transition f f' v v' (w ≫ s) (w ≫ s') β (L.map σ) := by
  obtain ⟨D, x, x', hx, hx', sq, hL⟩ := h
  let g := dCart D hw
  have hg : g.IsBC := dCart_isBC ..
  refine ⟨_, x.comp g, x'.comp g, hx.comp hg, hx'.comp hg, fun j => ?_, ?_⟩
  · change ((g.app j).hom ≫ (x.app j).hom) ≫ _ = ((g.app j).hom ≫ (x'.app j).hom) ≫ _
    rw [Category.assoc, sq, Category.assoc]
  · let := drScalar D α
    let := drScalar (D ⋙ baseChangeFunctor hw) β
    exact hL.map σ (g.hcell A i) (g.hcell_smul σ e A i)
      (x.spec_naturality (x.comp g) g (fun _ => rfl) v)
      (x'.spec_naturality (x'.comp g) g (fun _ => rfl) v')

end

namespace Pass

variable {p : ℕ} [Fact p.Prime] {a b : Base} {u : a ⟶ b}
variable {s : a.S ⟶ T} {t : b.S ⟶ T} {s' : a.S ⟶ T'} {t' : b.S ⟶ T'}

lemma rel_eq (g : Pass p u s t) (g' : Pass p u s' t')
    (hf : f.IsBC)
    {D : J ⥤ LogFam a.S} {E : J ⥤ LogFam b.S}
    (X : Model a D) (Y : Model b E)
    {x : DMap D F s} {x' : DMap D F' s'} {y : DMap E F t} {y' : DMap E F' t'}
    (hy : y.IsBC) (hy' : y'.IsBC)
    (ex : ∀ j, (x.app j).hom ≫ (f.app j).hom = (x'.app j).hom ≫ (f'.app j).hom)
    (ey : ∀ j, (y.app j).hom ≫ (f.app j).hom = (y'.app j).hom ≫ (f'.app j).hom) :
    g.rel X Y x hy = g'.rel X Y x' hy' := by
  refine Model.Map.ext_bc (hf.comp hy) rfl (fun j => ?_)
  unfold rel
  rw [show ((f.comp y).app j).hom = (y.app j).hom ≫ (f.app j).hom from rfl,
    Model.relFrob_app_assoc X Y _ _ _ hy, ey,
    Model.relFrob_app_assoc X Y _ _ _ hy', ex]

lemma transition [Fintype I] [Fintype I']
    (g : Pass p u s t) (g' : Pass p u s' t') (o : Op)
    (h : HasCoord F) (h' : HasCoord F')
    (hv : IsFrame v) (hv' : IsFrame v') (hf : f.IsBC)
    {L : Matrix I I' a.B.A} {R : Matrix I' I b.B.A}
    (hL : Transition f f' v v' s s' a.sec L)
    (hR : Transition f' f v' v t' t b.sec R) :
    g.matrix o h hv = L * g'.matrix o h' hv' * R.map u.scal.ring := by
  obtain ⟨D, x, x', hx, hx', ex, Lx⟩ := hL
  obtain ⟨E, y', y, hy', hy, ey, Ry⟩ := hR
  let X := Model.standard _ _ (h.bc hx)
  let Y := Model.standard _ _ (h.bc hy)
  let := drScalar D a.sec
  let := drScalar E b.sec
  have eq := g.rel_eq g' hf X Y hy hy' ex (fun j => (ey j).symm)
  refine (g.spec o h hv X Y x hy).unique
    ((Lx.trans (g'.spec o h' hv' X Y x' hy')).trans ?_)
    (hv.linearIndependent g.exact hx)
  rw [← eq]
  exact Ry.map u.scal.ring (o.pull (g.rel X Y x hy) (h.bc hy) A i)
    (fun _ _ => o.pull_smul ..) (fun _ => rfl) (fun _ => rfl)

end Pass

end Deep.Crys
end OAI.NumberTheory.Transcendence
