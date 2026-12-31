module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tender
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style

/-!
# Reactor compatibility upon changing scope

For the near geometry. Under a scope alias preserving the physical embeddings,
with both scopes split, the tender itself doesn't change. Proof: copy poses;
the splitter field may be larger than needed, but we check that physical
computations (especially trajectories) can't see that difference.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open FieldSetup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

namespace Reactor

/-- Equivalence needed here. -/
structure ScopeRelay {p : Nat.Primes} (l l' : S.Scope p) : Prop where
  perm : l.perm = l'.perm
  agree : ∀ (e : S.Emb) x, l.τ (e x) = l'.τ (e x)

namespace ScopeRelay

open ArithmeticGeometry.Langlands

section copy
variable {p : Nat.Primes} {l l' : S.Scope p} (h : ScopeRelay l l')

lemma symm (h : ScopeRelay l l') : ScopeRelay l' l :=
  ⟨h.perm.symm, fun e x => (h.agree e x).symm⟩

/-! ### Trajectory computations on plates -/

def plate (_ : ScopeRelay l l') {a : S.QuakeShape} {s : Bool}
    (X : l.Plate a s) : l'.Plate a s :=
  ⟨X.h, X.z, X.vertex, X.aux⟩

lemma shiftCompatible (l' : S.Scope p)
    (h₁ : ∃ f, l.Compatible f) : ∃ f, l'.Compatible f := by
  let : Algebra S.E (QpBar p) := l.τ.toRingHom.toAlgebra
  obtain ⟨f, hf⟩ := h₁
  let σ := l'.τ.restrictNormal S.E
  refine ⟨f.comp σ.toRingHom, ?_⟩
  intro x
  have he : l.τ (σ x) = l'.τ x := l'.τ.restrictNormal_commutes S.E x
  change CpUnram.theta p (f (σ x)) = _
  rw [hf, he]

include h in
lemma frame : l.Bf = l'.Bf := by
  unfold Scope.Bf
  by_cases hf : ∃ f, l.Compatible f
  · have hf' := shiftCompatible l' hf
    have eq : Matrix.GeneralLinearGroup.map hf.choose S.B =
        Matrix.GeneralLinearGroup.map hf'.choose S.B := by
      apply Units.ext
      ext i j
      change hf.choose (S.B.val i j) = hf'.choose (S.B.val i j)
      rw [S.B_apply]
      split
      · apply (CpUnram.theta p).injective
        exact (hf.choose_spec _).trans ((congrArg _ (h.agree _ _)).trans (hf'.choose_spec _).symm)
      · rw [map_zero, map_zero]
    rw [dite_eq_left hf, dite_eq_left hf', eq]
  · have hf' : ¬ ∃ f, l'.Compatible f := mt (shiftCompatible l) hf
    rw [dite_eq_right hf, dite_eq_right hf']

include h in
lemma combination : l.combine = l'.combine := by
  unfold Scope.combine
  rw [h.frame]

open Scope Plate in
lemma trajectory {a : S.QuakeShape} {s : Bool} (X : l.Plate a s) (d : S.Dial) :
    (h.plate X).traj d = X.traj d := by
  funext b
  cases b with
  | none =>
    change (h.plate X).main d = X.main d
    unfold main mainM mainAt
    rw [h.combination]
    rfl
  | some => rfl

/-! ### Copying geometric data -/

def quake (_ : ScopeRelay l l') (q : l.Quake) : l'.Quake := ⟨q.shape, q.tag⟩

lemma tags (q : l.Quake) (s : Bool) :
    q.tags s = (h.quake q).tags s := by
  unfold Scope.Quake.tags
  rw [h.perm]
  rfl

variable {q : l.Quake} {s : Bool}

section
-- Generic so projection comparisons don't need to compare concrete tags.
variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {D D' : Tags P A R}

def copyTags (e : D = D') (x : D.String) : D'.String where
  lat := x.lat
  aux := x.aux
  start := by subst D'; exact x.start
  leg := by subst D'; exact x.leg
  auxMod := by subst D'; exact x.auxMod

lemma copyLat (e : D = D') (x : D.String) : (copyTags e x).lat = x.lat := rfl

lemma copyAux (e : D = D') (x : D.String) : (copyTags e x).aux = x.aux := rfl

end

def string (x : q.String s) : (h.quake q).String s :=
  copyTags (h.tags q s) x

lemma lat (x : q.String s) : (h.string x).lat = x.lat :=
  copyLat (h.tags q s) x

lemma aux (x : q.String s) : (h.string x).aux = x.aux :=
  copyAux (h.tags q s) x

lemma bounded (x : q.String s) (n) :
    (h.string x).Bounded n = x.Bounded n := by
  unfold Tags.String.Bounded
  rw [h.lat]
  rfl

lemma compat (x : q.String false) (y : q.String true) :
    (h.quake q).Compat (h.string x) (h.string y) = q.Compat x y := by
  unfold Scope.Quake.Compat
  rw [h.lat, h.lat, h.aux, h.aux]
  rfl

def site (x : q.Site s) : (h.quake q).Site s := ⟨h.string x.string, x.label⟩

lemma traj (x : q.Site s) :
    (h.site x).traj = x.traj := by
  funext d
  exact h.trajectory (q.plate x.base x.string) d

def pair (x : q.Pair) : (h.quake q).Pair :=
  ⟨fun s => h.string (x.string s), x.label, (h.compat _ _).mpr x.compat⟩

variable {y : ℕ → S.QuakeShape} {v : Venue l y} {Z : Finset ℕ}

def venue (_ : ScopeRelay l l') (v : Venue l y) : Venue l' y := ⟨v.tag⟩

def pose (P : v.Pose Z) : (h.venue v).Pose Z :=
  ⟨fun s => h.pair (P.pair s), P.offset⟩

lemma tier {P : v.Pose Z} {n} (hP : P.Tier n) : (h.pose P).Tier n :=
  fun z => ⟨(hP z).label, fun s => (h.bounded _ _).mpr ((hP z).bound s)⟩

def terrain (t : Terrain l y) : Terrain l' y :=
  ⟨t.colors, t.side, h.venue t.venue⟩

lemma allows {t : Terrain l y} {w n} {P : t.venue.Pose Z} (hP : t.Allows w n P) :
    (h.terrain t).Allows w n (h.pose P) :=
  ⟨h.tier hP.1, hP.2⟩

/-! ### Copying physical data -/

lemma siteSongs (x : q.Site s) : (h.site x).songs = x.songs := by
  unfold Scope.Quake.Site.songs
  rw [h.traj x]

lemma songs (P : v.Pose Z) : (h.pose P).songs = P.songs := by
  funext schedule b hb
  exact congrFun (h.siteSongs (P.site schedule b hb)) _

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  (D : Vox R p C)

lemma signal (P : v.Pose Z) (x m r schedule) :
    D.signalCut x m r schedule (h.pose P) = D.signalCut x m r schedule P := by
  unfold Vox.signalCut
  rw [h.songs]

lemma panel (P : v.Pose Z) (x m r schedule) :
    D.panelCut x m r schedule (h.pose P) = D.panelCut x m r schedule P := by
  unfold Vox.panelCut
  rw [h.signal]

end copy

/-! ### Tender compatibility -/

variable {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}]
  {o : Outpost B} {l l' : S.Scope o.p} {y : ℕ → S.QuakeShape}
  (h : ScopeRelay l l')

lemma rects (t : Terrain l y) (w n) :
    Terrain.rects o t w n ⊆ Terrain.rects o (h.terrain t) w n := by
  rintro _ ⟨P, hP, rfl⟩
  exact ⟨h.pose P, h.allows hP, congrFun (h.panel o.vox P _ _ _ t.sched) w⟩

lemma tender (t : Terrain l y) (w) :
    Terrain.tender o t w = Terrain.tender o (h.terrain t) w := by
  have eq : Terrain.rects o t w = Terrain.rects o (h.terrain t) w := funext fun n =>
    (h.rects t w n).antisymm (h.symm.rects _ w n)
  unfold Terrain.tender
  rw [eq]
  rfl

end ScopeRelay

end Reactor

open Reactor in
/-- Compatible tender after changing scope in the split near case. -/
public theorem Twilight.Style.compatible {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}]
    {o : Outpost B} {l l' : S.Scope o.p} (s : Twilight.Style S)
    (x : Supply.Col → S.clock.Color) (h : l.theta = 1) (h' : l'.theta = 1)
    (agree : ∀ (e : S.Emb) x, l.τ (e x) = l'.τ (e x)) (w) :
    Terrain.tender o (s.near l x) w = Terrain.tender o (s.near l' x) w :=
  have rel : ScopeRelay l l' := ⟨by unfold Scope.perm; rw [h, h'], agree⟩
  rel.tender _ w

end OAI.NumberTheory.Langlands.LatticeModifications
