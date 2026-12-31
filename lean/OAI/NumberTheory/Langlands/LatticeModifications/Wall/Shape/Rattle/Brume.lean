module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RattleRoofBeacon

/-!
# Perturbed cylindrical presentations

A chart over model × tag errors. Joins pointwise for actual tags.
Will prove it supports unique transport by Pitch.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {m : ℕ}

/-- A chart over the perturbed model. -/
structure Brume (r : S.Rattle) (A : Ordnance S)
    (M : Model (Layer.plain S m) A.T) where
  U : Space R.k
  site : U ⟶ M.space ×ₛ S.inputs
  y : U ⟶ r.dst.atlas ⊤

namespace Brume

variable {r : S.Rattle} {A : Ordnance S}
  (M : Model (Layer.plain S m) A.T)
  {F : R.Alg}

abbrev total := M.space ×ₛ S.inputs

def tag : total M ⟶ S.inputs where
  app z := A.T.adjust A.N (M.flexBase.app z.1) z.2
  naturality f z := by erw [A.T.map_adjust, ← M.flexBase.naturality]; rfl

/-- Reordered tags. -/
def tag' (r : S.Rattle) : total M ⟶ r.dst.inputs where
  app z := (tag M).app z ∘ r.perm.symm
  naturality f z := by rw [(tag M).naturality]; rfl

lemma tag_matches (z : total M F) : r.Matches ((tag M).app z) ((tag' M r).app z) :=
  fun i => (congrArg ((tag M).app z) (r.perm.symm_apply_apply i)).symm

variable {M} (c : r.Brume A M)

def t : c.U ⟶ R.line := c.site ≫ prod.fst .. ≫ M.flexBase

def x : c.U ⟶ S.atlas m := c.site ≫ prod.fst .. ≫ M.map ≫ prod.snd ..

def q : c.U ⟶ S.inputs := c.site ≫ tag M

def q' : c.U ⟶ r.dst.inputs := c.site ≫ tag' M r

def showAt (l : ℕ∞) : c.U ⟶ r.dst.atlas l := c.y ≫ r.dst.forget le_top

lemma showAt_lower {k l} (i : k ≤ l) (u : c.U F) :
    (r.dst.forget i).app ((c.showAt l).app u) = (c.showAt k).app u :=
  r.dst.forget_forget ..

structure Opened : Prop where
  affine : IsAffine c.U
  blows : Blows c.site
  joins {F : _} (u : c.U F) :
    r.Joins (c.q.app u) (c.x.app u) ((c.showAt m).app u)
  spaced {F : _} (u : c.U F) :
    IsRegular (show R.Coord F from c.t.app u) → r.Spaced (c.q.app u)

/-- Cover near specialization, universally all tag errors. -/
def Floods : Prop :=
  ∀ ⦃F : _⦄ (z : total M F) (p : PrimeSpectrum F), M.param.val z.1 ∈ p.asIdeal →
    Near p fun f => ∃ u, c.site.app u = (total M).map f z

variable (d : r.Brume A M) (s : M.FlexLift A.N)

/-- Actor arrow between two presentations. -/
def Link (u : c.U F) (v : d.U F) (a : S.Actor m F) : Prop :=
  ∃ h, (s.lift (c.site.app u).1 (c.site.app u).2 a h,
    (c.site.app u).2) = d.site.app v

variable {c d s} {u : c.U F} {v : d.U F} {a : S.Actor m F}

lemma Link.acts (l : c.Link d s u v a) :
    Haul (c.q.app u) (c.x.app u) (d.x.app v) a ∧
      c.t.app u = d.t.app v ∧ c.q.app u = d.q.app v := by
  obtain ⟨h,eq⟩ := l
  have over := s.over _ _ a h
  rw [show s.lift .. = (d.site.app v).1 from congrArg Prod.fst eq] at over
  have ht := congrArg Prod.fst over.symm
  have he := congrArg Prod.snd eq
  exact ⟨⟨h,congrArg Prod.snd over.symm⟩,ht,
    congrArg₂ (A.T.adjust A.N) ht he⟩

lemma Link.solve_regular (l : c.Link d s u v a)
    (hc : c.Opened) (hd : d.Opened) (reg : IsRegular (show R.Coord F from c.t.app u))
    {k : ℕ∞} (i : k+1+2 ≤ m) :
    ∃ b, r.Pitch (c.q'.app u) (Actor.lower (le_self_add.trans i) a)
      ((c.showAt (k+1)).app u) ((d.showAt (k+1)).app v) b := by
  have jd := hd.joins v
  rw [← l.acts.2.2] at jd
  have mt : r.Matches (c.q.app u) (c.q'.app u) := tag_matches M (c.site.app u)
  obtain ⟨_,hf,hv,hw⟩ := exists_rivets l.acts.1.fits mt (hc.spaced u reg)
    i (hc.joins u) jd l.acts.1.act
  rw [showAt_lower,showAt_lower] at hw
  exact ⟨_,_,hv,⟨hf,hw⟩,rfl⟩

variable (c) {n : ℕ} {M' : Model (Layer.plain S n) A.T}
  (f : M.space ⟶ M'.space)

def split : total M ⟶ total M' := prod.lift (prod.fst .. ≫ f) (prod.snd ..)

def slide : r.Brume A M' where
  U := c.U
  site := c.site ≫ split f
  y := c.y

lemma Opened.slide {c : r.Brume A M} (hc : c.Opened) (hf : Blows f)
    (i : (n : ℕ∞) ≤ m)
    (eq : ∀ ⦃F : _⦄ (z : M.space F),
      M'.map.app (f.app z) =
        ((M.map.app z).1,(S.forget i).app (M.map.app z).2)) :
    (c.slide f).Opened := by
  have et {F} (u : (c.slide f).U F) : (c.slide f).t.app u = c.t.app u :=
    congrArg Prod.fst (eq _)
  have qe {F} (u : (c.slide f).U F) : (c.slide f).q.app u = c.q.app u :=
    congrArg₂ (A.T.adjust A.N) (et u) rfl
  have sq : IsPullback prod.fst (split f) f prod.fst := by
    refine IsPullback.of_bot ?_ rfl (prod.isPullback ..)
    exact prod.isPullback ..
  refine ⟨hc.affine,hc.blows.comp (hf.base sq), ?_,?_⟩
  · intro F u
    have j := (hc.joins u).forget i
    have ex : (c.slide f).x.app u = (S.forget i).app (c.x.app u) :=
      congrArg Prod.snd (eq _)
    rw [qe,ex]
    erw [showAt_lower] at j
    exact j
  · intro F u; rw [et,qe]; exact hc.spaced u

end Brume
end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
