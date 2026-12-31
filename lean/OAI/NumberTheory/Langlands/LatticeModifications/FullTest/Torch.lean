module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Foiled

/-!
# All positive prescriptions upgrade from strict to loose
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

open PIT Supply Filter

variable {I : Type} {M : Machine I}

open Cube _root_.CategoryTheory

variable {s : Station I} {m : I → Marker} {p : Sheet M.N Idle}

/-! ### Making the padding -/

private lemma shares {t : Term I Idle} {r} (c : Sole s r t)
    (a : GlintL s m p) (b : Glint s m (t.sheet M * p)) :
    Shares s p.box (t.sheet M * p).box := by
  have k := b.relax.twinkle
  rw [c.left] at k
  exact ⟨_,_,a.twinkle,k⟩

lemma HasMass.term {x} {p : Sheet M.N Idle} (a : HasMass s m p.box x) (t : Term I Idle) :
    HasMass s m (t.sheet M * p).box x :=
  Tendsto.congr' (.of_forall fun i => by
    dsimp only
    rw [Sheet.mul_box,weight_mul]
    unfold Term.sheet Batch.text
    simp) a

namespace Stock

variable {S : Stock M}

theorem Bright.widen [FoilLaw] (a : S.Bright)
    (d : Bare.Dock S.s S.v.lamp) :
    S.BrightL := by
  intro m p g
  obtain ⟨t,c,h⟩ := straighten d.aboard.stock (fun _ : Unit => g)
  have b := (h ()).2
  exact (fit_text S d p t c.nonneg (shares c g b)).mpr (a b)

variable [Serre.Available.{0}] {n : ℕ} {X : Board M Idle n}

def StrictPositive (S : Stock M) (X : Board M Idle n) : Prop :=
  ∀ {m u r}, HasMass S.s m u.box r →
    (∀ i, Glint S.s m (u * X.obj i)) → S.reader.Exact (X.wl u)

lemma MarkedPositive.strict (p : S.MarkedPositive X) : S.StrictPositive X :=
  fun v g => p v (fun i => (g i).relax)

theorem StrictPositive.widen [FoilLaw] (p : S.StrictPositive X)
    (a : S.Bright) (d : Bare.Dock S.s S.v.lamp) : S.MarkedPositive X := by
  intro m u r v g
  obtain ⟨t,c,h⟩ := straighten d.aboard.stock g
  have k i := (h i).2
  have k' i := reassoc (k i)
  have b := S.reads_text (X.wl u) d t c.nonneg (fun i => shares c (g i) (k i))
  exact (b.mpr ((reads_assoc _ _ _ _).mp
    ⟨fun i => a (k' i),p (HasMass.term v t) k'⟩)).2

/-! ### Cast and all prescribed relations -/

lemma MarkedPositive.wl (p : S.MarkedPositive X) (a : S.BrightL)
    {q r} (h : BroadL M S.s r q) : S.MarkedPositive (X.wl q) := by
  intro m u _ v g
  have k i : GlintL S.s m (u * q * X.obj i) :=
    (g i).rib (Rib.assoc _ _ _) (add_assoc ..)
  exact ((reads_assoc S X u q).mp ⟨fun i => a (k i),p (mass_mulL v h) k⟩).2

/-- Minimum equipment we need to run a wider tester. -/
structure Torch (S : Stock M) : Prop where
  dock : Bare.Dock S.s S.v.lamp
  check : S.Check

lemma Torch.bright [FoilLaw] (a : S.Torch) : S.BrightL :=
  Bright.widen a.check.bright a.dock

lemma Torch.up [FoilLaw] (a : S.Torch) (p : S.StrictPositive X) : S.MarkedPositive X :=
  StrictPositive.widen p a.check.bright a.dock

theorem Cast.warm [FoilLaw] {c : Convoy M Idle n} (p : S.Cast c) (a : S.Torch) :
    S.MarkedPositive c.board :=
  a.up fun _ => a.check.cast p

private lemma flat (h : ∀ i, Limits.IsZero (S.reader.obj (X.obj i))) :
    S.reader.Exact X := by
  have e : (fun i => (⊤ : Sb (S.reader.obj (X.obj i)))) = (fun _ => ⊥) := by
    funext i
    have k : aid (S.reader.obj (X.obj i)) = 0 := (h i).eq_of_tgt _ _
    simpa using congrArg Mor.range k
  intro k
  unfold PIT.Reader.Clear
  dsimp only
  rw [e,demand]
  cases k
  · exact inf_le_left
  · rw [supply]
    exact inf_le_left.trans le_sup_left

lemma dusty [FoilLaw] {r} (a : S.Torch) (b : ∀ i, BroadL M S.s r (X.obj i))
    (h : ∀ i, rank M S.U (X.obj i).box = 0) :
    S.MarkedPositive X := by
  refine a.up fun v g => flat (fun i => a.check.dust (g i) ?_)
  have k := mass_mulL v (b i)
  rw [h,mul_zero] at k
  exact k

theorem Torch.tile [FoilLaw] (a : S.Torch) (t : S.bookL.Tile X) : S.MarkedPositive X := by
  induction t with
  | root r g =>
    rcases g with ⟨rfl,z⟩|⟨_,p,_,rfl⟩
    · exact dusty a (fun i => (boundL (r.cube.obj i)).toBroadL)
        (fun i => by rw [Subsingleton.elim i ⊥]; exact z)
    exact Cast.warm p a
  | wl _ k _ ih =>
    exact MarkedPositive.wl ih a.bright (boundL (S := S) ⟨_,k⟩).toBroadL

lemma Torch.strictTile [FoilLaw] (a : S.Torch) (t : S.book.Tile X) :
    S.MarkedPositive X :=
  a.tile (Inclusion.tile t)

end Stock

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
