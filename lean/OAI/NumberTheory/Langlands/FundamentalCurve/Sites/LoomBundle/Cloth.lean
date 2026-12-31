module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Pre.Recipe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffClassification

/-!
# Associated sections; base connectedness and rank
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle

open CategoryTheory

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}


open Pre

universe u

variable {G M : Type} [Group G] [TopologicalSpace G] [TopologicalSpace M]

def cloth (T : TransLaw D G) (a : ActOn G M) : Pre D where
  obj X := C(X.base.space, M)
  res := T.twist a
  res_id _ := by ext; simp
  res_comp _ _ _ := by ext; simp

def bare (D : Display k) (M : Type) [TopologicalSpace M] : Pre D where
  obj X := C(X.base.space, M)
  res f s := s.comp (locMap f)
  res_id _ := by ext; simp
  res_comp _ _ _ := by ext; simp

def Pre.up (F : Pre.{u} D) : Pre D where
  obj X := ULift.{1} (F.obj X)
  res f s := ⟨F.res f s.down⟩
  res_id _ := ULift.ext _ _ (F.res_id _)
  res_comp _ _ _ := ULift.ext _ _ (F.res_comp ..)

theorem Pre.up_sheafy (F : Pre D) : F.up.Sheafy ↔ F.Sheafy :=
  ⟨fun h => transport h (fun _ => ULift.up) (fun _ _ => rfl)
      (fun _ => Equiv.ulift.symm.bijective),
   fun h => transport h (fun _ => ULift.down) (fun _ _ => rfl)
      (fun _ => Equiv.ulift.bijective)⟩

/-- Discrete (ℕ) functions are constant. -/
def MonoColor (D : Display k) : Prop :=
  ∀ (r : ∀ X : D.Test, C(X.base.space, ℕ)),
  (∀ {X Y : D.Test} (f : X ⟶ Y) x, r Y (locMap f x) = r X x) →
    ∃ n, ∀ X x, r X x = n


theorem monoColor {T : TransLaw D G} (u : Universal T) : MonoColor D :=
  fun _ hr => (u.constant _ hr).exists

variable [IsSite D]

theorem cloth_sheafy [IsTopologicalGroup G] (T : TransLaw D G) (a : ActOn G M) :
    (cloth T a).Sheafy :=
  Pre.up_sheafy _ |>.mp (T.isSheaf_assoc a)

theorem bare_sheafy : (bare D M).Sheafy :=
  cloth_sheafy (.trivial D Unit) (.trivial Unit M)

theorem rank_constant (c : MonoColor D) (P : D.Test → ℕ → Prop)
    (pull : ∀ {X Y : D.Test} (_ : X ⟶ Y) n, P Y n → P X n)
    (uniq : ∀ X n m, P X n → P X m → (x : X.base.space) → n = m)
    (loc : ∀ X, Locally X (fun Y _ => ∃ n, P Y n)) :
    ∃ n, ∀ X, Locally X (fun Y _ => P Y n) := by
  let p (X) : (bare D ℕ).Patch X := {
    at_ {Y} _ s := ∃ n, P Y n ∧ s = ContinuousMap.const _ n
    stable := by
      rintro _ _ _ _ ⟨n,h,rfl⟩ g
      exact ⟨_, pull g _ h, rfl⟩
    unique := by
      rintro _ _ _ _ ⟨_,h,rfl⟩ ⟨_,h',rfl⟩
      exact ContinuousMap.ext (uniq _ _ _ h h')
    covers := (loc X).mono fun _ _ ⟨n,h⟩ => ⟨_, n,h,rfl⟩
  }
  choose r fit un using fun X => bare_sheafy.patch (p X)
  change ∀ X : D.Test, C(X.base.space,ℕ) at r
  obtain ⟨n,hn⟩ := c r (by
    intro X Y f x
    have e : (bare D ℕ).res f (r Y) = r X := by
      apply un
      intro Z g s h
      erw [← Pre.res_comp]
      exact fit _ _ _ h
    change (r Y).comp (locMap f) = _ at e
    exact DFunLike.congr_fun e x)
  refine ⟨n, fun X => (loc X).bind ?_⟩
  rintro Y f ⟨m,h⟩
  rcases isEmpty_or_nonempty Y.base.space with hy|⟨⟨y⟩⟩
  · have := PrimeSpectrum.isEmpty_iff_subsingleton.mp hy
    exact Locally.of_empty
  have e : (r X).comp (locMap f) = ContinuousMap.const _ m :=
    fit X f _ ⟨m,h,rfl⟩
  have := (hn X (locMap f y)).symm.trans (DFunLike.congr_fun e y)
  change n = m at this
  subst m
  exact Locally.all fun _ g => pull g _ h


namespace Pre

universe v


variable {F : Pre.{u} D} {G : Pre.{v} D}

/-- Isomorphism over a test. -/
@[ext] structure IsoUnder (F : Pre.{u} D) (G : Pre.{v} D) (X : D.Test) where
  run {Y : D.Test} (f : Y ⟶ X) : F.obj Y ≃ G.obj Y
  natural {Y Z : D.Test} (g : Z ⟶ Y) (f : Y ⟶ X) s :
    G.res g (run f s) = run (g ≫ f) (F.res g s)

def IsoUnder.symm (e : F.IsoUnder G X) : G.IsoUnder F X where
  run f := (e.run f).symm
  natural g f t := by
    apply (e.run _).injective
    rw [← e.natural, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

def IsoUnder.op (e : F.IsoUnder G X) : Op (.id D) F G X where
  run f := e.run f
  natural := e.natural

def isoPre (F : Pre.{u} D) (G : Pre.{v} D) : Pre D where
  obj := IsoUnder F G
  res f e := { run g := e.run (g ≫ f)
               natural := by intro _ _ _ _ _; rw [e.natural,Category.assoc] }
  res_id _ := IsoUnder.ext (by simp)
  res_comp _ _ _ := IsoUnder.ext (by simp)


omit [IsSite D] in
private theorem opLeft (p : Op (.id D) F G X) (q : Op (.id D) G F X)
    (hF : F.Sheafy)
    (loc : Locally X (fun _ f => ∀ s, q.run f (p.run f s) = s))
    (f : Y ⟶ X) (s) :
    q.run f (p.run f s) = s :=
  hF.ext ((loc.pull f).mono fun _ g h => by erw [q.natural, p.natural]; exact h _)

theorem iso_sheafy (hF : F.Sheafy) (hG : G.Sheafy) : (isoPre F G).Sheafy := by
  refine inside (box_sheafy (.id D) F hG) (box_sheafy (.id D) G hF)
    (fun _ e => IsoUnder.op e) (fun _ e => (IsoUnder.symm e).op)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_
  · intro X s t he _
    apply IsoUnder.ext
    funext Y f
    exact Equiv.ext fun x => congrArg (fun p : Op (.id D) F G X => Op.run (X := Y) p f x) he
  intro X p q loc
  have loc' : Locally X (fun Y f =>
      (∀ s, Op.run q f (Op.run p f s) = s) ∧ (∀ t, Op.run p f (Op.run q f t) = t)) := by
    refine loc.mono ?_
    rintro Y f ⟨e, hp,hq⟩
    have hp' : Op.run p (𝟙 _ ≫ f) = ↑(IsoUnder.run e (𝟙 _)) :=
      congrArg (fun p => Op.run p (𝟙 _)) hp
    have hq' : Op.run q (𝟙 _ ≫ f) = ↑(IsoUnder.run e (𝟙 _)).symm :=
      congrArg (fun q => Op.run q (𝟙 _)) hq
    erw [Category.id_comp] at hp' hq'
    rw [hp',hq']
    exact ⟨(IsoUnder.run e (𝟙 _)).left_inv, (IsoUnder.run e (𝟙 _)).right_inv⟩
  let e : F.IsoUnder G X := {
    run f := ⟨Op.run p f, Op.run q f,
      opLeft p q hF (loc'.mono fun _ _ h => h.1) f,
      opLeft q p hG (loc'.mono fun _ _ h => h.2) f⟩
    natural := Op.natural p
  }
  exact ⟨e,rfl,rfl⟩

end Pre
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle
