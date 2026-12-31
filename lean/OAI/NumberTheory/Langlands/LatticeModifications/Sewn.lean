module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Rise.Pal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Darning.Needle
public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSignet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Measurement
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot

/-!
# The two needles in a crossing

Low-level geometry criterion over one rig.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Darning

open AG _root_.CategoryTheory

variable {R : Roster} {S S' : Shape R} {O : Layer S} {X : Farm O}
    {n m : ℕ} {H : (S'.Panel → ℝ) → EPicR X.special.gd}

def lower (a : Darning X S' n) (h : m ≤ n) : Darning X S' m :=
  have h' : (m : ℕ∞) ≤ n := by exact_mod_cast h
  { a with
    tgt := a.tgt ≫ S'.forget h'
    gd := a.gd.trans (S'.forgetMap h')
    right := a.right ≫ S'.forget h' }

lemma Valid.lower {a : Darning X S' n} (ha : a.Valid H) (h : m ≤ n) (pos : 1 ≤ m) :
    (a.lower h).Valid H where
  level := by exact_mod_cast pos
  surj := ha.surj
  horizon w := by
    change EPicR.pull (X.special.gd.restrictMap a.src) _ = EPicR.pull (a.gd.trans _) _
    rw [ha.horizon, EPicR.pull_comp, pull_forget]
  charted := ha.charted
  lift x p he := by
    obtain ⟨q,hq,eq⟩ := ha.lift x p he
    exact ⟨q,hq,congrArg (S'.forget _).app eq⟩

lemma Through.lower {a : Darning X S' n} {A : R.Alg} {x : X.space A} {y}
    (hx : a.Through x y) (h : m ≤ n) :
    (a.lower h).Through x y := by
  obtain ⟨p,hp,eq⟩ := hx
  exact ⟨p,hp,(congrArg (S'.forget _).app eq).trans (S'.forget_forget ..)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Darning

namespace OAI.NumberTheory.Langlands.LatticeModifications.Diadem

open Wall AG

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {I : Type} [Fintype I] [DecidableEq I] {g : Rise l I} (D : Diadem g)

/-- All readings can be made through the special roof's total-space chart,
with the requested framing length on the other side. -/
def Sewn (X : D.Rig) (s : I → Bool) (n : ℕ)
    (H : ((g.shape s).Panel → ℝ) → EPicR X.farm.special.gd) : Prop :=
  ∃ a : Darning X.farm (g.shape s) n, a.Valid H ∧
    ∀ z, D.Fits z → ∀ x : g.Sites z, ∀ y : (g.scene g.base z).Framed,
      y.strings = Rise.strings g.base x →
      ∀ d t, X.M.Arrived X.r D.stamp.t y.pilot d t →
      ∃ y' : (g.scene s z).Framed, y'.strings = Rise.strings s x ∧
        a.Through t y'.pilot.data

variable {D} {X : D.Rig} {s : I → Bool} {n : ℕ}

lemma sewn_base (X : D.Rig) (hn : 1 ≤ n) (h : n ≤ X.O.level) :
    D.Sewn X g.base n X.farm.hrz := by
  have high : (n : ℕ∞) ≤ X.O.level := by exact_mod_cast h
  refine ⟨.plain X.M high, Darning.valid_plain _ _ (by exact_mod_cast hn) X.nice.charted, ?_⟩
  intro z _ x y hy d t ht
  exact ⟨y,hy,Darning.through_plain _ _ _ _ ht.data⟩

lemma Sewn.pull [ChartedAPI l.ground.k]
    {H} (h : D.Sewn X s n H) {Y : D.Rig} (f : X.Arrow Y) :
    D.Sewn Y s n (fun u => EPicR.pull f.special.gdMap (H u)) := by
  obtain ⟨a,ha,hb⟩ := h
  refine ⟨_, ha.pre f.map (fun ch => Y.nice.charted.pb ch X.nice.charted _ _), ?_⟩
  intro z hz x y hy d t ht
  obtain ⟨v,hv,hv'⟩ := hb z hz x y hy d (f.map.map.app t)
    (by simpa only [f.unit,PNat.one_coe,pow_one] using ht.mono f.map f.reads)
  exact ⟨v,hv,hv'.pre f.map t⟩

private def repeatOrders (g : Rise l I) : Rise l I where
  y i :=
    { g.y i with
      order := fun _ => (g.y i).order false
      nodup := fun _ => (g.y i).nodup false
      mem := fun _ => (g.y i).mem false }
  neutral i _ := g.neutral i false

lemma sewn_ordinary (ho : g.Ordinary) (X : D.Rig)
    (hn : 1 ≤ n) (h : n ≤ X.O.level) (s) :
    D.Sewn X s n (fun w => X.farm.hrz (g.width g.base ((g.width s).symm w))) := by
  obtain ⟨g,rfl⟩ : ∃ b, g = repeatOrders b := by
    refine ⟨g,Rise.ext ?_⟩
    funext i
    refine FieldSetup.QuakeShape.ext ?_ rfl
    funext d
    cases d
    · rfl
    · exact (ho i).symm
  let u := repeatOrders g
  obtain ⟨a,ha,hb⟩ := sewn_base X hn h
  refine ⟨a,?_,?_⟩
  · change a.Valid (fun w => X.farm.hrz (u.width u.base ((u.width u.base).symm w)))
    simpa only [LinearEquiv.apply_symm_apply]
  · intro z hz x y hy d t ht
    obtain ⟨v,hv,hv'⟩ := hb z hz x y hy d t ht
    have e : Rise.strings u.base x = Rise.strings s x := by
      funext i
      change (x i).string false = (x i).string (s i)
      cases s i
      · rfl
      · exact Tags.String.ext
          (funext fun j => (x i).compat.2 _ _ (List.Perm.refl _))
          (funext (x i).compat.1)
    exact ⟨v,hv.trans e,hv'⟩

lemma Sewn.lower {H} (h : D.Sewn X s n H) {m : ℕ} (hm : m ≤ n) (pos : 1 ≤ m) :
    D.Sewn X s m H := by
  obtain ⟨a,ha,hb⟩ := h
  refine ⟨_, ha.lower hm pos, ?_⟩
  intro z hz x y hy d t ht
  obtain ⟨v,hv,hv'⟩ := hb z hz x y hy d t ht
  exact ⟨v,hv,hv'.lower hm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Diadem
