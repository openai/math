module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Cloth
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheetAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Alignment
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Joint

/-!
# Finite covers as finite locally constant sheaves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle

open CategoryTheory

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}


open Pre

universe u v w

/-- A map of presheaves. -/
@[ext] structure Map (F : Pre.{u} D) (G : Pre.{v} D) where
  app (X : D.Test) : F.obj X → G.obj X
  natural {X Y : D.Test} (f : X ⟶ Y) s : G.res f (app _ s) = app _ (F.res f s)

def Map.Iso {F : Pre.{u} D} {G : Pre.{v} D} (a : Map F G) : Prop :=
  ∀ X, Function.Bijective (a.app X)

def Map.id (F : Pre D) : Map F F := ⟨fun _ s => s, fun _ _ => rfl⟩

def Map.comp {F : Pre.{u} D} {G : Pre.{v} D} {H : Pre.{w} D}
    (b : Map G H) (a : Map F G) : Map F H :=
  ⟨fun _ s => b.app _ (a.app _ s), fun _ _ => by rw [b.natural, a.natural]⟩

variable {S T U : Type} [TopologicalSpace S] [DiscreteTopology S]
  [TopologicalSpace T] [DiscreteTopology T] [TopologicalSpace U] [DiscreteTopology U]

def letters (P : Sheet D S) : Pre D :=
  cloth P ⟨fun p => p, fun _ => rfl, fun _ _ _ => rfl,
    continuous_of_discreteTopology⟩

theorem letters_sheafy [IsSite D] (P : Sheet D S) : (letters P).Sheafy :=
  cloth_sheafy _ _

variable {P : Sheet D S} {Q : Sheet D T} {R : Sheet D U}


theorem freeze [IsSite D] {M : Type} (a : X.base.space → M)
    (lc : IsLocallyConstant a) (x) :
    ∃ (Y : D.Test) (f : Y ⟶ X) (y : Y.base.space), locMap f y = x ∧
      ∀ z, a (locMap f z) = a x := by
  obtain ⟨Y,f,y,-,⟨_,h⟩,rfl⟩ := (locally_const lc).point x
  exact ⟨Y,f,y,rfl,fun z => (h z).trans (h y).symm⟩

def write (a : SheetMap P Q) : Map (letters P) (letters Q) where
  app X (s : C(_,S)) :=
    (⟨fun x => a.val X x (s x),
      (((a.locally X).prodMk (locallyDiscrete s.continuous)).comp
        (fun p => p.1 p.2)).continuous⟩ : C(_,T))
  natural f _ := ContinuousMap.ext fun _ => (a.natural f _ _).symm

theorem write_id (P : Sheet D S) : write (.id P) = Map.id (letters P) := rfl

theorem write_comp (b : SheetMap Q R) (a : SheetMap P Q) :
    write (b.comp a) = (write b).comp (write a) := rfl

theorem write_bijective [IsSite D] [Finite S] (P : Sheet D S) (Q : Sheet D T) :
    Function.Bijective (write (P := P) (Q := Q)) := by
  constructor
  · intro a b h
    apply SheetMap.ext
    funext X x s
    have e := congrArg (fun u =>
      (u.app X (ContinuousMap.const _ s) : C(_,T))) h
    exact DFunLike.congr_fun e x
  intro a
  let m (X : D.Test) : C(X.base.space,S) → C(X.base.space,T) := a.app X
  have eq {X Y : D.Test} (f : X ⟶ Y) (s : C(_,S)) (x) :
      m _ ((letters P).res f s) x =
        Q.trans f x (m Y s (locMap f x)) := by
    have e : m _ ((letters P).res f s) = (letters Q).res f (m Y s) :=
      (a.natural f _).symm
    rw [e]
    rfl
  have h (X : D.Test) (s : C(_,S)) (x) :
      m X (.const _ (s x)) x = m X s x := by
    obtain ⟨Y,f,y,rfl,d⟩ := freeze _ (locallyDiscrete s.continuous) x
    apply EquivLike.injective (Q.trans f y)
    rw [← eq, ← eq]
    have e : (letters P).res f (ContinuousMap.const _ (s (locMap f y))) =
        (letters P).res f s :=
      ContinuousMap.ext fun z => congrArg (P.trans f z) (d z).symm
    rw [e]
  let b : SheetMap P Q := {
    val X x s := m X (.const _ s) x
    locally _ := locallyDiscrete (continuous_pi fun _ => (m _ _).continuous)
    natural f x s := (h _ ((letters P).res f (ContinuousMap.const _ s)) x).trans (eq ..)
  }
  refine ⟨b,Map.ext ?_⟩
  funext X s
  exact ContinuousMap.ext (h X s)


variable {F : Pre.{u} D}

abbrev Orderings (S : Type) [TopologicalSpace S] (F : Pre D) : Pre D :=
  isoPre (bare D S) F

namespace Ordering

abbrev Here := fun (S : Type) [TopologicalSpace S] (F : Pre D) X => (Orderings S F).obj X

variable (p : Here S F X)

def run (f : Y ⟶ X) : C(Y.base.space,S) ≃ F.obj Y := p.run f

/-- Compare two orders. -/
def change (q : Here T F X) (f : Y ⟶ X) :
    C(Y.base.space,T) ≃ C(Y.base.space,S) :=
  (run q f).trans (run p f).symm

omit [DiscreteTopology S] [DiscreteTopology T] in
theorem change_res (q : Here T F X) (f : Y ⟶ X) (g : Z ⟶ Y) (s) :
    change p q (g ≫ f) (s.comp (locMap g)) =
      (change p q f s).comp (locMap g) := by
  apply (p.run (g ≫ f)).injective
  change _ = p.run _ ((bare D S).res g _)
  erw [← p.natural]
  change p.run _ ((p.run _).symm _) = F.res g (p.run _ ((p.run _).symm _))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (q.natural g f _).symm

def atPt (q : Here T F X) (x : X.base.space) (s) :=
  change p q (𝟙 X) (.const _ s) x


omit [DiscreteTopology S] in
theorem atPt_eq [IsSite D] (q : Here T F X) (f : Y ⟶ X) (s : C(_,T)) (y) :
    atPt p q (locMap f y) (s y) = change p q f s y := by
  obtain ⟨Z,g,z,rfl,d⟩ := freeze _ (locallyDiscrete s.continuous) y
  let u := ContinuousMap.const X.base.space (s (locMap g z))
  have h := change_res p q (𝟙 X) (g ≫ f) u
  rw [Category.comp_id, show u.comp (locMap (g ≫ f)) = s.comp (locMap g)
    from ContinuousMap.ext fun z => (d z).symm, change_res, locMap_comp] at h
  exact DFunLike.congr_fun h.symm z

omit [DiscreteTopology S] in
theorem left [IsSite D] (q : Here T F X) (x) (s) :
    atPt p q x (atPt q p x s) = s := by
  have h := atPt_eq p q (𝟙 X) (change q p (𝟙 X) (.const _ s)) x
  rw [locMap_id, ContinuousMap.id_apply] at h
  rw [show change q p (𝟙 X) = (change p q (𝟙 X)).symm from rfl,
    Equiv.apply_symm_apply] at h
  exact h

def equiv [IsSite D] (q : Here T F X) (x : X.base.space) : T ≃ S :=
  ⟨atPt p q x, atPt q p x, left q p x, left p q x⟩


def permuteMap (a : C(X.base.space,Shuffle S)) (s : C(X.base.space,S)) :
    C(X.base.space,S) :=
  ⟨fun x => a x (s x),
   (((locallyDiscrete a.continuous).prodMk (locallyDiscrete s.continuous)).comp
    (fun p => p.1 p.2)).continuous⟩

def permute (a : C(X.base.space,Shuffle S)) :
    C(X.base.space,S) ≃ C(X.base.space,S) :=
  ⟨permuteMap a, permuteMap a⁻¹,
   fun _ => ContinuousMap.ext fun _ => Shuffle.inv_apply_apply ..,
   fun _ => ContinuousMap.ext fun _ => Shuffle.apply_inv_apply ..⟩

/-- Change of order. -/
def act (a : C(X.base.space,Shuffle S)) : Here S F X where
  run f := (permute (a.comp (locMap f))).trans (run p f)
  natural g f s := by
    change F.res _ (p.run _ _) = p.run _ _
    erw [p.natural,locMap_comp]
    rfl

theorem regular [Finite S] [IsSite D] : Function.Bijective (act p) := by
  constructor
  · intro a b h
    refine ContinuousMap.ext fun x => Shuffle.ext fun s => ?_
    have he : permute (a.comp (locMap (𝟙 X))) (.const _ s) =
        permute (b.comp (locMap (𝟙 X))) (.const _ s) :=
      (run p _).injective (congrArg (fun q => run q (𝟙 X) (.const _ s)) h)
    rw [locMap_id] at he
    exact DFunLike.congr_fun he x
  intro q
  let c : C(X.base.space, Shuffle S) := ⟨fun x => .ofPerm (equiv p q x), by
    have lc : IsLocallyConstant (atPt p q) := locallyDiscrete (continuous_pi fun s =>
      (change p q (𝟙 X) (.const _ s)).continuous)
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open _).mpr fun x => ?_)
    obtain ⟨U,ho,hx,d⟩ := (IsLocallyConstant.iff_exists_open _).mp lc x
    exact ⟨U,ho,hx,fun y hy => Shuffle.ext (congrFun (d y hy))⟩⟩
  refine ⟨c,IsoUnder.ext ?_⟩
  funext Y f
  apply Equiv.ext
  intro s
  apply (run p f).symm.injective
  change (run p f).symm (run p f _) = change p q f s
  rw [Equiv.symm_apply_apply]
  exact ContinuousMap.ext (atPt_eq p q f s)

end Ordering


open _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle.Ordering

/-- Finite locally constant. -/
def FLC (F : Pre D) : Prop :=
  F.Sheafy ∧ ∀ X, Locally X (fun Y _ => ∃ n, Nonempty (Here (Fin n) F Y))

def SplitBy (S : Type) [TopologicalSpace S] (F : Pre D) : Prop :=
  F.Sheafy ∧ ∀ X, Locally X (fun Y _ => Nonempty (Here S F Y))

theorem uniform [IsSite D] (c : MonoColor D) (h : FLC F) :
    ∃ n, SplitBy (Fin n) F := by
  obtain ⟨n,hn⟩ := rank_constant c _ (by
    rintro _ _ f n ⟨p⟩
    exact ⟨(Orderings _ F).res f p⟩) (by
      rintro X n m ⟨p⟩ ⟨q⟩ x
      simpa using Fintype.card_congr (equiv q p x)) h.2
  exact ⟨n,h.1,hn⟩

def relabel (e : T ≃ S) : C(X.base.space,T) ≃ C(X.base.space,S) where
  toFun s := ⟨e ∘ s, continuous_of_discreteTopology.comp s.continuous⟩
  invFun s := ⟨e.symm ∘ s, continuous_of_discreteTopology.comp s.continuous⟩
  left_inv _ := ContinuousMap.ext fun _ => e.left_inv _
  right_inv _ := ContinuousMap.ext fun _ => e.right_inv _

def letters_order (P : Sheet D S) (e : T ≃ S) (X : D.Test) :
    Here T (letters P) X where
  run f := (relabel e).trans (permute (P.trans f))
  natural g f s := ContinuousMap.ext fun x => by
    change _ = P.trans (g ≫ f) x _
    rw [P.trans_comp]
    rfl

theorem letters_flc [Finite S] [IsSite D] (P : Sheet D S) : FLC (letters P) := by
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin S
  exact ⟨letters_sheafy P, fun _ => Locally.all fun Y _ =>
    ⟨n, ⟨letters_order P e.symm Y⟩⟩⟩

section
variable [IsSite D] [Finite S] {W : Pre.{1} D}

def orderingTorsor (h : SplitBy S W) : Torsor D (Shuffle S) where
  presheaf := (Orderings S W).psh
  isSheaf := iso_sheafy bare_sheafy h.1
  act := act
  act_one _ := IsoUnder.ext (by funext Y f; exact Equiv.ext fun _ => rfl)
  act_mul _ _ _ := IsoUnder.ext (by funext Y f; exact Equiv.ext fun _ => rfl)
  natural f p a := by
    apply IsoUnder.ext
    funext Z g
    change (permute (a.comp (locMap (g ≫ f)))).trans _ = _
    rw [locMap_comp]
    rfl
  regular p := regular p
  inhabit := h.2

theorem letter_iso (h : SplitBy S W) (p : (orderingTorsor h).Frame P) :
    ∃ a : Map (letters P) W, a.Iso := by
  let a (X : D.Test) : Here S W X := p.val X
  refine ⟨⟨fun X => run (a X) (𝟙 X), ?_⟩, fun X => (run _ _).bijective⟩
  intro X Y f s
  have e := (a Y).natural f (𝟙 Y) s
  rw [Category.comp_id, ← Category.id_comp f] at e
  have e' : (Orderings S W).res f (a Y) = act (a X) (P.trans f) := p.natural f
  have j (t) := congrArg (fun q => run q (𝟙 X) t) e'
  change ∀ t, (a Y).run (𝟙 _ ≫ f) t =
    run (a X) _ (permute ((P.trans f).comp (locMap (𝟙 X))) t) at j
  rw [locMap_id] at j
  rw [j, Category.id_comp] at e
  exact e

variable {G : Type} [Group G] [TopologicalSpace G] {L : TransLaw D G}

theorem letters_essSurj (u : Universal L) (h : FLC W) :
    ∃ (n : ℕ) (σ : Sheeting G (Fin n)) (a : Map (letters (L.push σ)) W), a.Iso := by
  obtain ⟨n,h⟩ := uniform (monoColor u) h
  obtain ⟨σ,⟨p⟩⟩ := u.versal (orderingTorsor h)
  exact ⟨n,σ,letter_iso h p⟩

end

theorem flc_up (h : FLC F) : FLC F.up := by
  refine ⟨(F.up_sheafy).mpr h.1, fun _ => (h.2 _).mono ?_⟩
  rintro Y _ ⟨n,⟨p⟩⟩
  refine ⟨n, ⟨⟨fun f => (p.run f).trans Equiv.ulift.symm,
    fun g f s => ULift.ext _ _ (p.natural g f s)⟩⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.LoomBundle
