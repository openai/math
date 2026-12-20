module

public import OAI.NumberTheory.RankCircuits.Virtual.Execute
public import OAI.NumberTheory.RankCircuits.Virtual.Logic

/-!
# Word profile of a physical seed
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
  {z w : Sig S L α}

namespace World

variable {F : Frame S} {U V : Set F.M} {s : Gates F} {f : Fence F}
  {x y : ℝ}

variable (W)

lemma tap_leaf {f : α → L} {q} (h : W.c.Holds q f) {a}
    (g : ∀ i, ‖f i‖ ≤ exp (-a)) : W.Tap (ofFun f) (rod q a) :=
  tap_held (Eventually.of_forall fun _ => ⟨h,g⟩)

lemma eval_leaf {f : α → L} (h : W.c.Holds (S.core x) f) : W.Eval x (ofFun f) :=
  let ⟨c,_,b⟩ := leaf_bound f
  let ⟨a,g⟩ := exp_bound c
  ⟨a,W.tap_leaf h (fun i => (b i).trans g)⟩

omit [Finite α] in
lemma selector (x) : ∃ r : α → α, W.c.Holds (S.core x) r ∧
    ∀ f : α → L, W.c.Holds (S.core x) f → f ∘ r = f := by
  let view (i) (f : {f : α → L // W.c.Holds (S.core x) f}) := f.1 i
  let r := (Function.invFun view) ∘ view
  have held : W.c.Holds (S.core x) view := fun _ _ h => funext fun f => f.2 h
  exact ⟨r,held.comp _,fun f hf => funext fun i => congrFun
    (Function.invFun_eq (f := view) (b := view i) ⟨_,rfl⟩) ⟨f,hf⟩⟩

def pick (x) := (W.selector x).choose

omit [Finite α] in
lemma holds_pick (x) : W.c.Holds (S.core x) (W.pick x) := (W.selector x).choose_spec.1

def picked (x) : (α → L) →ₐ[L] (W.yard x).Part :=
  ((IsScalarTower.toAlgHom L (α → L) (Sig S L α)).comp
    (AlgHom.pi fun i => Pi.evalAlgHom L (fun _ => L) (W.pick x i))).codRestrict
      (W.yard x).bounded (fun f => W.eval_leaf (f := f ∘ W.pick x) ((W.holds_pick x).comp f))

def leaf (x) : (α → L) →ₐ[L] W.A x := (W.point x).comp (W.picked x)

lemma leaf_eq (x) (f) : W.leaf x f = W.val x (ofFun (f ∘ W.pick x)) :=
  (W.eval_leaf (f := f ∘ W.pick x) ((W.holds_pick x).comp f)).val.symm

lemma norm_leaf (x) (f) (c) (hc : 0 ≤ c) (g : ∀ i, ‖f i‖ ≤ c) : ‖W.leaf x f‖ ≤ c := by
  rw [leaf_eq]
  exact exp_test hc fun _ ha =>
    (W.tap_leaf ((W.holds_pick x).comp f) (fun _ => (g _).trans ha.le)).norm_le

/-- Value of a word. -/
def value (x) := (W.room x).eval (W.leaf x)

/-- The profile. -/
def profile (x) (u) := ‖W.value x u‖

lemma realistic (x) : Realizable.{1} (W.profile x) :=
  realize_lift ((W.room x).realizes _ (W.norm_leaf x))

lemma value_leaf {f : α → L} (h : W.c.Holds (S.core x) f) :
    W.value x (.leaf f) = W.val x (ofFun f) := by
  have hr : f ∘ W.pick x = f := (W.selector x).choose_spec.2 _ h
  rw [value,Room.eval,leaf_eq,hr]

lemma value_add (x) (u v) :
    W.value x (.add u v) = W.value x u + W.value x v := by simp [value,Room.eval]

lemma value_mul (x) (u v) :
    W.value x (.mul u v) = W.value x u * W.value x v := by simp [value,Room.eval]

lemma value_cut (x) (h : IsCell U) (u) :
    W.value x (.cut F U h u) = W.e x F U (W.value x u) := by rw [value,Room.eval]; rfl

lemma joint_value {u : Word S L α} (hx : u.All (W.c.Holds (S.core x)))
    (hy : u.All (W.c.Holds (S.core y))) :
    ∃ z, W.Eval x z ∧ W.val x z = W.value x u ∧ W.Eval y z ∧ W.val y z = W.value y u := by
  induction u with
  | leaf => exact ⟨_, W.eval_leaf hx, (W.value_leaf hx).symm,
      W.eval_leaf hy, (W.value_leaf hy).symm⟩
  | add _ _ ih jh =>
    obtain ⟨z,hz,eqz,hz',eqz'⟩ := ih hx.1 hy.1
    obtain ⟨w,hw,eqw,hw',eqw'⟩ := jh hx.2 hy.2
    rw [value_add,value_add,← eqz,← eqw,← eqz',← eqw']
    exact ⟨_,hz.add hw,hz.val_add hw,hz'.add hw',hz'.val_add hw'⟩
  | mul _ _ ih jh =>
    obtain ⟨z,hz,eqz,hz',eqz'⟩ := ih hx.1 hy.1
    obtain ⟨w,hw,eqw,hw',eqw'⟩ := jh hx.2 hy.2
    rw [value_mul,value_mul,← eqz,← eqw,← eqz',← eqw']
    exact ⟨_,hz.mul hw,hz.val_mul hw,hz'.mul hw',hz'.val_mul hw'⟩
  | cut F U h _ ih =>
    obtain ⟨z,hz,eq,hz',eq'⟩ := ih hx hy
    obtain ⟨s,p⟩ := path h
    obtain ⟨w,_,g⟩ := joint p hz hz'
    rw [value_cut,value_cut,← eq,← eq']
    exact ⟨w,g⟩

lemma profile_transport {u : Word S L α} (hx : u.All (W.c.Holds (S.core x)))
    (hy : u.All (W.c.Holds (S.core y))) (h : IsCell U)
    (d : ℝ) (hd : ∀ k ∈ U, (y-x)*k.fst ≤ d) :
    W.profile y (u.cut F U h) ≤ exp d * W.profile x (u.cut F U h) := by
  obtain ⟨z,hz,eq,hz',eq'⟩ := W.joint_value hx hy
  rw [profile,profile,value_cut,value_cut,← eq,← eq']
  exact transport hz hz' h hd

lemma profile_wall (x) (u : F.M) (g : α → L)
    (hx : W.c.Holds (S.core x) g) (hu : W.c.Holds (Scene.shift x (F.site u)) g)
    (hg : ∀ i, ‖g i‖ ≤ 1) (h : IsCell U) (b : ℝ) (hb : ∀ k ∈ U, b ≤ ⟪u,k⟫) :
    W.profile x ((Word.leaf g).cut F U h) ≤ exp (-b) := by
  rw [profile,value_cut,value_leaf W hx]
  have hu' : W.c.Holds (F.site (u+x•F.H)) g := by rw [Frame.site,Frame.H,F.apt.site_shift]; exact hu
  refine (W.tap_leaf (a := 0) hu' (by simpa)).lower_bound h (W.eval_leaf hx) b ?_
  intro k hk
  rw [inner_add_left, real_inner_smul_left,Frame.inner_H]
  cash [hb k hk]

end World
end OAI.NumberTheory.RankCircuits.Virtual
