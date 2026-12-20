module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Ring

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open scoped Pointwise
variable {G H : Type*}
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
variable {A B D : Amp G} {s t : Set G} {f g : G → ℂ} {C C' : ℝ}

/-- Right regular action on a function (use with continuous functions). -/
def act [IsTopologicalGroup G] (A : Amp G) (f : G → ℂ) (x : G) : ℂ :=
  A (fun y => f (x*y))

variable [IsTopologicalGroup G]

lemma point_mul_apply_act (x : G) (A : Amp G) (hf : Continuous f) :
    (point x * A) f = A.act f x :=
  point_mul_apply _ _ hf

@[simp] lemma act_eval_one (A : Amp G) (f : G → ℂ) : A.act f 1 = A f := by
  simp only [act,one_mul]

lemma act_eq (A : Amp G) (f : G → ℂ) (x : G) :
    A.act f x = A (fun y => f (x*y)) := rfl

lemma mul_apply_act (A B : Amp G) (hf : Continuous f) :
    (A*B) f = A (B.act f) := mul_apply _ _ hf

lemma point_act (y : G) (hf : Continuous f) (x : G) :
    (point y).act f x = f (x*y) :=
  point_apply _ (by fun_prop)

lemma one_act (hf : Continuous f) : (1 : Amp G).act f = f := by
  ext x
  rw [← point_one, point_act _ hf, mul_one]

lemma mul_act (A B : Amp G) (hf : Continuous f) :
    (A*B).act f = A.act (B.act f) := by
  funext x
  rw [act_eq, mul_apply _ _ (by fun_prop), act_eq]
  simp only [act_eq, mul_assoc]

@[fun_prop] lemma continuous_act_comp (A : Amp G) {X : Type*} [TopologicalSpace X]
    {F : X → G → ℂ} {p : X → G}
    (h : Continuous fun z : X × G => F z.1 z.2)
    (hp : Continuous p) :
    Continuous fun x => A.act (F x) (p x) :=
  A.continuous (h.comp (continuous_fst.prodMk ((hp.comp continuous_fst).mul continuous_snd)))

@[fun_prop] lemma continuous_act (A : Amp G) (hf : Continuous f) : Continuous (A.act f) :=
  A.continuous (hf.comp continuous_mul)

lemma zero_act (f : G → ℂ) : (0 : Amp G).act f = 0 := rfl

lemma add_act (A B : Amp G) (f : G → ℂ) : (A+B).act f = A.act f + B.act f := rfl

lemma smul_act (c : ℂ) (A : Amp G) (f : G → ℂ) : (c • A).act f = c • A.act f := rfl

lemma neg_act (A : Amp G) (f : G → ℂ) : (-A).act f = -A.act f := rfl

lemma sub_act (A B : Amp G) (f : G → ℂ) : (A-B).act f = A.act f - B.act f := rfl

@[simp] lemma act_zero (A : Amp G) : A.act 0 = 0 := funext fun _ => A.eval_zero

lemma act_add (A : Amp G) (hf : Continuous f) (hg : Continuous g) :
    A.act (f+g) = A.act f + A.act g := funext fun _ =>
  A.eval_add (hf.comp (continuous_const.mul continuous_id))
    (hg.comp (continuous_const.mul continuous_id))

lemma act_smul (A : Amp G) (c : ℂ) (hf : Continuous f) :
    A.act (c • f) = c • A.act f := funext fun _ =>
  A.eval_left c (hf.comp (continuous_const.mul continuous_id))

lemma act_neg (A : Amp G) (hf : Continuous f) :
    A.act (-f) = -A.act f := funext fun _ =>
  A.eval_neg (hf.comp (continuous_const.mul continuous_id))

lemma act_sub (A : Amp G) (hf : Continuous f) (hg : Continuous g) :
    A.act (f-g) = A.act f - A.act g := funext fun _ =>
  A.eval_sub (hf.comp (continuous_const.mul continuous_id))
    (hg.comp (continuous_const.mul continuous_id))

/-- Action on continuous functions. -/
def action : Amp G →ₐ[ℂ] Module.End ℂ C(G,ℂ) where
  toFun A :=
    { toFun := fun f => ⟨A.act f, A.continuous_act f.continuous⟩
      map_add' := fun f g => DFunLike.coe_injective (A.act_add f.continuous g.continuous)
      map_smul' := fun c f => DFunLike.coe_injective (A.act_smul c f.continuous) }
  map_add' _ _ := rfl
  map_zero' := rfl
  map_mul' A B := LinearMap.ext fun f => DFunLike.coe_injective (mul_act A B f.continuous)
  map_one' := LinearMap.ext fun f => DFunLike.coe_injective (one_act f.continuous)
  commutes' c := LinearMap.ext fun f => DFunLike.coe_injective (by
    change (algebraMap ℂ (Amp G) c).act f = c • (f : G → ℂ)
    rw [Algebra.algebraMap_eq_smul_one, smul_act, one_act f.continuous])

lemma action_apply (A : Amp G) (f : C(G,ℂ)) :
    ⇑(action A f) = A.act f := rfl

end OAI.NumberTheory.RankCircuits.LT.Amp
