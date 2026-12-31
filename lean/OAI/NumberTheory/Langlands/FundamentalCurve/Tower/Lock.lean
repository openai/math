module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.AtLevel

/-!
# Product at a common level on every axis

Beyond Lie levels, using an arbitrary closed normal subgroup of T.K.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open scoped Ac
open WireSys

variable {B : Base}

structure Lock (T : Tower B) where
  H : Subgroup T.K
  normal : H.Normal
  closed : IsClosed (H : Set T.K)

namespace Lock

variable [B.R.NeutralTensor] {T : Tower B} (L : T.Lock)
variable {I J : Type} [Finite I] [Finite J] {X : B.R.N}

abbrev unarySub := T.atLevel L.H
abbrev unary := L.unarySub.sys
def ambient : L.unary.Emb B.R.wires := T.D.sub.incl.comp L.unarySub.incl

omit [B.R.NeutralTensor] in
def bundle (J : Type) : Subgroup (J → T.K) :=
  Subgroup.pi Set.univ (fun _ => L.H)

def swell (T : Tower B) (J : Type) : (J → T.K) →ₜ* (J → T.Z) where
  toFun g j := (1,g j)
  map_one' := rfl
  map_mul' g h := funext fun j => Prod.ext (one_mul _).symm rfl
  continuous_toFun := by fun_prop

def innerAct (T : Tower B) (J : Type) [Finite J] :=
  (T.action J).comp (swell T J).toMonoidHom

def prodSub (J : Type) [Finite J] :=
  (innerAct T J).fix (L.bundle J)
abbrev prod (J : Type) [Finite J] := (L.prodSub J).sys

lemma mem_unarySub {x : T.unary.pred X} :
    L.unarySub.mem x ↔ ∀ k ∈ L.H, T.D.action.act (1,k) x = x := Iff.rfl

lemma mem_prodSub {x : (T.prod J).pred X} :
    (L.prodSub J).mem x ↔ ∀ k : J → T.K, (∀ j, k j ∈ L.H) →
      T.act (fun j => (1,k j)) x = x := by
  unfold prodSub
  rw [RightAct.mem_fix]
  simp only [bundle, SetLike.mem_coe, Subgroup.mem_pi, Set.mem_univ, true_implies]
  rfl

lemma unary_stable : T.D.action.Stable L.unarySub := by
  let := L.normal
  exact T.atLevel_stable L.H

lemma prod_stable (J : Type) [Finite J] : (T.action J).Stable (L.prodSub J) := by
  intro z _ x hx
  refine L.mem_prodSub.mpr fun k hk => ?_
  let k' := fun j => (z j).2 * k j * (z j).2⁻¹
  have hc : z * (fun j => (1,k j)) = (fun j => (1,k' j)) * z := by ext <;> simp [k']
  change T.act _ (T.act z x) = _
  rw [← T.act_mul, hc, T.act_mul, L.mem_prodSub.mp hx]
  exact fun j => L.normal.conj_mem _ (hk j) _

def unaryAct : L.unary.RightAct T.Z :=
  T.D.action.restrict L.unary_stable

def action (J : Type) [Finite J] : (L.prod J).RightAct (J → T.Z) :=
  (T.action J).restrict (L.prod_stable J)

abbrev shift := L.unaryAct.act
abbrev act := (L.action J).act

lemma incl_shift (z) (x : L.unary.pred X) :
    L.unarySub.incl (L.shift z x) = T.D.action.act z (L.unarySub.incl x) := rfl

lemma incl_act (z) (x : (L.prod J).pred X) :
    (L.prodSub J).incl (L.act z x) = T.act z ((L.prodSub J).incl x) := rfl

@[simp] lemma reindex_mem (f : I ↪ J) (x : (T.prod I).pred X) :
    (L.prodSub J).mem (T.reindex f x) ↔ (L.prodSub I).mem x := by
  classical
  rw [mem_prodSub, mem_prodSub]
  simp only [act_reindex, (T.reindex f).injective.eq_iff]
  constructor
  · intro h k hk
    let g : J → T.K := Function.extend f k 1
    have hg (j) : g j ∈ L.H := by
      dsimp [g, Function.extend]
      split <;> [exact hk _; exact one_mem _]
    have he : (fun j => ((1,g j) : T.Z)) ∘ f = (fun i => (1,k i)) := by
      funext i
      unfold g; rw [Function.comp_apply, f.injective.extend_apply]
    rw [← he]
    exact h g hg
  · exact fun h k hk => h (k ∘ f) (fun _ => hk _)

def reindex (f : I ↪ J) : (L.prod I).Emb (L.prod J) :=
  (L.prodSub J).lift ((T.reindex f).comp (L.prodSub I).incl)
    (fun x => (L.reindex_mem ..).mpr x.property)

lemma incl_reindex (f : I ↪ J) (x : (L.prod I).pred X) :
    (L.prodSub J).incl (L.reindex f x) = T.reindex f ((L.prodSub I).incl x) := rfl

variable [T.ProductLaws]

@[simp] lemma axis_mem (j : J) (x : T.unary.pred X) :
    (L.prodSub J).mem (T.axis j x) ↔ L.unarySub.mem x := by
  rw [mem_prodSub, mem_unarySub]
  simp only [act_axis, (T.axis j).injective.eq_iff]
  exact ⟨fun h k hk => h (fun _ => k) (fun _ => hk), fun h k hk => h _ (hk _)⟩

def axis (j : J) : L.unary.Emb (L.prod J) :=
  (L.prodSub J).lift ((T.axis j).comp L.unarySub.incl)
    (fun x => (L.axis_mem ..).mpr x.property)

lemma incl_axis (j : J) (x : L.unary.pred X) :
    (L.prodSub J).incl (L.axis j x) = T.axis j (L.unarySub.incl x) := rfl

lemma reindex_axis (f : I ↪ J) (i : I) (x : L.unary.pred X) :
    L.reindex f (L.axis i x) = L.axis (f i) x :=
  (L.prodSub J).incl.injective (T.reindex_axis ..)

lemma act_axis (z) (j : J) (x : L.unary.pred X) :
    L.act z (L.axis j x) = L.axis j (L.shift (z j) x) :=
  (L.prodSub J).incl.injective (T.act_axis ..)

def product : L.unaryAct.Family where
  D := L.prod
  axis := L.axis
  reindex := L.reindex
  action := L.action
  reindex_refl J _ := Emb.ext fun x => (L.prodSub J).incl.injective (by
    rw [incl_reindex, T.reindex_refl]; rfl)
  reindex_trans f g := Emb.ext fun x => (L.prodSub _).incl.injective (by
    rw [incl_reindex, T.reindex_trans]; rfl)
  reindex_axis f i _ x := L.reindex_axis f i x
  act_reindex f z _ x := (L.prodSub _).incl.injective (T.act_reindex ..)

end Lock
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower

