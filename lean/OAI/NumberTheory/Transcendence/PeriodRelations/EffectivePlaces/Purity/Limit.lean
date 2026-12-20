module

public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Transfer
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Etale
public import OAI.NumberTheory.Transcendence.Deep.PBC.ExcSpec

/-!
# Passing excision to the limit
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity

universe u v w

open SFT CycleClass
open Deep.Weil.Profile SpecCycle
open Deep.Weil (Profile amp)
open Deep.Weil.Pencil hiding Geometry

open Deep ATower FinitePlaces.EtaleRealization
variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Limit

variable {A B C D : ATower.{u} ℓ}
variable (f : D.Hom B) (g : D.Hom C) (u : B.Hom A) (v : C.Hom A)

lemma ext {x y : A.Lim} : x = y ↔ ∀ n, x n = y n :=
  ⟨by rintro rfl; exact fun _ => rfl, Lim.ext⟩

lemma left (δ : A.Hom D) [∀ n, Finite (A n)]
    (h : ∀ n z, f.f n z = 0 ∧ g.f n z = 0 ↔ ∃ x, δ.f n x = z) :
    Exact δ.lim (f.lim.prod g.lim) := by
  intro x
  rw [Prod.ext_iff,ext,ext,← forall_and,Hom.mem_range_lim]
  exact forall_congr' fun n => h n (x n)

lemma mid [∀ n, Finite (D n)] (h : ∀ n x y, u.f n x = v.f n y ↔
    ∃ z, f.f n z = x ∧ g.f n z = y) :
    Exact (f.lim.prod g.lim) (u.lim.coprod (-v.lim)) := by
  rintro ⟨x,y⟩
  change u.lim x + -v.lim y = 0 ↔ ∃ z, (f.lim z,g.lim z) = (x,y)
  simp only [← sub_eq_add_neg,sub_eq_zero,Prod.mk.injEq,ext,Hom.lim_apply,← forall_and,h]
  constructor
  · intro hp
    refine exists_lim _ hp ?_
    rintro m n mn z ⟨e,r⟩
    rw [← f.comm,← g.comm,e,r,x.compat,y.compat]
    exact ⟨rfl,rfl⟩
  rintro ⟨z,hz⟩ n; exact ⟨z n,hz n⟩

lemma right (δ : A.Hom D) [∀ n, Finite (B n)] [∀ n, Finite (C n)]
    (h : ∀ n z, δ.f n z = 0 ↔ ∃ x y, u.f n x - v.f n y = z) :
    Exact (u.lim.coprod (-v.lim)) δ.lim := by
  intro z
  change _ ↔ ∃ xy : B.Lim × C.Lim, u.lim xy.1 + -v.lim xy.2 = z
  simp only [Prod.exists,ext,Hom.lim_apply,Lim.zero_apply,h,
    ← sub_eq_add_neg,Lim.sub_apply]
  constructor
  · intro hp
    have mono {m n} (mn : m ≤ n) (x y)
        (e : u.f n x - v.f n y = z n) :
        u.f m (B.map mn x) - v.f m (C.map mn y) = z m := by
      rw [← u.comm,← v.comm,← map_sub,e,z.compat]
    obtain ⟨x,hx⟩ := exists_lim _ hp (by
      rintro m n mn x ⟨y,e⟩; exact ⟨_,mono mn x y e⟩)
    refine ⟨x,exists_lim _ hx ?_⟩
    intro m n mn y e
    rw [← x.compat mn]
    exact mono mn _ _ e
  rintro ⟨x,y,e⟩ n; exact ⟨_,_,e n⟩

end Limit

variable {k : Type} [Field k] [IsAlgClosed k]

attribute [local instance] IsProjective.isProper

attribute [local irreducible] Et.pull Et.post

lemma exciseZ [EtExcision.{0}] [Finiteness] (hl : (ℓ : k) ≠ 0) :
    Excise (etaleZ k ℓ) where
  les {A B C D} _ _ _ _ {u v f g} pb ex {a b c d} hu hv hf hg {i j} h := by
    have cart (n : ℕ) := EtExcision.isCart pb (.inl ex)
      (show IsAddTorsion (ZMod (ℓ^n)) from fun _ => isOfFinAddOrder_of_finite _)
    let δ : (Et.tower A.X ℓ i).Hom (Et.tower D.X ℓ j) :=
      { f := fun n => (cart n).δ h
        comm := fun {m n} mn x => ((cart n).naturality (cart m) _ _ _ _
          (Et.post_pull ((ATower.base ℓ).map mn) _) (Et.post_pull ..)
          (Et.post_pull ..) (Et.post_pull ..) h x).symm }
    have fin (X : SchFT k) [IsProjective X.π] :=
      (Finiteness.proper X.π hl).tower
    have := fin A
    have := fin B
    have := fin C
    have := fin D
    refine ⟨Limit.mid (Et.pullTower ℓ i f.hom) (Et.pullTower ℓ i g.hom)
      (Et.pullTower ℓ i u.hom) (Et.pullTower ℓ i v.hom) (fun n => (cart n).mid_exact),
      δ.lim, Limit.right (Et.pullTower ℓ i u.hom) (Et.pullTower ℓ i v.hom) δ
      (fun n => (cart n).right_exact h),
      Limit.left (Et.pullTower ℓ j f.hom) (Et.pullTower ℓ j g.hom) δ
      (fun n => (cart n).left_exact h),
      LinearMap.ext fun x => Lim.ext fun n => ?_⟩
    let p {X Y : SchFT k} (t : X ⟶ Y) := Et.pull (ZMod (ℓ^n)) t.hom
    have pn {X Y : SchFT k} {r : X ⟶ X} {s : Y ⟶ Y} {t : X ⟶ Y}
        (h : r ≫ t = t ≫ s) : (p r).comp (p t) = (p t).comp (p s) := by
      unfold p; rw [← Et.pull_comp,← Et.pull_comp]
      exact congrArg (Et.pull _) (congrArg SFT.Hom.hom h)
    exact (cart n).naturality (cart n) (p d) (p b) (p c) (p a)
      (pn hf) (pn hg) (pn hu) (pn hv) h (x.val n)
