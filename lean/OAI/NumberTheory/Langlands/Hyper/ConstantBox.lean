module

public import OAI.NumberTheory.Langlands.Hyper.Box
public import OAI.NumberTheory.Langlands.Hyper.Section
import OAI.NumberTheory.Langlands.Hyper.H.Zero

/-!
# The constant diagram on the box category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {U : Type} [AddCommGroup U] [Module k U]
  {A : Type} [Ring A] [Algebra k A]
  {m : ℤ}

abbrev Grade.ulift (g : Grade k U) : Grade k (ULift.{1} U) where
  scale t := ULift.moduleEquiv.symm.toLinearMap ∘ₗ g.scale t ∘ₗ ULift.moduleEquiv.toLinearMap
  spanning P hom add x := by
    obtain ⟨x⟩ := x
    induction x using g.induction with
    | homog i x hx => exact hom i _ fun t => ULift.ext _ _ (hx t)
    | add _ _ hx hy => exact add _ _ hx hy

abbrev DG.constant (g : DG k U) (C : Type 1) [SmallCategory C] : Coeff k C where
  toSys := Sys.const k C (ULift U)
  dg _ :=
    { toGrade := g.toGrade.ulift
      d := ULift.moduleEquiv.symm.toLinearMap ∘ₗ g.d ∘ₗ ULift.moduleEquiv.toLinearMap
      degree_d := fun t x => ULift.ext _ _ (g.degree_d t x.down)
      dd := fun _ => ULift.ext _ _ (g.dd _) }
  degree_res _ := Grade.degree_id
  d_res _ _ := rfl

def Section.asCycle {a : DGA k A} {V : CDGA k C} (s : Section a V) :
    Cycle (a.constant C) V.coeff 0 :=
  .mk (fun X => (s.app X).toLinearMap ∘ₗ ULift.moduleEquiv.toLinearMap)
    (fun u x => s.natural u x.down) (fun X t x => (s.app X).degree t x.down)
    (fun X x => (s.app X).commute x.down)

namespace Box

variable [CharZero k]

lemma unit (R : Resolution k) (p : Box) :
    ∃ x, (R.dg p).Homog 0 x ∧ (R.dg p).d x = 0 ∧ R.ε.app p x = .up 1 := by
  obtain ⟨S,hS,h⟩ := R.surj (X := p) (.up 1)
  rw [GrothendieckTopology.bot_covering] at hS
  subst S
  obtain ⟨x,dx,ex⟩ := h (𝟙 p) trivial
  refine ⟨_,(R.dg p).homog_proj 0 x, ?_, ?_⟩
  · rw [← (R.dg p).degree_d.proj,dx,map_zero]
  · rw [← (R.ε.degree p).proj_zero, (Sys.homog_single _ _ _).proj_self,ex]
    rfl

/-- Class in the constant diagram. -/
def cls (g : DG k U) {x} (hx : g.Homog m x) (dx : g.d x = 0) :
    AbsH ⊥ (g.constant Box) :=
  H.cls ⊥ (Cycle.ofGlobal (m := m) (fun _ => .up x) (fun _ => rfl)
    (fun _ t => ULift.ext _ _ (hx t)) (fun _ => ULift.ext _ _ dx))

lemma cls_zero (g : DG k U) {x} (hx : g.Homog m x) (dx : g.d x = 0)
    (h : cls g hx dx = 0) : ∃ y, g.d y = x := by
  obtain ⟨R,a,j,_,dj⟩ := (H.roof_eq_zero ..).mp h
  obtain ⟨y,_,dy,ey⟩ := unit R (apex 0)
  have ay : a.hom.app _ y = .up 1 := (a.over _ y).trans ey
  have d := dj _ y
  erw [dy,map_zero,add_zero,Cycle.pre_app,LinearMap.comp_apply,ay,Cycle.ofGlobal_app] at d
  exact ⟨(j _ y).down, congrArg ULift.down (d.symm.trans (one_smul k _))⟩

lemma cls_roof (g : DG k U) (R : Resolution k) (f : Cycle R.toCoeff (g.constant Box) m) :
    ∃ x, ∃ hx : g.Homog m x, ∃ dx, cls g hx dx = H.roof R f := by
  rw [show H.roof R f = _ from contract_roof R 0 (W := g.constant Box) (fun S => f.pull S.F)
    (fun _ _ α p x => (f.natural (α.app p) x).symm)]
  obtain ⟨x,hx,dx,ex⟩ := unit R (apex 0)
  let b : (Res.trivial ⊥ _).Map (along R (star 0)) :=
    { hom := Cycle.ofGlobal (fun _ => x) (fun _ => by
        change R.res (𝟙 _) x = _
        rw [Sys.res_id]; rfl)
        (fun _ => hx) (fun _ => dx)
      over := fun _ c => by
        change R.ε.app _ (c.down • x) = c
        rw [map_smul,ex]; exact ULift.ext _ _ (mul_one _) }
  rw [← H.roof_refine b]
  have hom := (f.degree _).homog hx
  rw [zero_add] at hom
  refine ⟨(f.app _ x).down,fun t => congrArg ULift.down (hom t),
    congrArg ULift.down ((f.comm _ x).trans (by rw [dx,map_zero]; rfl)), ?_⟩
  refine H.roof_congr rfl fun p c => ?_
  exact (map_smul (f.app _) c.down x).symm

variable {a : DGA k A} {V : CDGA k Box} (s : Section a V)

lemma section_cls (x : a.closed) (hx : a.Homog m x) :
    s.onCoh ⊥ (a.q x) = RingH.ofH (H.post s.asCycle (cls a.toDG hx (a.d_closed x))) := by
  obtain ⟨f,e,hf⟩ := s.rep_q ⊥ hx
  rw [← e,cls,H.post_cls]
  congr 1
  refine H.roof_congr (zero_add _).symm fun X c => ?_
  rw [f.app_scalars X c,hf]
  exact (map_smul (s.app X) c.down x.val).symm

lemma section_bijective (h : Function.Bijective
    (H.post (J := ⊥) (L := scalars k Box) s.asCycle)) :
    Function.Bijective (s.onCoh ⊥) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => a.coh.proj_ext fun m => ?_
    obtain ⟨x,rfl⟩ := a.surj_q x
    have hm := a.homog_Z.mp (a.Z.homog_proj m x)
    have eq : s.onCoh ⊥ (a.q (a.Z.proj m x)) = 0 :=
      calc
        _ = s.onCoh ⊥ (a.coh.proj m (a.q x)) :=
          congrArg _ (a.q.degree.proj_zero ..).symm
        _ = _ := ((s.onCoh ⊥).degree.proj_zero m (a.q x)).symm.trans
          (show (RingH.signed ⊥ V).proj m (s.onCoh ⊥ _) = 0 by rw [hx,map_zero])
    rw [section_cls s _ hm, ← RingH.ofH.map_zero, RingH.ofH.injective.eq_iff] at eq
    rw [map_zero]
    exact (a.q.degree.proj_zero m x).trans ((a.q_eq_zero _).mpr
      (cls_zero a.toDG hm _ (h.1 (eq.trans (map_zero _).symm))))
  · intro x
    obtain ⟨x,rfl⟩ := RingH.ofH.surjective x
    obtain ⟨x,rfl⟩ := h.2 x
    induction x using H.induction with
    | roof R m f =>
      obtain ⟨x,hx,dx,e⟩ := cls_roof a.toDG R f
      rw [← e]
      exact ⟨_,section_cls s ⟨x,dx⟩ hx⟩
    | add _ _ hx hy =>
      obtain ⟨x,hx⟩ := hx
      obtain ⟨y,hy⟩ := hy
      exact ⟨x+y, by rw [map_add,map_add,map_add,hx,hy]⟩

end Box
end OAI.NumberTheory.Langlands.Hyper
