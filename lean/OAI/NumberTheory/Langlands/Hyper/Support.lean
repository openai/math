module

public import OAI.NumberTheory.Langlands.Hyper.Box.High.Copies
import OAI.NumberTheory.Langlands.Hyper.Box.BoxSupport
import OAI.NumberTheory.Langlands.Hyper.H.Zero

/-!
# Support lemma for the diagram (Type 1) Same proof with larger spaces for
base and probe families, still fitting in Type 1.
-/

noncomputable section

/-! ## From ConstantBox -/

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]
  {U : Type 1} [AddCommGroup U] [Module k U]
  {A : Type 1} [Ring A] [Algebra k A]
  {m : ℤ}

abbrev Grade.ulift₁ (g : Grade k U) : Grade k (ULift.{1} U) where
  scale t := ULift.moduleEquiv.symm.toLinearMap ∘ₗ g.scale t ∘ₗ ULift.moduleEquiv.toLinearMap
  spanning P hom add x := by
    obtain ⟨x⟩ := x
    induction x using g.induction with
    | homog i x hx => exact hom i _ fun t => ULift.ext _ _ (hx t)
    | add _ _ hx hy => exact add _ _ hx hy

abbrev DG.constant₁ (g : DG k U) (C : Type 1) [SmallCategory C] : Coeff k C where
  toSys := Sys.const k C (ULift U)
  dg _ :=
    { toGrade := g.toGrade.ulift₁
      d := ULift.moduleEquiv.symm.toLinearMap ∘ₗ g.d ∘ₗ ULift.moduleEquiv.toLinearMap
      degree_d := fun t x => ULift.ext _ _ (g.degree_d t x.down)
      dd := fun _ => ULift.ext _ _ (g.dd _) }
  degree_res _ := Grade.degree_id
  d_res _ _ := rfl

def Section.asCycle₁ {a : DGA k A} {V : CDGA k C} (s : Section a V) :
    Cycle (a.constant₁ C) V.coeff 0 :=
  .mk (fun X => (s.app X).toLinearMap ∘ₗ ULift.moduleEquiv.toLinearMap)
    (fun u x => s.natural u x.down) (fun X t x => (s.app X).degree t x.down)
    (fun X x => (s.app X).commute x.down)

namespace Box.High

variable [CharZero k]

/-- Class in the constant diagram. -/
def cls (g : DG k U) {x} (hx : g.Homog m x) (dx : g.d x = 0) :
    AbsH ⊥ (g.constant₁ Box) :=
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

lemma cls_roof (g : DG k U) (R : Resolution k) (f : Cycle R.toCoeff (g.constant₁ Box) m) :
    ∃ x, ∃ hx : g.Homog m x, ∃ dx, cls g hx dx = H.roof R f := by
  rw [show H.roof R f = _ from contract_roof R 0 (W := g.constant₁ Box) (fun S => f.pull S.F)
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
    s.onCoh ⊥ (a.q x) = RingH.ofH (H.post s.asCycle₁ (cls a.toDG hx (a.d_closed x))) := by
  obtain ⟨f,e,hf⟩ := s.rep_q ⊥ hx
  rw [← e,cls,H.post_cls]
  congr 1
  refine H.roof_congr (zero_add _).symm fun X c => ?_
  rw [f.app_scalars X c,hf]
  exact (map_smul (s.app X) c.down x.val).symm

lemma section_bijective (h : Function.Bijective
    (H.post (J := ⊥) (L := scalars k Box) s.asCycle₁)) :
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

end Box.High
end OAI.NumberTheory.Langlands.Hyper

/-! ## From BoxSupport -/

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {B Q : Type 1}
  [Ring B] [Algebra k B] [AddCommGroup Q] [Module k Q]

namespace Box.High

variable {b : DGA k B} {g : Grade k Q} (r : Attach b g) [CharZero k]

def deletions (p : Box) (a : ℕ) : (copies r).V.obj p →ₐ[k] (copies r).V.obj p :=
  (drop r a (Finset.subset_insert ..)).toAlgHom

lemma single_light (p : Box) (i : ℕ) (x : Q) {j : ℤ} (hj : 1 ≤ j) :
    Light (deletions r p) j (Free.gen _ _ (Fam.single p i x)) := by
  refine .mono {i} (by simpa) _ fun a => ?_
  rw [deletions,Signed.Hom.toAlgHom_coe,drop_gen]
  split
  · rename_i hi
    obtain rfl := Finset.mem_singleton.mp hi
    refine (congrArg _ (Fam.ext ?_)).trans (map_zero _)
    intro l
    rw [map_zero,Fam.eval_omitAt,Fam.eval_single]
    split
    · rfl
    · next ne => rw [ite_eq_right (fun h => ne h.2.symm)]
  · rename_i hi
    refine congrArg _ (Fam.ext fun l => ?_)
    rw [Fam.eval_omitAt,Fam.eval_single]
    split
    · rename_i e
      subst l
      rw [ite_eq_right (fun h => hi (Finset.mem_singleton.mpr h.2.symm))]
    · rfl

lemma light (hb : b.From 0) (hg : g.From 1) (p : Box) :
    ∀ j x, ((copies r).V.str p).Homog j x → Light (deletions r p) j x := by
  apply Free.homog_induction
  · intro j x hx
    rcases lt_or_ge j 0 with hj|hj
    · rw [hb hj hx,map_zero]; exact .zero
    · refine .mono ∅ (by simpa) _ fun a => ?_
      rw [deletions,Signed.Hom.toAlgHom_coe,drop_base,ite_eq_right (by simp)]
  · intro j x hx
    rcases lt_or_ge j 1 with hj|hj
    · have e : x = 0 := Fam.ext fun i =>
        (hg hj ((Fam.degree_eval g i).pres hx)).trans (map_zero _).symm
      rw [e,map_zero]; exact .zero
    · clear hx
      induction x using Fam.induction with
      | zero => rw [map_zero]; exact .zero
      | add _ _ hx hy => rw [map_add]; exact hx.add hy
      | single => exact single_light r _ _ _ hj
  · exact fun _ _ _ _ _ => Light.add
  · exact fun _ _ _ _ _ _ => Light.mul

/-! Horizontal calculation -/

abbrev horizontal := (copies r).V.coeff.freeze

variable {a : ℕ} {r} {R : Resolution k} {m : ℤ}
  (f : Cycle R.toCoeff (horizontal r) m)

def bend (S : Bend a) :
    Cycle (R.toCoeff.pull S.F) (horizontal r) m :=
  .mk (fun p => (drop r a (S.growth p)).toLinearMap ∘ₗ f.app (S.F.obj p)) (by
    intro p q u x
    change (copies r).V.res u (drop r a _ _) =
      drop r a _ (f.app _ (R.res (S.F.map u) x))
    rw [res_drop,← f.natural]
    exact (drop_res r (S.F.map u) (S.growth p) _).symm)
    (fun p => by
      have h := (drop r a (S.growth p)).degree.comp (f.degree _)
      rw [zero_add] at h
      exact h)
    (fun p x => by
      have e : f.app _ ((R.dg _).d x) = 0 := (f.comm _ _).symm
      rw [LinearMap.comp_apply,LinearMap.comp_apply]
      change 0 = drop r a _ (f.app _ ((R.dg _).d x))
      rw [e,map_zero])

lemma bend_app (S : Bend a) (p x) :
    (bend f S).app p x = drop r a (S.growth p) (f.app (S.F.obj p) x) := rfl

abbrev del (a : ℕ) : Cycle R.toCoeff (horizontal r) m := bend f (start a)

lemma roof_del (h : ∀ p x, aug r p (f.app p x) = 0) (a : ℕ) :
    H.roof R (del f a) = 0 := by
  refine (contract_roof R a (bend f) ?_).trans ?_
  · intro S T α p x
    rw [bend_app,bend_app, ← f.natural]
    exact drop_res r (α.app p) (S.growth p) _
  · suffices bend f (star a) = 0 by rw [this,map_zero]
    refine Cycle.ext fun p x => (drop_apex r ((star a).growth p) _).trans ?_
    exact (congrArg (Free.base _ _) (h (apex a) x)).trans (map_zero _)

lemma vanish (hb : b.From 0) (hg : g.From 1) (j : ℤ)
    (hom : ∀ p x, ((copies r).V.str p).Homog j (f.app p x))
    (h : ∀ p x, aug r p (f.app p x) = 0) :
    H.roof R f = 0 := by
  have aux (n : ℕ) : ∃ f' : Cycle R.toCoeff (horizontal r) m, H.roof R f = H.roof R f' ∧
      (∀ p x, aug r p (f'.app p x) = 0) ∧
      ∀ p x, f'.app p x = cut (deletions r p) n (f.app p x) := by
    induction n with
    | zero => exact ⟨f,rfl,h,fun _ _ => by rw [cut]; rfl⟩
    | succ n ih =>
      obtain ⟨f',e,h',ef⟩ := ih
      refine ⟨f' - del f' n, by rw [map_sub,roof_del f' h',sub_zero,e], ?_, ?_⟩
      · intro p x
        rw [Cycle.sub_app,LinearMap.sub_apply,map_sub]
        exact sub_eq_zero.mpr (aug_drop r (Finset.subset_insert n _) _).symm
      · intro p x
        rw [cut,LinearMap.sub_apply,LinearMap.comp_apply,← ef]; rfl
  obtain ⟨f',e,_,ef⟩ := aux (j.toNat+1)
  have z : f' = 0 := Cycle.ext fun p x =>
    (ef p x).trans ((light r hb hg p j _ (hom p x)).kill _ (by omega))
  rw [e,z,map_zero]

variable (r)

/-- Support lemma. -/
public theorem support (hb : b.From 0) (hg : g.From 1) :
    Function.Bijective ((copies r).base.onCoh ⊥) := by
  refine section_bijective _ (Rows.Criterion.bijective ?_)
  exact
    { p := fun p => ULift.moduleEquiv.symm.toLinearMap ∘ₗ (aug r p).toLinearMap
      cochain := ⟨fun u x => ULift.ext _ _ (aug_res r u x).symm,
        fun p t x => ULift.ext _ _ ((aug r p).degree t x)⟩
      retract := fun _ x => ULift.ext _ _ (Free.aug_base _ _ x.down)
      nonneg := fun p j hj _ hx => by
        have k := (light r hb hg p j _ hx).kill 0 (by omega)
        rw [cut] at k
        exact k
      vanish := fun _ _ _ z hz h =>
        vanish z hb hg _ hz fun p x => congrArg ULift.down (h p x) }

end Box.High
end OAI.NumberTheory.Langlands.Hyper
