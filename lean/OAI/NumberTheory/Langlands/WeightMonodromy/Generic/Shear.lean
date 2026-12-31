module

public import OAI.NumberTheory.Langlands.Rare
public import OAI.NumberTheory.Langlands.Exhibit
public import OAI.NumberTheory.Langlands.Equip
import OAI.NumberTheory.Langlands.Indep
import OAI.NumberTheory.Langlands.CAT0Sector

/-!
# Address shear

In a pair of registers, use data from the first to shear the second,
via `(a,u) ↦ (a,f(a)-u)`. We have a book identity

`(addr + shear addr) + (-addr) = peek`.

Here peek reads `f`. Also, an erasure whose hidden cells see only
boundedly many peek values moves little (short ramp).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

variable {A U Ω : Type} [Finite A] [Nonempty A]
  [AddCommGroup U] [Finite U]

def shearPerm (f : A → U) : Equiv.Perm (A × U) :=
  Function.Involutive.toPerm (fun x => (x.1, f x.1 - x.2)) (by intro x; simp)

variable (s : Exhibit (A × U) Ω) (f : A → U)

def shear := s.rot (shearPerm f)

omit [Finite A] [Nonempty A] [Finite U] in
theorem shear_code (x) :
    s.code (shear s f x) =
      (((s.code x).1.1, f (s.code x).1.1 - (s.code x).1.2), (s.code x).2) :=
  s.code.apply_symm_apply _

omit [Finite A] [Nonempty A] [Finite U] in
theorem shear_involutive : Function.Involutive (shear s f) :=
  fun x => s.code.injective (by rw [shear_code,shear_code]; simp)

variable [Finite Ω] [Nonempty Ω]

theorem shear_book (hf : Equip f)
    (r : Reading A) (hr : r.part = Partn.ofFun f) :
    ∃ j : Reading Ω,
      ∀ {X : Type*} [MetricSpace X] [Zero X] [CAT0Cone X] (B : Book Ω X),
        coneAdd (B s.right.full) (B (s.right.full.comap (shear s f))) = B j.point ∧
        coneAdd (B j.point) (B s.right.neg) = B (s.left.put r.point) := by
  let a := s.right.read ⊤
  let b := s.right.seen ⊥
  let c := a.comap (shear s f)
  let d := s.left.read r
  let u (x) := (s.code x).1.2
  let v (x) := f (s.code x).1.1
  have sa (x y) : a.part.same x y ↔ u x = u y := by rw [s.right.same_read]; rfl
  have sb (x y) : b.part.same x y ↔ (s.right.code x).2 = (s.right.code y).2 := by
    rw [s.right.same_seen]
    exact and_iff_right trivial
  have sc (x y) : c.part.same x y ↔ v x - u x = v y - u y := by
    change a.part.same (shear s f x) _ ↔ _
    rw [sa]
    simp [v,u,shear_code]
  have sd (x y) : d.part.same x y ↔ v x = v y := by rw [s.left.same_read, hr]; rfl
  have ab : a.Indep b :=
    .of_equip (f:=u) (g:=fun x => (s.right.code x).2) (.equiv s.right.code)
      (fun _ _ => (sa ..).mpr) (fun _ _ => (sb ..).mpr)
  have top : ab.symm.joint = ⊤ := by
    refine Reading.ext (Partn.ext (fun x y => ?_))
    rw [ab.symm.joint_part,Partn.same_sup,sa,sb]
    exact and_comm.trans (Prod.ext_iff.symm.trans s.right.code.injective.eq_iff)
  have le : d ≤ b := fun x y h =>
    (sd ..).mpr (congrArg (fun z : A × s.Extra => f z.1) ((sb ..).mp h))
  have eqp : Equip (fun x => (u x, v x - u x)) := by
    let e : Equiv.Perm (U × U) :=
      { toFun := fun (x,y) => (y,x-y)
        invFun := fun (y,z) => (z+y,y)
        left_inv := by intro x; simp
        right_inv := by intro x; simp }
    exact (Equip.equiv e).comp ((hf.prodMap (.equiv (Equiv.refl U))).comp
      (Equip.prod_fst.comp (.equiv s.code)))
  have ac : a.Indep c := .of_equip eqp
    (fun _ _ => (sa ..).mpr) (fun _ _ => (sc ..).mpr)
  have eq : ac.joint = (ab.mono le_rfl le).joint := by
    refine Reading.ext (Partn.ext (fun x y => ?_))
    rw [ac.joint_part,Reading.Indep.joint_part,Partn.same_sup,Partn.same_sup,sa,sc,sd]
    exact and_congr_right fun h => by simp [h]
  refine ⟨ac.joint,fun B => ⟨?_,?_⟩⟩
  · rw [Exhibit.full, ← Reading.point_top, ← Exhibit.point_read, ← Reading.point_comap]
    exact B.add_joint ac
  · rw [Exhibit.neg, ← Reading.negPoint_bot, ← Exhibit.negPoint_seen,
      ← Exhibit.point_read, eq, coneAdd_comm]
    exact B.negAdd_cancel _ top le

omit [Nonempty A] in
theorem shear_degree (r : Reading A) {D : ℕ}
    (small : ∀ a, (f '' r.part.cell a).ncard ≤ D) :
    let v := s.left.seen r
    v.degree (v.comap (shear s f)) ≤ D := by
  intro v
  let w := v.comap (shear s f)
  obtain ⟨x,hx⟩ := v.exists_degree w
  let c := s.code x
  let make (u : U) := w.part.label
    ((shear s f).symm (s.code.symm ((c.1.1, u - c.1.2), c.2)))
  rw [hx]
  refine (Set.ncard_le_ncard (t:=make '' (f '' r.part.cell c.1.1)) ?_).trans
    ((Set.ncard_image_le (by toFinite_tac)).trans (small _))
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨same,eq⟩ := (s.left.same_seen ..).mp hy
  refine ⟨_,⟨_,same,rfl⟩,Partn.label_eq.mpr ?_⟩
  change v.part.same (shear s f _) (shear s f _)
  rw [Equiv.apply_symm_apply,s.left.same_seen]
  change r.part.same (s.code _).1.1 (s.code _).1.1 ∧
    ((s.code _).1.2,(s.code _).2) = ((s.code _).1.2,(s.code _).2)
  rw [Equiv.apply_symm_apply,shear_code]
  obtain ⟨eu,e⟩ := Prod.ext_iff.mp eq
  change c.1.2 = (s.code y).1.2 at eu
  exact ⟨same,Prod.ext (congrArg (_ - ·) eu) e⟩

def pad {T : Type} (B : Type) [Finite B] [Nonempty B] (t : Exhibit T Ω) :
    Exhibit T (Ω × B) :=
  (⟨B,Equiv.refl _⟩ : Exhibit Ω (Ω × B)).comp t

omit [Nonempty A] in
theorem shear_ramp (r : Reading A) {D : ℕ}
    (small : ∀ a, (f '' r.part.cell a).ncard ≤ D)
    (B : Type) [Finite B] [Nonempty B] (card : Nat.card B = 2*D) :
    let t := pad B s
    let v := t.left.seen r
    Reading.Ramp (Real.log (2*D : ℕ)) (v.comap (shear t f)) v 8 := by
  intro t v
  have ev : v = (s.left.seen r).prod ⊤ := by
    refine Reading.ext (Partn.ext (fun x y => ?_))
    change _ ↔ (s.left.seen r).part.same x.1 y.1 ∧ x.2 = y.2
    rw [t.left.same_seen,s.left.same_seen]
    let a := s.code x.1
    let b := s.code y.1
    change r.part.same a.1.1 b.1.1 ∧
      (a.1.2,a.2,x.2) = (b.1.2,b.2,y.2) ↔
      (r.part.same a.1.1 b.1.1 ∧ (a.1.2,a.2) = (b.1.2,b.2)) ∧ _
    simp [and_assoc]
  have es : shear t f = Equiv.prodCongr (shear s f) (Equiv.refl B) :=
    Equiv.ext (fun _ => rfl)
  rw [ev,es]
  exact Reading.ramp_padded _ _ (shear_involutive s f) (shear_degree s f r small) card

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
