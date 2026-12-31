module

public import OAI.NumberTheory.Langlands.EN.Tag
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.SignalBasic
import OAI.NumberTheory.Langlands.EN.Defect

/-!
# Grade splitting and refinement
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.ShellProof
open Compression EN ALab Lab

variable {A L Q L' : ALab finiteKit}

lemma flagP (p : L.Hom Q) (h : Function.Surjective p) :
    ∃ A, ∃ f : Flag A L Q, f.p = p := by
  choose s hs using h
  refine ⟨.ofFinite p.addHom.ker, {
    i := ⟨p.addHom.ker.subtype, Lab.isMap_finiteKit ..⟩
    p
    σ := ⟨s, Lab.isMap_finiteKit ..⟩
    injective := Subtype.val_injective
    exact' := fun x => ⟨fun h => ⟨⟨x,h⟩, rfl⟩, ?_⟩
    sec := hs
  }, rfl⟩
  rintro ⟨a,rfl⟩; exact a.prop

lemma flagI (i : A.Hom L) (h : Function.Injective i) :
    ∃ Q, ∃ f : Flag A L Q, f.i = i := by
  let R := i.addHom.range
  let p := QuotientAddGroup.mk' R
  choose s hs using QuotientAddGroup.mk'_surjective R
  refine ⟨.ofFinite (L ⧸ R), {
    i
    p := ⟨p, Lab.isMap_finiteKit ..⟩
    σ := ⟨s, Lab.isMap_finiteKit ..⟩
    injective := h
    exact' := fun x => QuotientAddGroup.eq_zero_iff x
    sec := hs
  }, rfl⟩

variable {H : Geo finiteKit} {t : ℝ} {ι B : Type} [AddCommGroup B]

@[expose] def Between (a : Bool → Em H L) (x : Em H L) : Prop :=
  a false ≤ x ∧ x ≤ a true

@[expose] def Transfer (J : Mark ι B L) (K : Mark ι B L') (t : ℝ)
    (a : Bool → Em H L) (b : Bool → Em H L') : Prop :=
  ∀ x, Between a x → ∃ y, Between b y ∧ Refines J K t x.state y.state

lemma Transfer.trans {J : Mark ι B L} {K : Mark ι B L'} {R : Mark ι B A}
    {a : Bool → Em H L} {b : Bool → Em H L'} {c : Bool → Em H A}
    (h : Transfer J K t a b) (h' : Transfer K R t b c) : Transfer J R t a c := by
  intro x hx
  obtain ⟨y,b,r⟩ := h x hx
  obtain ⟨z,c,r'⟩ := h' y b
  exact ⟨z,c,r.trans r'⟩

lemma Transfer.const {J : Mark ι B L} {K : Mark ι B L'}
    {x : Em H L} {y : Em H L'}
    (h : Transfer J K t (fun _ => x) (fun _ => y)) : Refines J K t x.state y.state := by
  obtain ⟨z,⟨a,b⟩,r⟩ := h x ⟨le_rfl,le_rfl⟩
  cases a.antisymm b; exact r

lemma lon_le {x y : Em H L} (h : x ≤ y) : lon x.state ≤ lon y.state :=
  (Em.le_def.mp h).lon_le

private lemma two {x y : Em H L} {a b : Em H L'} (h : x ≤ y) (g : a ≤ b)
    (e : lon y.state + lon b.state ≤ lon x.state + lon a.state) : y = x ∧ b = a :=
  ⟨Em.ext ((Em.le_def.mp h).eq_of_lon y.capped x.capped (by linarith [lon_le g])),
   Em.ext ((Em.le_def.mp g).eq_of_lon b.capped a.capped (by linarith [lon_le h]))⟩

variable [Control H] [Split H] [EmPaddingTheorem]

lemma transferP {J : Mark ι B L} {K : Mark ι B Q}
    {a : Bool → Em H L} {b : Bool → Em H Q}
    (p : L.Hom Q) (hp : Function.Surjective p)
    (vj : J.Valid) (le : K.J = J.J)
    (digit : ∀ j : K.J, p (J.digit ⟨j,le.le j.prop⟩) = K.digit j)
    (low : ∀ i, Em.c H L 0 ≤ a i)
    (emit : ∀ i, Emit Q p.toMap (a i).state (b i).state)
    (len : ∀ i, lon (a i).state ≤ lon (b i).state) :
    Transfer J K t a b := by
  obtain ⟨A,f,rfl⟩ := flagP p hp
  have grades i : (a i).quot f = b i ∧ (a i).ker f = Em.c H A 0 := by
    apply two ((Em.le_quot _).mpr (emit i)) (Em.c_le_ker _ (low i))
    rw [Em.lon_quot_add_ker, Em.state_c, lon_anchor, zero_mul, add_zero]
    exact len i
  intro x hx
  have lo := (low _).trans hx.1
  obtain ⟨w,hw,_,hw'⟩ := EmPaddingTheorem.sandwich f (Em.c_le_quot _ lo) le_rfl
  obtain ⟨wq,wk⟩ := Em.quot_ker_of_push _ _ _ _ hw
  have eq : w = x := Em.eq_of_le_of_grades f (hw' x lo le_rfl) wq.ge
    (((Em.ker_mono _ hx.2).trans (grades _).2.le).trans wk.ge)
  subst w
  refine ⟨x.quot f, ⟨(grades _).1.ge.trans (Em.quot_mono _ hx.1),
      (Em.quot_mono _ hx.2).trans (grades _).1.le⟩, le.le, ?_, ?_⟩
  · intro j hj
    obtain ⟨m,z⟩ := J.mem_J0.mp hj
    exact K.mem_J0.mpr ⟨le.ge m, by rw [← digit, z, map_zero]⟩
  · refine ⟨_, _, f.coord.trans (Gate.unitProd _).symm, ⟨?_,?_⟩, ?_⟩
    · intro c c'
      constructor
      · rintro -
        obtain ⟨j,hj⟩ := vj.surj (c - c')
        refine ⟨j,le.ge j.prop,?_⟩
        rw [J.catalyst_q _ j.prop,hj,add_sub_cancel]
      · exact fun _ => rfl
    · intro (c : L) j
      rw [J.catalyst_q _ (le.le j.prop)]
      change (f.coord (c + _)).1 = (f.coord c).1 + _
      rw [f.coord_fst, f.coord_fst, map_add, digit]
    · rw [push_trans, push_unitProd_symm, hw, Em.state_c, anchor_zero]
      exact congrArg (· ⊗ₑ _) (Subsingleton.elim ..)

lemma transferI {J : Mark ι B L} {K : Mark ι B A}
    {a : Bool → Em H L} {b : Bool → Em H A}
    (i : A.Hom L) (hi : Function.Injective i)
    (vk : K.Valid) (le : K.J ≤ J.J) (period : J.J0 ≤ K.J0)
    (digit : ∀ j : K.J, i (K.digit j) = J.digit ⟨j,le j.prop⟩)
    (high : ∀ j, a j ≤ Em.c H L t)
    (emit : ∀ j, Emit L i.toMap (b j).state (a j).state)
    (len : ∀ j, t * (rate H L.lab - rate H A.lab) + lon (b j).state ≤ lon (a j).state) :
    Transfer J K t a b := by
  obtain ⟨Q,f,rfl⟩ := flagI i hi
  have grades j : Em.c H Q t = (a j).quot f ∧ b j = (a j).ker f := by
    apply two (Em.quot_le_c _ (high j)) ((Em.ker_le _).mpr (emit j))
    specialize len j
    rw [rate_gate H f.coord, rate_prod, add_sub_cancel_right] at len
    rwa [Em.lon_quot_add_ker, Em.state_c, lon_anchor]
  intro x hx
  have hi := hx.2.trans (high _)
  obtain ⟨w,hw,hw',_⟩ := EmPaddingTheorem.sandwich f le_rfl (Em.ker_le_c _ hi)
  obtain ⟨wq,wk⟩ := Em.quot_ker_of_push _ _ _ _ hw
  have eq : x = w := Em.eq_of_le_of_grades f (hw' x hi le_rfl)
    (wq.le.trans ((grades _).1.le.trans (Em.quot_mono _ hx.1))) wk.le
  subst w
  refine ⟨x.ker f, ⟨(grades _).2.le.trans (Em.ker_mono _ hx.1),
      (Em.ker_mono _ hx.2).trans (grades _).2.ge⟩, le, period, ?_⟩
  have dig (j : K.J) : J.catalyst.q j = f.i (K.digit j) := by
    rw [digit, J.catalyst_q _ (le j.prop)]
  refine ⟨_, _, f.coord.trans ((Gate.refl _).prod (Gate.prodUnit _).symm), ⟨?_,?_⟩, ?_⟩
  · intro c c'
    change (f.coord c).1 = (f.coord c').1 ↔ _
    erw [f.coord_fst, f.coord_fst, ← sub_eq_zero, ← map_sub, f.exact']
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨j,rfl⟩ := vk.surj a
      exact ⟨j,j.prop,by rw [dig,ha]; exact (add_sub_cancel ..).symm⟩
    · rintro ⟨j,m,rfl⟩
      exact ⟨K.digit ⟨j,m⟩,by rw [← dig]; exact (add_sub_cancel_left ..).symm⟩
  · intro (c : L) j
    rw [dig]
    change (f.coord (c + _)).2 = _
    rw [f.coord_add_i]; rfl
  · rw [push_trans, hw, push_prod, push_refl, push_prodUnit_symm, Em.state_c]

end OAI.NumberTheory.Langlands.LatticeModifications.ShellProof
