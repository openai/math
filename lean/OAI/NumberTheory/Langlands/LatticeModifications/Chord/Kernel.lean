module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Mesh

/-! # Acyclic long-edge feedback in chord diagram Hom -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

open CategoryTheory DG

variable {D : DGCat} {x y : Diag shape D} {n : ℤ}

namespace Kernel
open Diag

abbrev C (x y : Diag shape D) := (shape ⤇ D).hom x y

def V (i) : Chain (C x y) (D.hom (x.ob i) (y.ob i)) := (vert D i).map
def U (s : Seg) : C x y →ₗ[ℚ] D.hom (x.ob s.l) (y.ob s.r) := eval.flip (u s)
def W (s : Seg) : C x y →ₗ[ℚ] D.hom (x.ob s.l) (y.ob s.r) := eval.flip (w s)

theorem ext {a b : C x y} (vt : ∀ i, V i a = V i b)
    (ut : ∀ s, U s a = U s b) (wt : ∀ s, W s a = W s b) : a = b :=
  co.injective (co_ext vt ut wt)

theorem make (t : ∀ i, D.hom (x.ob i) (y.ob i)) (e f : Coords x.ob y.ob)
    (ht : ∀ i, Deg n (t i)) (he : ∀ s, Deg (n-1) (e s)) (hf : ∀ s, Deg (n-2) (f s)) :
    ∃ a : C x y, Deg n a ∧
      (∀ i, V i a = t i) ∧ (∀ s, U s a = e s) ∧ (∀ s, W s a = f s) := by
  obtain ⟨a,h⟩ := mk_co t e f ht he hf
  exact ⟨co.symm a,h⟩

variable {a : C x y} (ha : Deg n a)
include ha


theorem deg_U (s) : Deg (n-1) (U s a) := deg_eval ha (edge_arrow s).deg
theorem deg_W (s) : Deg (n-2) (W s a) := deg_eval ha (deg_w s)

theorem d_U (s) : U s ((C x y).d a) =
    (D.hom _ _).d (U s a) + sign n • D.comp (stepZ y s).1 (V s.l a) -
      sign n • D.comp (V s.r a) (stepZ x s).1 :=
  eval_d_arrow ha (edge_arrow s)

variable (z : ∀ i, V i a = 0)
include z

theorem d_U₀ (s) : U s ((C x y).d a) = (D.hom _ _).d (U s a) := by
  rw [d_U ha,z,z,map_zero,map_zero,LinearMap.zero_apply,smul_zero,add_zero,sub_zero]

theorem d_W (s) : W s ((C x y).d a) =
    (D.hom _ _).d (W s a) + sign n •
      (D.comp (stepZ y s.R).1 (U s.L a) + D.comp (U s.R a) (stepZ x s.L).1 - U s a) := by
  change eval ((shape ⤇ D).hom x y |>.d a) (w s) = _
  have h i : Shape.val (co a) (v i) = 0 := z i
  rw [eval_d ha,d_w,cross_w,cross_w,val_v,val_v,h,h,map_zero,map_zero,map_zero,map_zero,
    LinearMap.zero_apply,LinearMap.zero_apply,zero_add,zero_add,zero_add,sign_one,
    neg_smul,one_smul,smul_neg,sub_neg_eq_add,smul_sub,smul_add,
    add_assoc,sub_add_eq_add_sub,add_sub_assoc]
  rfl


variable (dz : (C x y).d a = 0) (d : Mesh) (short : ∀ s, d.near s → U s a = 0)
include dz short

theorem short_closed (s) (h : d.near s) : (D.hom _ _).d (W s a) = 0 := by
  have h1 := d_W ha z s
  rw [dz,map_zero,short _ h,short _ (d.left s h),short _ (d.right s h),map_zero,map_zero,
    LinearMap.zero_apply,add_zero,sub_zero,smul_zero,add_zero] at h1
  exact h1.symm

theorem eq_zero (wz : ∀ s, W s a = 0) : a = 0 := by
  have all (s) : U s a = 0 := by
    refine d.induction s short ?_
    intro t _ l r
    have h := d_W ha z t
    rw [dz,map_zero,wz,map_zero,l,r,map_zero,map_zero,LinearMap.zero_apply,
      add_zero,zero_add,zero_sub] at h
    have k := congrArg (fun x => sign n • x) h.symm
    simpa [smul_smul] using k
  exact ext (fun i => by rw [z,map_zero]) (fun s => by rw [all,map_zero])
    (fun s => by rw [wz,map_zero])

omit ha z dz short


/-- After prescribing desired residual, the long-edge coefficients
can be solved out from half-gap information. -/
theorem feedback (n : ℤ) (r : Coords x.ob y.ob)
    (dr : ∀ s, Deg n (r s)) (h : ∀ s, d.near s → r s = 0) :
    ∃ p : Coords x.ob y.ob, (∀ s, Deg n (p s)) ∧ (∀ s, d.near s → p s = 0) ∧
      ∀ s, p s = D.comp (stepZ y s.R).1 (p s.L) + D.comp (p s.R) (stepZ x s.L).1 - r s := by
  let A (s : Seg) := {t : D.hom (x.ob s.l) (y.ob s.r) // Deg n t}
  let g (s : Seg) (l : A s.L) (m : A s.R) : A s :=
    ⟨D.comp (stepZ y s.R).1 l.1 + D.comp m.1 (stepZ x s.L).1 - r s, Deg.sub
      (Deg.add (by simpa using D.comp_deg (stepZ y s.R).2.1 l.2)
        (by simpa using D.comp_deg m.2 (stepZ x s.L).2.1)) (dr s)⟩
  obtain ⟨p,hp,k⟩ := d.fill (X := A) (fun _ _ => ⟨0,Deg.zero ..⟩) (fun s _ => g s)
  refine ⟨fun s => (p s).1,fun s => (p s).2,fun s t => congrArg Subtype.val (hp s t),?_⟩
  intro s
  by_cases n : d.near s
  · dsimp only
    rw [hp s n,hp _ (d.left s n),hp _ (d.right s n),h s n]
    simp
  · exact congrArg Subtype.val (k s n)


theorem solve_w {a : C x y} (ha : Deg (n+1) a) (z : ∀ i, V i a = 0)
    (dz : (C x y).d a = 0) (short : ∀ s, d.near s → U s a = 0)
    (k : Coords x.ob y.ob) (dk : ∀ s, Deg (n-2) (k s))
    (w : ∀ s, d.near s → (D.hom _ _).d (k s) = W s a) :
    ∃ b : C x y, Deg n b ∧ (∀ i, V i b = 0) ∧ (C x y).d b = a := by
  let r : Coords x.ob y.ob := fun s => sign n • (W s a - (D.hom _ _).d (k s))
  have dr (s) : Deg (n-1) (r s) := by
    have u := deg_W ha s
    have v := (dk s).d
    rw [show n+1-2 = n-1 by omega] at u
    rw [show n-2+1 = n-1 by omega] at v
    exact (u.sub v).smul _
  obtain ⟨p,dp,hp,e⟩ := feedback d _ r dr (fun s h => by dsimp [r]; rw [w s h,sub_self,smul_zero])
  obtain ⟨b,hb,v,l,t⟩ := make (fun _ => 0) p k (fun _ => Deg.zero ..) dp dk
  refine ⟨b,hb,v,sub_eq_zero.mp ?_⟩
  apply eq_zero (hb.d.sub ha) _ _ d

  · intro s h; rw [map_sub,d_U₀ hb v,l,hp s h,short s h,map_zero,sub_self]
  · intro s
    rw [map_sub,d_W hb v,t,l,l,l,e s,sub_sub_cancel]
    dsimp [r]
    rw [smul_smul,show sign n * sign n = 1 by simp,one_smul,add_sub_cancel,sub_self]
  · intro i; rw [map_sub,← Chain.d,v,z,map_zero,sub_self]
  · rw [map_sub,Ch.dd,dz,sub_self]

def Gap (d : Mesh) (x y : Diag shape D) (n : ℤ) : Prop :=
  ∀ s, d.near s → Subsingleton ((D.hom (x.ob s.l) (y.ob s.r)).H n)

theorem primitive {A : Ch} {p q : ℤ} (h : Subsingleton (A.H p)) {x : A} (hx : Deg p x)
    (dx : A.d x = 0) (e : p-1 = q) : ∃ z, Deg q z ∧ A.d z = x := by
  obtain ⟨z,hz,dz⟩ : (⟨x,hx,dx⟩ : A.cycles p) - 0 ∈ A.boundaries p :=
    (Submodule.Quotient.eq _).mp (h.elim _ _)
  exact ⟨z,e ▸ hz,by simpa using dz⟩

theorem solve_short {a : C x y} (ha : Deg (n+1) a) (z : ∀ i, V i a = 0)
    (dz : (C x y).d a = 0) (short : ∀ s, d.near s → U s a = 0)
    (gap : Gap d x y (n-1)) :
    ∃ b : C x y, Deg n b ∧ (∀ i, V i b = 0) ∧ (C x y).d b = a := by
  have h (s) : ∃ k, Deg (n-2) k ∧ (d.near s → (D.hom _ _).d k = W s a) := by
    by_cases hs : d.near s
    · have hw := deg_W ha s
      rw [show n+1-2 = n-1 by omega] at hw
      obtain ⟨k,hk,e⟩ := primitive (gap s hs) hw (short_closed ha z dz d short s hs)
        (show n-1-1=n-2 by omega)
      exact ⟨k,hk,fun _ => e⟩
    · exact ⟨0,Deg.zero ..,fun h => (hs h).elim⟩
  choose k dk w using h
  exact solve_w d ha z dz short k dk w

theorem solve {a : C x y} (ha : Deg (n+1) a) (z : ∀ i, V i a = 0)
    (dz : (C x y).d a = 0) (gap : Gap d x y (n-1))
    (edge : ∀ s, d.near s → ∃ e, Deg (n-1) e ∧ (D.hom _ _).d e = U s a) :
    ∃ b : C x y, Deg n b ∧ (∀ i, V i b = 0) ∧ (C x y).d b = a := by
  have h (s) : ∃ e, Deg (n-1) e ∧ (d.near s → (D.hom _ _).d e = U s a) := by
    by_cases hs : d.near s
    · obtain ⟨e,he,w⟩ := edge s hs
      exact ⟨e,he,fun _ => w⟩
    · exact ⟨0,Deg.zero ..,fun t => (hs t).elim⟩
  choose e he w using h
  obtain ⟨b,hb,v,u,-⟩ := make (fun _ => 0) e (fun _ => 0)
    (fun _ => Deg.zero ..) he (fun _ => Deg.zero ..)
  obtain ⟨c,hc,t,eqn⟩ := solve_short d (ha.sub hb.d)
    (fun _ => by rw [map_sub,z,← Chain.d,v,map_zero,sub_self])
    (by rw [map_sub,dz,Ch.dd,sub_self])
    (fun s hs => by rw [map_sub,d_U₀ hb v,u,w s hs,sub_self]) gap
  exact ⟨c+b,hc.add hb,fun i => by rw [map_add,v,t,add_zero],
    by rw [map_add,eqn,sub_add_cancel]⟩

theorem solve_gap {a : C x y} (ha : Deg (n+1) a) (z : ∀ i, V i a = 0)
    (dz : (C x y).d a = 0) (gap : Gap d x y (n-1)) (gap' : Gap d x y n) :
    ∃ b : C x y, Deg n b ∧ (∀ i, V i b = 0) ∧ (C x y).d b = a := by
  refine solve d ha z dz gap (fun s hs => primitive (gap' s hs) (by simpa using deg_U ha s) ?_ rfl)
  rw [← d_U₀ ha z,dz,map_zero]

theorem full (gap : Gap d x y (-1))
    (u : ∀ i, x.ob i ⟶ y.ob i)
    (e : ∀ s : Seg, d.near s → step x s ≫ u s.r = u s.l ≫ step y s) :
    ∃ f : x ⟶ y, ∀ i, (vert D i).h.map f = u i := by
  let t i := D.zrep (u i)
  obtain ⟨a,ha,v,w,-⟩ := make (fun i => (t i).1) (fun _ => 0) (fun _ => 0)
    (fun i => (t i).2.1) (fun _ => Deg.zero ..) (fun _ => Deg.zero ..)
  have h (s) (k : d.near s) :
      ∃ z, Deg (0-1) z ∧ (D.hom _ _).d z = U s ((C x y).d a) := by
    rw [d_U ha,w,v,v,map_zero,zero_add,sign_zero,one_smul,one_smul]
    apply (D.π_eq_iff (f := D.zcomp (stepZ y s) (t s.l)) (g := D.zcomp (t s.r) (stepZ x s))).mp
    rw [D.π_zcomp,D.π_zcomp]
    simpa [t,step,DGCat.Obj.arm,stepZ] using (e s k).symm
  obtain ⟨b,hb,z,w⟩ := solve d ha.d
    (fun i => by rw [← Chain.d,v]; exact (t i).2.2) (Ch.dd ..) gap h
  let f : (shape ⤇ D).Z x y := ⟨a-b,ha.sub hb,by change (C x y).d _ = 0; rw [map_sub,w,sub_self]⟩
  refine ⟨(shape ⤇ D).π f,fun i => ?_⟩
  have j : (vert D i).zmap f = t i := Subtype.ext (by
    change V i (a-b) = _
    rw [map_sub,z,v,sub_zero])
  exact ((vert D i).h_map_π _).trans ((congrArg D.π j).trans (D.π_zrep _))

theorem faithful (gap : Gap d x y (-2)) (gap' : Gap d x y (-1))
    {f g : x ⟶ y} (h : ∀ i, (vert D i).h.map f = (vert D i).h.map g) : f = g := by
  obtain ⟨a,rfl⟩ := (shape ⤇ D).π_surjective f
  obtain ⟨b,rfl⟩ := (shape ⤇ D).π_surjective g
  apply (shape ⤇ D).π_eq_iff.mpr
  have vi (i) : ∃ z, Deg (-1) z ∧ (D.hom _ _).d z = V i a.1 - V i b.1 :=
    D.π_eq_iff.mp ((vert D i).h_map_π a |>.symm.trans ((h i).trans ((vert D i).h_map_π b)))
  choose v dv w using vi
  obtain ⟨c,hc,e,-⟩ := make v (fun _ => 0) (fun _ => 0) dv
    (fun _ => Deg.zero ..) (fun _ => Deg.zero ..)
  have dc : (C x y).d (a.1 - b.1 - (C x y).d c) = 0 := by
    rw [map_sub,map_sub]
    erw [a.2.2,b.2.2]
    rw [Ch.dd,sub_self,sub_self]
  obtain ⟨r,k,-,l⟩ := solve_gap d (x := x) (y := y) (n := -1) (a := a.1 - b.1 - (C x y).d c)
    ((a.2.1.sub b.2.1).sub hc.d)
    (fun i => by rw [map_sub,map_sub,← Chain.d,e,w,sub_self]) dc gap gap'

  exact ⟨r+c,k.add hc,by change (C x y).d _ = _; rw [map_add,l,sub_add_cancel]⟩

end Kernel
end OAI.NumberTheory.Langlands.LatticeModifications.Chord
