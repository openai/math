module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Facet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

namespace Facet

/-! A tiny presentation trick. -/

variable {M : Type} [Monoid M]

structure Law (U J : M) : Prop where
  cube : U ^ 3 = 1
  sq : J ^ 2 = 1
  eight : (U * J)^8 = 1
  braid : let T := U * J; let S := U * T * U; S * T = T^3 * S

lemma law : Law u j := ⟨u_cube, j_sq, by decide, by decide⟩

private abbrev Box := Fin 3 × Fin 8 × Fin 2

private lemma shorten {x : M} {n : ℕ} (hn : 0 < n) (h : x^n = 1) (m : ℕ) :
    ∃ i : Fin n, x^i.val = x^m :=
  ⟨⟨m % n,Nat.mod_lt _ hn⟩, (show x^(m%n) = x^(m%n+n*(m/n)) by
    rw [pow_add,pow_mul,h,one_pow,mul_one]).trans (by rw [Nat.mod_add_div])⟩

private lemma compact {U J : M} (h : Law U J) :
    ∃ f : (Submonoid.closure {U,J}) → Box, Function.Injective f := by
  let T := U * J
  let S := U * T * U
  have huit : T^8 = 1 := h.eight
  have eu : U^2 * U = 1 := by rw [← pow_succ,h.cube]
  have jj : J * J = 1 := by rw [← pow_two,h.sq]
  have ju2 : J * U^2 = T^7 := by
    have p : J * U^2 * T = 1 := by rw [show T = U * J from rfl,
      ← mul_assoc,mul_assoc J _ U,eu,mul_one,jj]
    rw [← mul_one (J * U^2),← huit,pow_succ' T,← mul_assoc,p,one_mul]
  have id : U^2 * T = J := by unfold T; rw [← mul_assoc,eu,one_mul]
  have ju : U * S = J * U := by unfold S; rw [← mul_assoc,← mul_assoc,← pow_two,id]
  have ss : S^2 = 1 := by
    have a : U * S^2 = U := by
      rw [pow_two,← mul_assoc,ju,mul_assoc,ju,← mul_assoc,jj,one_mul]
    rw [← one_mul (S^2),← eu,mul_assoc,a]
  have st (n : ℕ) : S * T^n = T^(3*n) * S := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,← mul_assoc,ih,mul_assoc,
        show S * T = T^3 * S from h.braid, Nat.mul_succ,pow_add,mul_assoc]
  let f : Box → M := fun r ↦ U^r.1.val * (T^r.2.1.val * S^r.2.2.val)
  have mem (i n m : ℕ) : U^i * (T^n * S^m) ∈ Set.range f := by
    obtain ⟨a,e⟩ := shorten (by decide) h.cube i
    obtain ⟨b,d⟩ := shorten (by decide) huit n
    obtain ⟨c,w⟩ := shorten (by decide) ss m
    exact ⟨(a,b,c),by rw [← e,← d,← w]⟩
  have contains (x) (hx : x ∈ Submonoid.closure {U,J}) : x ∈ Set.range f := by
    induction hx using Submonoid.closure_induction_left with
    | one => simpa using mem 0 0 0
    | mul_left x hx y _ ih =>
      obtain ⟨⟨i,n,m⟩,rfl⟩ := ih
      change x * (U^i.val * (T^n.val * S^m.val)) ∈ _
      rw [← mul_assoc]
      rcases hx with rfl|(h : x = J)
      · rw [← pow_succ']
        exact mem ..
      rw [h]
      rcases show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 by omega with g|g|g
      · rw [g,pow_zero,mul_one,← id,mul_assoc,← mul_assoc T,← pow_succ']
        exact mem ..
      · rw [g,pow_one,← ju,mul_assoc,← mul_assoc S,st,mul_assoc _ S,← pow_succ']
        simpa only [pow_one] using mem 1 (3*n.val) (m.val+1)
      · rw [g,ju2,← mul_assoc,← pow_add]
        simpa only [pow_zero,one_mul] using mem 0 (7+n.val) m.val
  choose g e using show ∀ x : (Submonoid.closure {U,J}), ∃ r, f r = x.val from
    fun x ↦ contains x x.property
  exact ⟨g, fun a b p ↦ Subtype.ext (by rw [← e,← e,p])⟩

lemma walk {P : G → Prop} (one : P 1) (mul : ∀ x y, P x → P y → P (x*y))
    (U : P u) (J : P j) (g : G) : P g := by
  let D : Submonoid G := { carrier := {x | P x}, one_mem' := one, mul_mem' := mul _ _ }
  have inv {x} (h : x ∈ D) : x⁻¹ ∈ D := by
    have e : x^(orderOf x - 1) = x⁻¹ := by
      apply mul_right_cancel (b := x)
      rw [inv_mul_cancel, ← pow_succ,
        Nat.sub_add_cancel (orderOf_pos x),pow_orderOf_eq_one]
    rw [← e]
    exact D.pow_mem h _
  exact generated { D with inv_mem' := inv } U J g

lemma Law.produce {U J : M} (h : Law U J) : ∃ f : G →* M, f u = U ∧ f j = J := by
  have p : Law (u,U) (j,J) :=
    ⟨Prod.ext law.cube h.cube,Prod.ext law.sq h.sq,
      Prod.ext law.eight h.eight,Prod.ext law.braid h.braid⟩
  let D := Submonoid.closure {(u,U),(j,J)}
  obtain ⟨g,hg⟩ := compact p
  let f : D →* G := (MonoidHom.fst ..).comp D.subtype
  have du : (u,U) ∈ D := Submonoid.subset_closure (by simp)
  have dj : (j,J) ∈ D := Submonoid.subset_closure (by simp)
  have sur : Function.Surjective f :=
    walk (P := (· ∈ MonoidHom.mrange f)) (one_mem _) (fun _ _ ↦ mul_mem)
      ⟨⟨_,du⟩,rfl⟩ ⟨⟨_,dj⟩,rfl⟩
  have : Finite D := Finite.of_injective g hg
  have eq : Nat.card D = Nat.card G := le_antisymm
    ((Nat.card_le_card_of_injective g hg).trans (by
      rw [Nat.card_eq_fintype_card (α := G),card]
      simp [Box]))
    (Nat.card_le_card_of_surjective _ sur)
  have inj : Function.Injective f := (Finite.injective_iff_surjective_of_equiv
    (Finite.card_eq.mp eq).some).mpr sur
  let e := MulEquiv.ofBijective f ⟨inj,sur⟩
  let r := ((MonoidHom.snd ..).comp D.subtype).comp e.symm.toMonoidHom
  have value (x : D) : r (e x) = x.val.2 := by
    change (e.symm (e x)).val.2 = _
    rw [MulEquiv.symm_apply_apply]
  exact ⟨r,value ⟨_,du⟩,value ⟨_,dj⟩⟩

open Gal
open scoped Matrix
open PadicInt

private lemma r_ex : ∃ y : ℤ_[trio], toZMod y = 1 ∧ y^2 = -2 :=
  trio_sqrt (by rw [map_neg,map_ofNat]; decide)

@[no_expose] def jaw := r_ex.choose
lemma jaw_sq : jaw^2 = -2 := r_ex.choose_spec.2

private def vu : Mat ℤ_[trio] := !![0,-1; 1,-1]
private def vj : Mat ℤ_[trio] := !![-1,1-jaw; 0,1]

private lemma vt : vu * vj = !![0,-1; -1,-jaw] := by
  rw [vu,vj,Matrix.mul_fin_two]; ring_nf

private lemma vt2 : (vu * vj)^2 = !![1,jaw; jaw,-1] := by
  rw [pow_two,vt,Matrix.mul_fin_two]
  ring_nf; rw [jaw_sq]; ring_nf

private lemma vt3 : (vu * vj)^3 = !![-jaw,1; 1,0] := by
  rw [pow_succ,vt2,vt,Matrix.mul_fin_two]
  ring_nf; rw [jaw_sq]; ring_nf

private lemma vt4 : (vu * vj)^4 = -1 := by
  rw [pow_succ,vt3,vt,Matrix.mul_fin_two,Matrix.one_fin_two]
  simp

private lemma law_lift : Law vu vj where
  cube := by
    rw [pow_succ,pow_two,vu,Matrix.mul_fin_two,Matrix.mul_fin_two,Matrix.one_fin_two]; ring_nf
  sq := by rw [pow_two,vj,Matrix.mul_fin_two,Matrix.one_fin_two]; simp
  eight := by rw [show 8 = 4 + 4 from rfl,pow_add,vt4]; simp
  braid := by
    dsimp only
    rw [vt3,vt,vu]
    simp only [Matrix.mul_fin_two]; ring_nf; rw [jaw_sq]; ring_nf

@[no_expose] def satin : G →* Mat ℤ_[trio] := law_lift.produce.choose

lemma satin_u : satin u = !![0,-1; 1,-1] := law_lift.produce.choose_spec.1
lemma satin_j : satin j = !![-1,1-jaw; 0,1] := law_lift.produce.choose_spec.2

private lemma satin_t' : satin t = vu * vj := by rw [t,map_mul,satin_u,satin_j]; rfl

lemma satin_t : satin t = !![0,-1; -1,-jaw] := satin_t'.trans vt
lemma satin_t2 : satin (t^2) = !![1,jaw; jaw,-1] := by rw [map_pow,satin_t',vt2]
lemma satin_z : satin z = -1 := by rw [← t_four,map_pow,satin_t',vt4]

lemma map_small {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (a b c d) :
    f.mapMatrix !![a,b; c,d] = !![f a,f b; f c,f d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma satin_red (g) : toZMod.mapMatrix (satin g) = g.val := by
  induction g using walk with
  | one => simp
  | mul x y hx hy => rw [map_mul,map_mul,hx,hy,Units.val_mul]
  | U => rw [satin_u,map_small,map_zero,map_neg,map_one]; rfl
  | J =>
    rw [satin_j,map_small,map_neg,map_sub,map_zero,map_one,
      show toZMod jaw = 1 from r_ex.choose_spec.1,sub_self]; rfl

lemma satin_inj : Function.Injective satin := fun x y e ↦
  Units.ext (by rw [← satin_red,e,satin_red])

lemma satin_det (g) : (satin g).det = tee g.val.det := by
  induction g using walk with
  | one => simp
  | mul x y hx hy =>
    rw [map_mul,Matrix.det_mul,hx,hy,Units.val_mul,Matrix.det_mul,map_mul,Int.cast_mul]
  | U =>
    rw [show u.val.det = 1 by rw [Matrix.det_fin_two]; decide,satin_u]
    simp
  | J =>
    rw [show j.val.det = -1 by rw [Matrix.det_fin_two]; decide,satin_j]
    simp
