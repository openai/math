module
public import OAI.NumberTheory.RankCircuits.XL.DL.Labels

/-!
# Cells and companion matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.DL
open Nat (Primes)
open Module Auto Auto.GL2 Finset


variable {q : Primes}

def Scalar (X : G q) : Prop := ∃ s, X = scalar s

variable {X Y : G q}

theorem not_scalar (h : X.c ≠ 0) : ¬ Scalar X := by
  rintro ⟨s,rfl⟩
  exact h rfl

def companion (l : Key q) : G q :=
  ⟨0,-(l.2 : k q),1,l.1,by simp⟩

theorem companion_conj (h : ¬ Scalar X) : IsConj (companion (key X)) X := by
  have found : ∃ r s, r * (X.c * r + X.d * s) - (X.a * r + X.b * s) * s ≠ 0 := by
    by_contra! k
    have hc : X.c = 0 := by simpa using k 1 0
    have hb : X.b = 0 := by simpa using k 0 1
    have e : X.d = X.a := by simpa [hc,hb,sub_eq_zero] using k 1 1
    exact h ⟨Units.mk0 X.a (upper_diag hc).1,by ext <;> simp [hb,hc,e]⟩
  obtain ⟨r,s,w⟩ := found
  refine isConj_iff.mpr ⟨⟨r,_,s,_,isUnit_iff_ne_zero.mpr w⟩,?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  ext <;> simp [companion,key,val_det] <;> ring

theorem same_conj (x : ¬ Scalar X) (y : ¬ Scalar Y) (e : key X = key Y) : IsConj X Y := by
  apply (companion_conj x).symm.trans
  rw [e]
  exact companion_conj y

theorem adj_conj (X : G q) : IsConj (X⁻¹ * scalar (det X)) X := by
  by_cases h : Scalar X
  · obtain ⟨s,rfl⟩ := h
    rw [det_scalar,pow_two,map_mul,inv_mul_cancel_left]
  · apply same_conj _ h
    · apply Prod.ext
      · change (_ * _ : G q).a + _ = _
        rw [mul_a,mul_d,inv_a,inv_d]
        rw [scalar_a,scalar_b,scalar_c,scalar_d,mul_zero,mul_zero,add_zero,zero_add]
        rw [mul_right_comm _ X.d,mul_right_comm _ X.a,Units.inv_mul,one_mul,one_mul,add_comm]; rfl
      · simp [key,pow_two]
    · rintro ⟨s,e⟩
      apply h
      refine ⟨det X * s⁻¹,?_⟩
      rw [map_mul,map_inv,← e,mul_inv_rev,inv_inv,mul_inv_cancel_left]

namespace Strings

variable (S : Strings q)

/-- Big cell parameters. -/
abbrev Big (q : Primes) := Key q × (k q)ˣ × k q
/-- Little cell. -/
abbrev Little (q : Primes) := Fin (n q) × (k q)ˣ × k q

def below (l : Key q) (c : (k q)ˣ) (a : k q) : G q :=
  ⟨a,(a * (l.1-a) - l.2) / c,c,l.1-a,by
    rw [div_mul_cancel₀ _ c.ne_zero,sub_sub_cancel]
    exact l.2.isUnit⟩

def above (i : ℕ) (s : (k q)ˣ) (x : k q) : G q :=
  S.D ^ i * upper x * scalar s

def cover : Big q ⊕ Little q → G q
  | .inl (l,c,a) => below l c a
  | .inr (i,s,x) => S.above i.val s x

theorem below_key (l : Key q) (c a) : key (below l c a) = l := by
  ext
  · simp [key,below]
  · simp [key,below,val_det]

theorem below_c (l : Key q) (c a) : (below l c a).c ≠ 0 := c.ne_zero

theorem above_c (i s x) : (S.above i s x).c = 0 := by
  simp [above,D,← map_pow]

theorem cover_bij : Function.Bijective S.cover := by
  constructor
  · rintro (⟨l,c,a⟩|⟨i,s,x⟩) (⟨l',c',a'⟩|⟨i',s',x'⟩) e <;> simp only [cover] at e
    · have e' := congrArg key e
      rw [below_key,below_key] at e'
      rw [e', show c = c' from Units.ext (congrArg GL2.c e), show a = a' from congrArg GL2.a e]
    · exact False.elim (below_c l c a (by rw [e,S.above_c]))
    · exact False.elim (below_c l' c' a' (by rw [← e,S.above_c]))
    · simp [above,D,← map_pow,GL2.ext_iff] at e
      cases Units.ext e.2.2
      have g : i = i' := by
        apply S.a_bij.1
        exact Units.ext (mul_right_cancel₀ s.ne_zero e.1)
      cases g
      have u := e.2.1
      simpa [pow_ne_zero] using u
  · intro X
    by_cases z : X.c = 0
    · let a := Units.mk0 _ (upper_diag z).1
      let s := Units.mk0 _ (upper_diag z).2
      obtain ⟨i,h⟩ := S.a_bij.2 (a * s⁻¹)
      dsimp only at h
      refine ⟨.inr (i,s,X.b / X.a), ?_⟩
      rw [cover,above,D,← map_pow,h]
      obtain ⟨ha,hd⟩ := upper_diag z
      ext <;> simp [a,s,z,-map_mul,-map_inv] <;> try field_simp
    · refine ⟨.inl (key X,Units.mk0 _ z,X.a),?_⟩
      ext <;> simp [cover,key,below,val_det,z]

theorem above_key (i : Fin (n q)) (s x) :
    key (S.above i.val s x) = S.label (.inl i,s) := by
  simp [key,label,above,D,← map_pow]

theorem above_mover (i : Fin (n q)) (s x)
    (h : i ≠ 0 ∨ x ≠ 0) : ¬ Scalar (S.above i.val s x) := by
  rintro ⟨t,e⟩
  have e' := congrArg GL2.d e
  have : s = t := Units.ext (by simpa [above,D,← map_pow] using e')
  subst t
  rw [above,mul_eq_right] at e
  have hi : i = 0 := S.a_bij.1 (Units.ext (by
    simpa [D,← map_pow] using congrArg GL2.a e))
  subst i
  have hx : x = 0 := by simpa using congrArg GL2.b e
  simp [hx] at h

theorem D_upper {i : Fin (n q)} (hi : i ≠ 0) (x : k q) :
    IsConj (S.D ^ i.val * upper x) (S.D ^ i.val) := by
  have h := same_conj (S.above_mover i 1 x (.inl hi))
    (S.above_mover i 1 0 (.inl hi)) (by rw [S.above_key,S.above_key])
  rw [above,above,upper_zero,map_one,mul_one,mul_one,mul_one] at h
  exact h

open Classical in
/-- Adjust zeroth power to unipotent. -/
def tempered {r} [NeZero r] (X : G q) (i : Fin r) : G q :=
  if i = 0 then u q else X ^ i.val

theorem tag_D (i : Fin (n q)) (s) :
    IsConj (companion (S.label (.inl i,s))) (tempered S.D i * scalar s) := by
  unfold tempered
  split
  · next e =>
    subst i
    have h := companion_conj (S.above_mover 0 s 1 (.inr one_ne_zero))
    rw [S.above_key,above,Fin.val_zero,pow_zero,one_mul] at h
    exact h
  · next e =>
    have h := companion_conj (S.above_mover i s 0 (.inl e))
    rw [S.above_key,above,upper_zero,mul_one] at h
    exact h

theorem tag_B (i : Fin (m q)) (s) :
    IsConj (companion (S.label (.inr i,s))) (tempered S.B i * scalar s) := by
  unfold tempered
  split
  · next e =>
    subst i
    have h := S.tag_D 0 s
    rw [label,Fin.val_zero,pow_zero,tempered,ite_eq_left rfl] at h
    rw [label,twist,Fin.val_zero,pow_zero]
    exact h
  · next e =>
    exact companion_conj (not_scalar (by
      have h := S.B_big (Fin.pos_of_ne_zero e) i.isLt
      simp [twist,h]))

end Strings
end OAI.NumberTheory.RankCircuits.XL.DL
