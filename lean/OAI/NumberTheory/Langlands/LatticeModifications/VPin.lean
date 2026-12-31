module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ordinary
public import OAI.NumberTheory.Langlands.LatticeModifications.SplitInk
import OAI.NumberTheory.Langlands.LatticeModifications.JetLift
import Mathlib.RingTheory.WittVector.Identities

/-!
# Vector kernel for increasing actor precision
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace JetRing

variable {p : ℕ} [Fact p.Prime] {A B : Type} [CommRing A] [CommRing B] (n : ℕ)

def pin (a : A) : JetRing p (n+1) A :=
  mk p fun i _ => if i = n then a else 0

lemma coeff_pin (a : A) (i : ℕ) (h) :
    (pin (p:=p) n a).coeff i h = if i = n then a else 0 :=
  coeff_mk ..

lemma map_pin (f : A →+* B) (a : A) :
    map (p:=p) f (pin n a) = pin n (f a) :=
  ext fun _ _ => by simp [coeff_pin,apply_ite f]

lemma pin_injective : Function.Injective (pin (p:=p) n (A:=A)) := by
  intro a b h
  have hn : (n : ℕ∞) < n+1 := by exact_mod_cast Nat.lt_succ_self n
  simpa [coeff_pin] using congrArg (fun z => coeff z n hn) h

theorem pinPrec : (n : ℕ∞) ≤ n+1 := by simp

lemma lower_pin (a : A) : lower (p:=p) (pinPrec n) (pin n a) = 0 :=
  ext fun i hi => by
    have : i < n := by simpa using hi
    simp [coeff_pin,this.ne]


lemma pin_range {x : JetRing p (n+1) A} (h : lower (pinPrec n) x = 0) :
    ∃ a, pin n a = x := by
  refine ⟨x.coeff n (by exact_mod_cast Nat.lt_succ_self n), ext fun i hi => ?_⟩
  have hh : i < n+1 := by exact_mod_cast hi
  rcases (Nat.le_of_lt_succ hh).eq_or_lt with rfl | hh
  · simp [coeff_pin]
  rw [coeff_pin,ite_eq_right hh.ne,← coeff_lower (pinPrec n) x i (by simpa using hh),h,coeff_zero]

private lemma pinV (w : WittVector p A) :
    pin (p:=p) n (w.coeff 0) = of ((WittVector.verschiebung)^[n] w) := by
  refine ext fun i hi => ?_
  rw [coeff_pin,coeff_of]
  have hh : i < n+1 := by exact_mod_cast hi
  rcases (Nat.le_of_lt_succ hh).eq_or_lt with rfl | hh
  · simpa using (WittVector.iterate_verschiebung_coeff w i 0).symm
  rw [ite_eq_right hh.ne,WittVector.iterate_verschiebung_coeff_eq_zero _ hh]

lemma pin_add (a b : A) : pin (p:=p) n (a+b) = pin n a + pin n b := by
  have aux (u v : WittVector p A) : pin (p:=p) n (u.coeff 0+v.coeff 0) = pin n (u.coeff 0) + pin n (v.coeff 0) := by
    rw [← WittVector.add_coeff_zero,pinV,pinV,pinV,iterate_map_add,map_add]
  exact aux (WittVector.mk p (fun _ => a)) (WittVector.mk p (fun _ => b))


lemma pin_square [AG.ZeroCast A p] [NeZero n] (x y : JetRing p (n+1) A)
    (h : lower (pinPrec n) x = 0) (k : lower (pinPrec n) y = 0) : x * y = 0 := by
  cases subsingleton_or_nontrivial A
  · exact ext fun _ _ => Subsingleton.elim ..
  let := AG.ZeroCast.charP A p
  obtain ⟨a,rfl⟩ := pin_range _ h
  obtain ⟨b,rfl⟩ := pin_range _ k
  have aux (u v : WittVector p A) : pin (p:=p) n (u.coeff 0) * pin n (v.coeff 0) = 0 := by
    rw [pinV,pinV,← map_mul,WittVector.iterate_verschiebung_mul]
    refine ext fun i hi => ?_
    rw [coeff_of,coeff_zero]
    have hh : i < n+1 := by exact_mod_cast hi
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ (by have := NeZero.ne n; omega)
  exact aux (WittVector.mk p (fun _ => a)) (WittVector.mk p (fun _ => b))

end JetRing

namespace Wall.Shape
open AG _root_.CategoryTheory Ink

variable {R : Roster} {S : Shape R} {A B : R.Alg} {m l : ℕ∞}

def smear (g : S.castle l A) : S.Entry → JetRing R.p l A :=
  unpack (draw g.val)

lemma smear_injective : Function.Injective (smear (S:=S) (l:=l) (A:=A)) :=
  fun x y h => Subtype.ext (draw_inj x.property y.property (unpack.injective h))

lemma smear_one : smear (1 : S.castle l A) = unpack 1 :=
  congrArg _ draw_one


lemma smear_map (g : S.castle l A) (f : A ⟶ B) :
    smear ((S.castle l).map f g) = JetRing.map f.hom.toRingHom ∘ smear g :=
  (congrArg unpack (draw_map _ g.val)).trans (unpack_map ..)

lemma smear_lower (e : m ≤ l) (g : S.castle l A) :
    smear ((S.castleLower e).app g) = JetRing.lower e ∘ smear g :=
  (congrArg unpack (draw_map _ g.val)).trans (unpack_map ..)

lemma smear_lift (h : 0 < m) (e : m ≤ l) (v : S.Entry → JetRing R.p l A) (g : S.castle m A)
    (hv : JetRing.lower e ∘ v = smear g) :
    ∃ a : S.castle l A, smear a = v ∧ (S.castleLower e).app a = g := by
  have hl : IsLocalHom (JetRing.lower (p:=R.p) (R:=A) e) := by
    constructor
    intro x
    rw [JetRing.isUnit_iff h,JetRing.residue_lower,JetRing.isUnit_iff (h.trans_le e)]
    exact id
  obtain ⟨a,ha,h₁,h₂⟩ := lift_draw (t := S.tagsOrd l 0) hl (fun _ => JetRing.lower_of ..)
    g.property (unpack.symm v) (by rw [map_pack,hv,smear,LinearEquiv.symm_apply_apply])
  exact ⟨⟨a,ha⟩,(congrArg unpack h₁).trans (unpack.apply_symm_apply v),Subtype.ext h₂⟩

lemma refill (h : 0 < m) (e : m ≤ l) (g : S.castle m A) :
    ∃ a : S.castle l A,
      smear a = JetRing.of ∘ JetRing.out ∘ smear g ∧ (S.castleLower e).app a = g :=
  smear_lift h e _ g (by ext i : 1; simp)

def castleRefill (S : Shape R) (h : 0 < m) (e : m ≤ l) :
    S.castle m ⟶ S.castle l where
  app g := (refill h e g).choose
  naturality f g := smear_injective (by
    rw [(refill h e _).choose_spec.1,smear_map,smear_map,(refill h e g).choose_spec.1]
    funext i
    simp [JetRing.out_map])

lemma castleRefill_lower (h : 0 < m) (e : m ≤ l) :
    S.castleRefill h e ≫ S.castleLower e = 𝟙 _ :=
  Space.hom_ext fun _ g => (refill h e g).choose_spec.2

-- Coordinate on the identity fiber.
def scuff (g : S.castle l A) : S.Entry → JetRing R.p l A :=
  smear g - smear (1 : S.castle l A)

lemma scuff_injective : Function.Injective (scuff (S:=S) (l:=l) (A:=A)) :=
  fun _ _ h => smear_injective (sub_left_inj.mp h)

lemma scuff_map (g : S.castle l A) (f : A ⟶ B) :
    scuff ((S.castle l).map f g) = JetRing.map f.hom.toRingHom ∘ scuff g := by
  funext i
  simp only [scuff,smear_map,Pi.sub_apply,Function.comp_apply,map_sub]
  rw [← Gr.base_one (S.castle l) f,smear_map]
  rfl


variable (n : ℕ) [NeZero n]

lemma pin_fill (v : S.Entry → A) :
    ∃ g : S.castle (n+1) A, scuff g = JetRing.pin n ∘ v ∧
      (S.castleLower (JetRing.pinPrec n)).app g = 1 := by
  obtain ⟨g,h,k⟩ := smear_lift (by exact_mod_cast Nat.pos_of_neZero n) (JetRing.pinPrec n)
    (JetRing.pin n ∘ v + smear (1 : S.castle (n+1) A)) 1 (by
      rw [← (S.isHom_castleLower (JetRing.pinPrec n)).one A,smear_lower]
      funext i
      simp [JetRing.lower_pin])
  exact ⟨g,sub_eq_iff_eq_add.mpr h,k⟩

def castlePin (v : S.Entry → A) : S.castle (n+1) A :=
  (pin_fill n v).choose

lemma scuff_castlePin (v : S.Entry → A) : scuff (castlePin n v) = JetRing.pin n ∘ v :=
  (pin_fill n v).choose_spec.1

lemma lower_castlePin (v : S.Entry → A) :
    (S.castleLower (JetRing.pinPrec n)).app (castlePin n v) = 1 :=
  (pin_fill n v).choose_spec.2

lemma map_castlePin (v : S.Entry → A) (f : A ⟶ B) :
    (S.castle (n+1)).map f (castlePin n v) = castlePin n (f.hom ∘ v) :=
  scuff_injective (by
    rw [scuff_map,scuff_castlePin,scuff_castlePin]
    exact funext fun i => JetRing.map_pin ..)


lemma castlePin_injective : Function.Injective (castlePin (S:=S) (A:=A) n) := by
  intro x y h
  replace h := congrArg scuff h
  rw [scuff_castlePin,scuff_castlePin] at h
  exact funext fun i => JetRing.pin_injective _ (congrFun h i)

lemma castlePin_range {g : S.castle (n+1) A}
    (h : (S.castleLower (JetRing.pinPrec n)).app g = 1) :
    ∃ v, castlePin n v = g := by
  rw [← (S.isHom_castleLower (JetRing.pinPrec n)).one A] at h
  replace h := congrArg smear h
  rw [smear_lower,smear_lower] at h
  have aux (i) : JetRing.lower (JetRing.pinPrec n) (scuff g i) = 0 := by
    rw [scuff,Pi.sub_apply,map_sub]
    exact sub_eq_zero.mpr (congrFun h i)
  choose v hv using fun i => JetRing.pin_range _ (aux i)
  exact ⟨v,scuff_injective ((scuff_castlePin ..).trans (funext hv))⟩

lemma scuff_mul {x y : S.castle (n+1) A}
    (h : (S.castleLower (JetRing.pinPrec n)).app x = 1)
    (k : (S.castleLower (JetRing.pinPrec n)).app y = 1) :
    scuff (x*y) = scuff x + scuff y := by
  have aux {x} (h : (S.castleLower (JetRing.pinPrec n)).app (A:=A) x = 1) :
      Ink.map (JetRing.lower (JetRing.pinPrec n)) (draw x.val) = 1 := by
    rw [← draw_map]
    exact (congrArg (fun g => draw g.val) h).trans draw_one
  simp only [scuff,smear_one]
  unfold smear
  rw [show (x*y).val = x.val * y.val from rfl,
    draw_mul_square x.property y.property (JetRing.pin_square n) (aux h) (aux k),
    map_add,map_sub]
  rw [add_sub_right_comm]

lemma castlePin_add (x y : S.Entry → A) :
    castlePin n (x+y) = castlePin n x * castlePin n y :=
  scuff_injective (by
    rw [scuff_mul n (lower_castlePin ..) (lower_castlePin ..),
      scuff_castlePin,scuff_castlePin,scuff_castlePin]
    exact funext fun i => JetRing.pin_add ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
