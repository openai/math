module

public import OAI.NumberTheory.Transcendence.Geo.Betti.RelativeCup
public import OAI.NumberTheory.Transcendence.Geo.Cx.SemiFlip

/-!
# Graded commutativity of cup products

A natural homotopy between cup and its opposite; induced relation
on (also relative) cohomology.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.Betti

variable {A B C D E F : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
  [AddCommGroup D] [AddCommGroup E] [AddCommGroup F]
  {R : Type} [CommRing R]
  {i j k : ℤ} {a b n : ℕ}

namespace SS

open Cx.Semi

variable {K L : SSet.{0}} (p : A →+ B →+ C)

/-- Cup-1 product. -/
def shffCup (h : i+j-1=k) :
    (cochain A K).E i →+ (cochain B K).E j →+ (cochain C K).E k := by
  cases i <;> cases j <;> cases k
  · rename_i a b n
    change (a : ℤ) + b - 1 = n at h
    have hn : a+b=n+1 := by omega
    exact Cx.biAdd (fun x y => (eval n (by rfl)).symm fun s =>
      shff hn fun f g =>
        p (eval a (by rfl) x (K.map (incl f).op s))
          (eval b (by rfl) y (K.map (incl g).op s)))
      (by intros; rw [← map_add]; congr 1; ext; simp [shff_add])
      (by intros; rw [← map_add]; congr 1; ext; simp [shff_add])
  all_goals exact 0

lemma eval_shffCup (h : i+j-1=k) (ha : (a : ℤ) = i) (hb : (b : ℤ) = j) (hn : a+b=n+1)
    (x : (cochain A K).E i) (y : (cochain B K).E j) (s : K _⦋n⦌) :
    eval n (by omega) (shffCup p h x y) s =
      shff hn fun f g =>
        p (eval a ha x (K.map (incl f).op s)) (eval b hb y (K.map (incl g).op s)) := by
  obtain rfl : k = (n : ℤ) := by omega
  subst_vars
  rfl

@[simp] lemma shffCup_zero_left (h : 0+j-1=k) :
    shffCup (K := K) p h = 0 := by
  ext x y
  rcases cast_or_zero y with ⟨b,hb⟩ | rfl
  swap; · simp
  cases k with
  | ofNat n =>
    have e : (n : ℤ) = Int.ofNat n := rfl
    apply SS.ext n e
    intro s
    rw [eval_shffCup _ _ (a := 0) (by rfl) hb (by omega)]
    simp
  | negSucc => exact Subsingleton.elim ..

@[simp] lemma shffCup_zero_right (h : i+0-1=k) :
    shffCup (K := K) p h = 0 := by
  ext x y
  rcases cast_or_zero x with ⟨a,ha⟩ | rfl
  swap; · simp
  cases k with
  | ofNat n =>
    have e : (n : ℤ) = Int.ofNat n := rfl
    apply SS.ext n e
    intro s
    rw [eval_shffCup _ _ (b := 0) ha (by rfl) (by omega)]
    simp
  | negSucc => exact Subsingleton.elim ..

variable (K) (q : B →+ A →+ C) (hp : ∀ a b, p a b = q b a)

/-- Homotopy between cup product and its flip. -/
def cupFlip (hp : ∀ a b, p a b = q b a) :
    Cx.Pairing.Homotopy (cup K p) (cup K q).flip where
  s := shffCup p
  d_s {i j k i' j' k'} h hi hj hk x y := by
    rcases cast_or_zero x with ⟨a,ha⟩ | rfl
    swap; · simp
    rcases cast_or_zero y with ⟨b,hb⟩ | rfl
    swap; · simp
    rw [Cx.Pairing.flip_f_apply, eq_sub_iff_add_eq, ← add_assoc]
    symm
    rcases (Nat.zero_le (a+b)).eq_or_lt with e | e
    · obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      norm_num at ha hb
      subst i j
      apply SS.ext 0 (by omega)
      intro s
      simp
      have t : ((0 : ℕ) : ℤ) = 0 := rfl
      rw [eval_cup _ _ t t rfl, eval_cup _ _ t t rfl, SC.front_end,
        SC.back_begin, hp, sub_self]
    · subst i j
      obtain ⟨n,hn⟩ : ∃ n, a+b=n+1 := ⟨a+b-1, by omega⟩
      have ha : ((a+1 : ℕ) : ℤ) = i' := by omega
      have hb : ((b+1 : ℕ) : ℤ) = j' := by omega
      apply SS.ext (n+1) (by omega)
      intro s
      simp only [map_sub, map_zsmul, map_add, Pi.sub_apply, Pi.smul_apply, Pi.add_apply]
      rw [eval_cup _ _ rfl rfl hn, eval_cup _ _ rfl rfl (by omega), eval_d,
        eval_shffCup _ _ ha rfl (by omega), eval_shffCup _ _ rfl hb (by omega)]
      simp only [eval_shffCup _ h rfl rfl hn, eval_d, altSum_eq_alt, map_alt, alt_apply,
        SimplicialObject.δ, map_op_map_op, ← incl_δ, ← incl_comp, ← SC.incl_front,
        ← SC.incl_back, ← hp]
      exact alt_aw_flip hn (fun f g =>
        p (eval a rfl x (K.map (incl f).op s)) (eval b rfl y (K.map (incl g).op s)))

@[simp] lemma cupFlip_s (h : i+j-1=k) :
    (cupFlip K p q hp).s h = shffCup p h := rfl

variable {K}

lemma cupFlip_pull (f : L ⟶ K) :
    (cupFlip K p q hp).Maps (cupFlip L p q hp) (pull A f) (pull B f) (pull C f) := by
  intro i j k h x y
  rcases cast_or_zero x with ⟨a,ha⟩ | rfl
  swap; · simp
  rcases cast_or_zero y with ⟨b,hb⟩ | rfl
  swap; · simp
  cases k with
  | negSucc => exact Subsingleton.elim ..
  | ofNat n =>
    have e : (n : ℤ) = Int.ofNat n := rfl
    have hn : a+b=n+1 := by omega
    apply SS.ext n e
    intro s
    simp only [cupFlip_s, eval_pull, eval_shffCup _ h ha hb hn]
    exact shff_congr hn fun _ _ => by rw [f.naturality_apply, f.naturality_apply]

variable (K)

lemma cupFlip_post (r : D →+ E →+ F) (s : E →+ D →+ F) (hr : ∀ d e, r d e = s e d)
    (f : A →+ D) (g : B →+ E) (t : C →+ F)
    (ht : ∀ a b, t (p a b) = r (f a) (g b)) :
    (cupFlip K p q hp).Maps (cupFlip K r s hr) (post K f) (post K g) (post K t) := by
  intro i j k h x y
  rcases cast_or_zero x with ⟨a,ha⟩ | rfl
  swap; · simp
  rcases cast_or_zero y with ⟨b,hb⟩ | rfl
  swap; · simp
  cases k with
  | negSucc => exact Subsingleton.elim ..
  | ofNat n =>
    have e : (n : ℤ) = Int.ofNat n := rfl
    have hn : a+b=n+1 := by omega
    apply SS.ext n e
    intro z
    simp only [cupFlip_s, eval_post, eval_shffCup _ h ha hb hn, map_shff, ht]

abbrev cupMulFlip (R : Type) [CommRing R] :
    Cx.Pairing.Homotopy (cupMul K R) (cupMul K R).flip :=
  cupFlip _ _ _ mul_comm

lemma cupMulFlip_bilinear : (cupMulFlip K R).Bilinear R where
  left := by
    intro i j k h r x y
    simpa only [cupMulFlip, post_smul, post_id, Cx.Hom.id_f,
      AddMonoidHom.id_apply, Cx.smulMap_f_apply] using
      (cupFlip_post K (AddMonoidHom.mul : R →+ R →+ R) AddMonoidHom.mul mul_comm
        AddMonoidHom.mul AddMonoidHom.mul mul_comm
        (DistribSMul.toAddMonoidHom R r) (AddMonoidHom.id R)
        (DistribSMul.toAddMonoidHom R r) (fun _ _ => (mul_assoc ..).symm) h x y).symm
  right := by
    intro i j k h r x y
    simpa only [cupMulFlip, post_smul, post_id, Cx.Hom.id_f,
      AddMonoidHom.id_apply, Cx.smulMap_f_apply] using
      (cupFlip_post K (AddMonoidHom.mul : R →+ R →+ R) AddMonoidHom.mul mul_comm
        AddMonoidHom.mul AddMonoidHom.mul mul_comm
        (AddMonoidHom.id R) (DistribSMul.toAddMonoidHom R r)
        (DistribSMul.toAddMonoidHom R r) (fun _ _ => mul_left_comm ..) h x y).symm

end SS

variable {I : Type*} [Category* I]

def SS.viaCupFlip (K : I ⥤ SSet.{0}) (p : A →+ B →+ C) (q : B →+ A →+ C)
    (hp : ∀ a b, p a b = q b a) :
    Cx.PairingF.Homotopy (SS.viaCup K p) (SS.viaCup K q).flip where
  app _ := SS.cupFlip _ p q hp
  naturality _ := SS.cupFlip_pull ..

abbrev viaCupFlip (K : I ⥤ TopCat.{0}) (p : A →+ B →+ C) (q : B →+ A →+ C)
    (hp : ∀ a b, p a b = q b a) :
    Cx.PairingF.Homotopy (viaCup K p) (viaCup K q).flip :=
  SS.viaCupFlip _ p q hp

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev cupFlip (X : Type) [TopologicalSpace X] (p : A →+ B →+ C) (q : B →+ A →+ C)
    (hp : ∀ a b, p a b = q b a) :
    Cx.Pairing.Homotopy (cup X p) (cup X q).flip :=
  SS.cupFlip _ p q hp

variable (p : A →+ B →+ C) (q : B →+ A →+ C) (hp : ∀ a b, p a b = q b a)

lemma cupFlip_pull (f : C(Y, X)) :
    (cupFlip X p q hp).Maps (cupFlip Y p q hp) (pull A f) (pull B f) (pull C f) :=
  SS.cupFlip_pull p q hp (singMap f)

def relCupLeftFlip (u : C(Y, X)) (hp : ∀ a b, p a b = q b a) :
    Cx.Pairing.Homotopy (relCupLeft u p) (relCupRight u q).flip :=
  ((cup_pull p u).homotopy_relLeft (cup_pull q u).flip
    (cupFlip X p q hp) (cupFlip Y p q hp) (cupFlip_pull p q hp u)).trans
      (.ofEq ((cup_pull q u).flip_relLeft))

/-! ### Graded commutativity -/

lemma cupH_comm (h : i+j=k) (x : cohom R X i) (y : cohom R X j) :
    cupH h x y = Cx.sign (i*j) • cupH (by omega) y x := by
  rw [cupH_apply, cupH_apply, cupMul,
    (cupFlip X (AddMonoidHom.mul : R →+ R →+ R) AddMonoidHom.mul mul_comm).H_eq h,
    Cx.Pairing.flip_H_apply]

lemma relCupLeftH_comm {u : C(Y, X)} (h : i+j=k) (x : relCohom R u i) (y : cohom R X j) :
    relCupLeftH h x y = Cx.sign (i*j) • relCupRightH (by omega) y x := by
  rw [relCupLeftH_apply, relCupRightH_apply, relCupLeftMul, relCupRightMul,
    (relCupLeftFlip (AddMonoidHom.mul : R →+ R →+ R) AddMonoidHom.mul u mul_comm).H_eq h,
    Cx.Pairing.flip_H_apply]

lemma relCupRightH_comm {u : C(Y, X)} (h : i+j=k) (x : cohom R X i) (y : relCohom R u j) :
    relCupRightH h x y = Cx.sign (i*j) • relCupLeftH (by omega) y x := by
  rw [relCupLeftH_comm, mul_comm i j, Cx.sign_smul_sign_smul]

end OAI.NumberTheory.Transcendence.Betti
