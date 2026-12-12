module

public import OAI.NumberTheory.Transcendence.Geo.Cx.ConeF
public import OAI.NumberTheory.Transcendence.Geo.Cx.Sum
public import OAI.NumberTheory.Transcendence.Geo.Cx.FilteredColimit

/-!
# Mapping telescope

`tel t` is the mapping telescope of `t : ∀ n, X n ⟶ₖ X (n+1)`,
the cone on `tel.delta` (identity minus shift on the direct sum).

* `ι` from each summand; `homotopy` to the next.
* `desc` out by specifying such maps and homotopies.
* `map` induced by commuting squares.
* `isHColim` identifies cohomology. In particular `H_surj` from the stages
  jointly, `HDesc` out by compatible maps.
* Scalar actions by `Fact` linearity; for ℚ use
  `attribute [local instance] factLinearRat factLinearFRat`.

`telF` is the pointwise analogue for diagrams. It can be seen
both as a `coneF` and pointwise `tel` by definition.
-/

@[expose] public section
noncomputable section

open CategoryTheory
universe u

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : ℕ → Cx} {Y : ℕ → Cx} {Z : ℕ → Cx}
  {R : Type*} [Ring R] {i : ℤ}
  {t : ∀ n, X n ⟶ₖ X (n+1)} {s : ∀ n, Y n ⟶ₖ Y (n+1)}

/-- Rewrite the endpoints knowing equality of differences. -/
def Homotopy.changeDiff {A : Cx} {B : Cx} {f g p q : A ⟶ₖ B}
    (H : Homotopy f g) (e : p - q = f - g) :
    Homotopy p q where
  s := H.s
  s_d {i j} _ x := by
    have h : p.f i x - q.f i x = f.f i x - g.f i x := congrArg (fun r => r.f i x) e
    rw [H.s_d, h]

variable (t) in
def tel.delta : sum X ⟶ₖ sum X :=
  sum.desc fun n => sum.ι X n - (sum.ι X (n+1)).comp (t n)

variable (t) in
/-- Mapping telescope. -/
abbrev tel := cone (tel.delta t)

namespace tel

@[simp] lemma delta_ι (n) :
    (delta t).comp (sum.ι X n) = sum.ι X n - (sum.ι X (n+1)).comp (t n) :=
  sum.desc_ι ..

@[simp] lemma delta_ι_f {n} (x : (X n).E i) :
    (delta t).f i ((sum.ι X n).f i x) =
      (sum.ι X n).f i x - (sum.ι X (n+1)).f i ((t n).f i x) :=
  congrArg (fun u => u.f i x) (delta_ι n)

variable (t) in
def ι (n) : X n ⟶ₖ tel t :=
  (cone.ι _).comp (sum.ι X n)

variable (t) in
def homotopy (n) : Homotopy (ι t n) ((ι t (n+1)).comp (t n)) :=
  ((cone.homotopy (delta t)).pre (sum.ι X n)).changeDiff (by ext <;> simp [ι])

lemma ι_succ_H (n) (x : (X n).H i) :
    (ι t (n+1)).H i ((t n).H i x) = (ι t n).H i x := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, ← (homotopy t n).H_eq]

instance [∀ n, (X n).Scalar R] [h : ∀ n, Fact ((t n).Linear R)] :
    Fact ((delta t).Linear R) := by
  constructor
  rw [sum.linear_iff]
  intro n
  rw [delta_ι]
  exact sum.linear_ι.sub (sum.linear_ι.comp (h n).out)

lemma linear_ι [∀ n, (X n).Scalar R] [∀ n, Fact ((t n).Linear R)] (n) :
    (ι t n).Linear R :=
  cone.linear_ι.comp sum.linear_ι

lemma isLE {b : ℤ} (h : ∀ n, (X n).IsLE b) : (tel t).IsLE b := by
  simpa only [max_eq_right (show b-1 ≤ b by omega)] using
    cone.isLE (f := delta t) (sum.isLE h) (sum.isLE h)

section
variable {A : Cx} (f : ∀ n, X n ⟶ₖ A)
    (H : ∀ n, Homotopy (f n) ((f (n+1)).comp (t n)))

def descHomotopy : Homotopy ((sum.desc f).comp (delta t)) 0 :=
  sum.homotopy (fun n => (H n).changeDiff (by ext; simp))

/-- Descend a family and homotopies. -/
def desc : tel t ⟶ₖ A :=
  cone.desc _ (descHomotopy f H)

@[simp] lemma desc_ι (n) : (desc f H).comp (ι t n) = f n := by
  rw [desc, ι, ← Hom.comp_assoc, cone.desc_ι, sum.desc_ι]

@[simp] lemma desc_ι_f {n} (x : (X n).E i) :
    (desc f H).f i ((ι t n).f i x) = (f n).f i x :=
  congrArg (fun u => u.f i x) (desc_ι f H n)

@[simp] lemma desc_ι_H {n} (x : (X n).H i) :
    (desc f H).H i ((ι t n).H i x) = (f n).H i x := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, desc_ι]

end

variable (t) in
/-- Suspended inclusion. -/
def j (n) : (X n).E (i+1) →+ (tel t).E i where
  toFun x := cone.mk 0 ((sum.ι X n).f _ x)
  map_zero' := by apply cone.ext <;> simp
  map_add' _ _ := by apply cone.ext <;> simp

lemma homotopy_s {n} (x : (X n).E i) :
    (homotopy t n).s i x = j t n ((X n).reindex (by omega) x) := by
  simp [j, homotopy, Homotopy.changeDiff]

set_option backward.isDefEq.respectTransparency false in
@[elab_as_elim]
lemma induction {p : (tel t).E i → Prop} (x : (tel t).E i)
    (incl : ∀ n y, p ((ι t n).f i y))
    (susp : ∀ n y, p (j t n y))
    (add : ∀ a b, p a → p b → p (a+b)) : p x := by
  have zero : p 0 := by simpa using incl 0 0
  let J : (sum X).E (i+1) →+ (tel t).E i :=
    ⟨⟨fun y => cone.mk 0 y, rfl⟩, by intros; apply cone.ext <;> simp⟩
  have fst (z : (sum X).E i) : p ((cone.ι _).f i z) := by
    induction z using sum.induction with
    | zero => rwa [map_zero]
    | incl n y => exact incl n y
    | add _ _ a b => rw [map_add]; exact add _ _ a b
  have snd (z : (sum X).E (i+1)) : p (J z) := by
    induction z using sum.induction with
    | zero => rwa [map_zero]
    | incl n y => exact susp n y
    | add _ _ a b => rw [map_add]; exact add _ _ a b
  have : x = (cone.ι _).f i (cone.fst x) + J (cone.snd x) := by
    apply cone.ext <;> simp [J]
  rw [this]
  exact add _ _ (fst _) (snd _)

@[simp] lemma desc_j {A : Cx} (f : ∀ n, X n ⟶ₖ A)
    (H : ∀ n, Homotopy (f n) ((f (n+1)).comp (t n))) {n} (x : (X n).E (i+1)) :
    (desc f H).f i (j t n x) = A.reindex (by omega) ((H n).s _ x) := by
  simp [desc,j,descHomotopy]
  rfl

/-! ## Functoriality -/

section
variable (f : ∀ n, X n ⟶ₖ Y n)
    (w : ∀ n, (s n).comp (f n) = (f (n+1)).comp (t n))

include w in
lemma delta_naturality :
    (delta s).comp (sum.map f) = (sum.map f).comp (delta t) := by
  apply sum.hom_ext
  intro n
  apply Hom.ext
  intro i x
  have e := congrArg (fun u => u.f i x) (w n)
  simp at e
  simp [e]

/-- Induced by commuting squares. -/
def map : tel t ⟶ₖ tel s :=
  cone.map _ _ (delta_naturality f w)

@[simp] lemma map_ι (n) : (map f w).comp (ι t n) = (ι s n).comp (f n) := by
  rw [map, ι, ← Hom.comp_assoc, cone.map_ι, Hom.comp_assoc, sum.map_ι]; rfl

@[simp] lemma map_ι_f {n} (x : (X n).E i) :
    (map f w).f i ((ι t n).f i x) = (ι s n).f i ((f n).f i x) :=
  congrArg (fun u => u.f i x) (map_ι f w n)

@[simp] lemma map_j {n} (x : (X n).E (i+1)) :
    (map f w).f i (j t n x) = j s n ((f n).f (i+1) x) := by
  apply cone.ext <;> simp [map,j]

@[simp] lemma map_ι_H {n} (x : (X n).H i) :
    (map f w).H i ((ι t n).H i x) = (ι s n).H i ((f n).H i x) := by
  rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, map_ι, Hom.comp_H]; rfl

lemma map_linear [∀ n, (X n).Scalar R] [∀ n, Fact ((t n).Linear R)]
    [∀ n, (Y n).Scalar R] [∀ n, Fact ((s n).Linear R)] (h : ∀ n, (f n).Linear R) :
    (map f w).Linear R :=
  cone.linear_map _ _ (delta_naturality f w) (sum.map_linear f h) (sum.map_linear f h)

lemma qiso_map (h : ∀ n, (f n).Qiso) : (map f w).Qiso :=
  cone.qiso_map (delta_naturality f w) (sum.qiso_map f h) (sum.qiso_map f h)

lemma map_comp {r : ∀ n, Z n ⟶ₖ Z (n+1)}
    (g : ∀ n, Y n ⟶ₖ Z n) (v : ∀ n, (r n).comp (g n) = (g (n+1)).comp (s n)) :
    (map g v).comp (map f w) =
      map (fun n => (g n).comp (f n))
        (fun n => by rw [← Hom.comp_assoc, v n, Hom.comp_assoc, w n]; rfl) := by
  apply Hom.ext
  intro i x
  rw [Hom.comp_f, AddMonoidHom.comp_apply]
  induction x using induction <;> simp [*]

end

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma map_id :
    map (t := t) (s := t) (fun _ => Hom.id _) (fun _ => rfl) = Hom.id _ := by
  apply Hom.ext
  intro i x
  induction x using induction <;> simp [*]

/-! ## Cohomology -/

variable (t) {n m : ℕ}

/-- Iterated step. -/
def step ⦃n m : ℕ⦄ (h : n ≤ m) : X n ⟶ₖ X m :=
  Nat.leRec (motive := fun m _ => X n ⟶ₖ X m)
    (Hom.id _) (fun _ _ x => (t _).comp x) h

@[simp] lemma step_refl : step t (le_refl n) = Hom.id _ := by simp [step]

lemma step_succ (h : n ≤ m) :
    step t (Nat.le_succ_of_le h) = (t m).comp (step t h) :=
  Nat.leRec_succ _ _ h

@[simp] lemma step_one : step t (Nat.le_succ n) = t n := by
  rw [step_succ t le_rfl, step_refl, Hom.comp_id]

lemma step_trans {k} (h : n ≤ m) (g : m ≤ k) :
    step t (h.trans g) = (step t g).comp (step t h) := by
  induction g with
  | refl => simp
  | @step k g ih =>
      rw [step_succ t (h.trans g), step_succ t g, ih, Hom.comp_assoc]

lemma ι_step_H (h : n ≤ m) (x : (X n).H i) :
    (ι t m).H i ((step t h).H i x) = (ι t n).H i x := by
  induction h with
  | refl => simp
  | step h ih => rw [step_succ t h, Hom.comp_H, AddMonoidHom.comp_apply, ι_succ_H, ih]

def cut (m : ℕ) : sum X ⟶ₖ X m :=
  sum.desc (fun n => if h : n ≤ m then step t h else 0)

lemma cut_delta (m : ℕ) : (cut t m).comp (delta t) = sum.π X m := by
  apply sum.hom_ext; intro n
  apply Hom.ext; intro i x
  simp only [Hom.comp_f, AddMonoidHom.comp_apply, delta_ι_f, map_sub, cut, sum.desc_ι_f]
  rcases lt_trichotomy n m with h|rfl|h
  · rw [dite_eq_left h.le, dite_eq_left (show n+1 ≤ m from h), step_trans t (Nat.le_succ n) h, step_one, sum.π_ι_f_ne h.ne']
    simp
  · simp
  · rw [dite_eq_right h.not_ge, dite_eq_right (by omega), sum.π_ι_f_ne h.ne]
    simp

lemma injective_delta_H (i : ℤ) : Function.Injective ((delta t).H i) := by
  intro x y e
  apply sum.H_ext; intro m
  rw [← cut_delta t m, Hom.comp_H, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, e]

lemma injective_delta_f (i : ℤ) : Function.Injective ((delta t).f i) := by
  intro x y e
  apply sum.ext; intro m
  rw [← cut_delta t m, Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, e]

lemma H_surj (z : (tel t).H i) : ∃ n x, (ι t n).H i x = z := by
  have e := cone.les (delta t)
  obtain ⟨z,rfl⟩ := (e.right rfl z).mp <| injective_delta_H _ _ <|
    ((e.left rfl).apply_apply_eq_zero z).trans (map_zero _).symm
  induction z using sum.H_induction with
  | zero => exact ⟨0, 0, by simp⟩
  | incl n x => exact ⟨n, x, by simp [ι]⟩
  | add _ _ h₁ h₂ =>
      obtain ⟨n,x,hx⟩ := h₁
      obtain ⟨m,y,hy⟩ := h₂
      obtain ⟨k,a,b⟩ := exists_ge_ge n m
      exact ⟨k, (step t a).H i x + (step t b).H i y, by simp [ι_step_H,hx,hy]⟩

/-- Cohomology of the telescope is the sequential colimit. -/
lemma isHColim : IsHColim (step t) (ι t) := by
  intro i
  apply IsDirectLimit.of_add
  · simp
  · intro n m k a b x; rw [step_trans t a b, Hom.comp_H]; rfl
  · intros; apply ι_step_H
  · exact H_surj t
  · intro n x h
    rw [ι, Hom.comp_H, AddMonoidHom.comp_apply] at h
    obtain ⟨y,hy⟩ := ((cone.les _).mid i _).mp h
    obtain ⟨s,hs⟩ := sum.H_finite y
    obtain ⟨m,b⟩ := Finset.exists_nat_subset_range s
    refine ⟨max n m, le_max_left .., ?_⟩
    have hz := hs (max n m) (fun hm => not_lt.mpr (le_max_right n m)
      (Finset.mem_range.mp (b hm)))
    rw [← cut_delta t _, Hom.comp_H, AddMonoidHom.comp_apply, hy,
      cut, sum.desc_ι_H, dite_eq_left (le_max_left n m)] at hz
    exact hz

section
variable {t} {A : Type*} [AddCommGroup A] (f : ∀ n, (X n).H i →+ A)
    (hf : ∀ n x, f (n+1) ((t n).H i x) = f n x)

include hf in
lemma compat (h : n ≤ m) (x : (X n).H i) : f m ((step t h).H i x) = f n x := by
  induction h with
  | refl => simp
  | step h ih => rw [step_succ t h, Hom.comp_H, AddMonoidHom.comp_apply, hf, ih]

def HDesc : (tel t).H i →+ A :=
  (isHColim t i).descAdd f (compat f hf)

@[simp] lemma HDesc_ι (x : (X n).H i) : HDesc f hf ((ι t n).H i x) = f n x :=
  (isHColim t i).descAdd_ι _ _ _ _

end

lemma bijective_ι_H (hf : ∀ n, Function.Bijective ((t n).H i)) (n) :
    Function.Bijective ((ι t n).H i) := by
  have hstep {n m} (h : n ≤ m) : Function.Bijective ((step t h).H i) := by
    induction h with
    | refl => rw [step_refl, Hom.id_H]; exact Function.bijective_id
    | step h ih => rw [step_succ t h, Hom.comp_H]; exact (hf _).comp ih
  constructor
  · intro x y e
    obtain ⟨_,h,e'⟩ := (isHColim t i).eq e
    exact (hstep h).1 e'
  · intro z
    obtain ⟨m,h,x,rfl⟩ := (isHColim t i).surj_ge n z
    obtain ⟨y,rfl⟩ := (hstep h).2 x
    exact ⟨y,(ι_step_H t h y).symm⟩

end tel

/-! ## Telescopes of diagrams -/

section Diagrams

variable {C : Type*} [Category* C] {P Q : ℕ → C ⥤ Cx.{u}}
  (d : ∀ n, P n ⟶ P (n+1)) {a b : C}

def telF.delta : sumF P ⟶ sumF P where
  app a := tel.delta (fun n => (d n).app a)
  naturality _ _ v :=
    tel.delta_naturality (fun n => (P n).map v) (fun n => (d n).naturality v)

@[implicit_reducible]
def telF : C ⥤ Cx := coneF (telF.delta d)

@[simp] lemma telF_obj : (telF d).obj a = tel (fun n => (d n).app a) := rfl
@[simp] lemma telF_map (v : a ⟶ b) :
    (telF d).map v =
      tel.map (fun n => (P n).map v) (fun n => (d n).naturality v) := rfl

namespace telF

@[simp] lemma delta_app : (delta d).app a = tel.delta (fun n => (d n).app a) := rfl

lemma ι_delta (n) :
    sumF.ι P n ≫ delta d = sumF.ι P n - d n ≫ sumF.ι P (n+1) :=
  NatTrans.ext (funext fun _ => tel.delta_ι n)

instance [∀ n, ScalarF R (P n)] [∀ n, Fact (LinearF (d n) R)] :
    Fact (LinearF (delta d) R) :=
  ⟨fun a => (inferInstance : Fact ((tel.delta (fun n => (d n).app a)).Linear R)).out⟩

instance [∀ n, ScalarF R (P n)] [∀ n, Fact (LinearF (d n) R)] :
    ScalarF R (telF d) := inferInstanceAs (ScalarF R (coneF (delta d)))

def ι (n) : P n ⟶ telF d :=
  sumF.ι P n ≫ coneF.ι (delta d)

@[simp] lemma ι_app (n) :
    (ι d n).app a = tel.ι (fun n => (d n).app a) n := rfl

def homotopy (n) : HomotopyF (ι d n) (d n ≫ ι d (n+1)) where
  app a := tel.homotopy (fun n => (d n).app a) n
  naturality _ _ _ := by simp [tel.homotopy_s]

section
variable {d} {A : C ⥤ Cx.{u}} (f : ∀ n, P n ⟶ A) (H : ∀ n, HomotopyF (f n) (d n ≫ f (n+1)))

def desc : telF d ⟶ A where
  app a := tel.desc (fun n => (f n).app a) (fun n => (H n).app a)
  naturality _ _ v := by
    apply cat_ext
    intro i x
    simp only [comp_f, AddMonoidHom.comp_apply, telF_obj, telF_map]
    induction x using tel.induction with
    | incl => simp [naturality_apply]
    | susp => simp [HomotopyF.naturality]
    | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]

@[simp] lemma desc_app :
    (desc f H).app a = tel.desc (fun n => (f n).app a) (fun n => (H n).app a) := rfl

@[reassoc (attr := simp)] lemma ι_desc (n) :
    ι d n ≫ desc f H = f n :=
  NatTrans.ext (funext fun _ => tel.desc_ι _ _ n)

end

variable {d} {e : ∀ n, Q n ⟶ Q (n+1)} (f : ∀ n, P n ⟶ Q n)
  (w : ∀ n, f n ≫ e n = d n ≫ f (n+1))

include w in
lemma delta_naturality :
    sumF.map f ≫ delta e = delta d ≫ sumF.map f :=
  NatTrans.ext (funext fun a =>
    tel.delta_naturality _ (fun n => congrArg (·.app a) (w n)))

def map : telF d ⟶ telF e :=
  coneF.map _ _ (delta_naturality f w)

@[simp] lemma map_app :
    (map f w).app a =
      tel.map (fun n => (f n).app a) (fun n => congrArg (·.app a) (w n)) := rfl

@[reassoc (attr := simp)] lemma ι_map (n) :
    ι d n ≫ map f w = f n ≫ ι e n :=
  NatTrans.ext (funext fun a =>
    tel.map_ι (fun n => (f n).app a) (fun n => congrArg (·.app a) (w n)) n)

end telF

end Diagrams
end OAI.NumberTheory.Transcendence.Cx
