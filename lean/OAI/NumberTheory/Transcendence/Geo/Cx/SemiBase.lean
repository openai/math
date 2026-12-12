module

public import Mathlib.AlgebraicTopology.SimplexCategory.SemiSimplexCategory
public import OAI.NumberTheory.Transcendence.Geo.Cx.Pairing
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# Semicosimplicial combinatorics

* Generators `δ i` and relations for `SemiSimplexCategory`: `Semi.ofFaces`.
* `Semi.front`, `Semi.back`, `Semi.alt`, Leibniz identity `Semi.alt_aw`.
-/

@[expose] public section
noncomputable section

open Simplicial SemiSimplexCategory CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx.Semi

variable {a b c m n p q : ℕ}

/-- Inclusion into simplex category, with definitional objects. -/
def incl (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : ⦋m⦌ ⟶ ⦋n⦌ := toSimplexCategory.map f

@[simp] lemma incl_id : incl (𝟙 ⦋n⦌ₛ) = 𝟙 _ := toSimplexCategory.map_id _
@[simp] lemma incl_comp (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (g : ⦋n⦌ₛ ⟶ ⦋p⦌ₛ) :
    incl (f ≫ g) = incl f ≫ incl g := toSimplexCategory.map_comp f g

lemma incl_injective : Function.Injective (@incl m n) := toSimplexCategory.map_injective
instance (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : Mono (incl f) :=
  (inferInstance : Mono (toSimplexCategory.map f))

@[simp] lemma len_mk (n : ℕ) : ⦋n⦌ₛ.len = n := rfl

lemma le_of_hom (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : m ≤ n := SimplexCategory.le_of_mono (incl f)
lemma end_eq (f : ⦋n⦌ₛ ⟶ ⦋n⦌ₛ) : f = 𝟙 _ :=
  incl_injective (by rw [incl_id, SimplexCategory.eq_id_of_mono (incl f)])

def ofMono (f : ⦋m⦌ ⟶ ⦋n⦌) [hf : Mono f] : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ :=
  @homOfMono _ _ f hf

@[simp] lemma incl_ofMono (f : ⦋m⦌ ⟶ ⦋n⦌) [hf : Mono f] :
    incl (ofMono f) = f := @toSimplexCategory_map_homOfMono _ _ f hf

/-- The coface omitting i. -/
def δ (i : Fin (n+2)) : ⦋n⦌ₛ ⟶ ⦋n+1⦌ₛ :=
  ofMono (SimplexCategory.δ i)

@[simp] lemma incl_δ (i : Fin (n+2)) : incl (δ i) = SimplexCategory.δ i :=
  incl_ofMono _

@[simp] lemma homEquiv_δ (i : Fin (n+2)) (j : Fin (n+1)) :
    homEquiv (δ i) j = i.succAbove j := by
  exact ConcreteCategory.congr_hom (incl_δ i) j

lemma δ_comp_δ {i j : Fin (n+2)} (h : i ≤ j) :
    δ i ≫ δ j.succ = δ j ≫ δ i.castSucc :=
  incl_injective (by simp [SimplexCategory.δ_comp_δ h])

lemma factor_of_miss (f : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ) (i : Fin (n+2))
    (h : ∀ x, homEquiv f x ≠ i) :
    ∃ g : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ, f = g ≫ δ i := by
  obtain ⟨g,hg⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' (incl f) i h
  have : Mono (g ≫ SimplexCategory.δ i) := hg ▸ inferInstanceAs (Mono (incl f))
  have := mono_of_mono g (SimplexCategory.δ i)
  exact ⟨ofMono g, incl_injective (by simp [hg])⟩

lemma factor_δ (f : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ) (h : m < n+1) :
    ∃ i, ∃ g : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ, f = g ≫ δ i := by
  have hn : ¬Function.Surjective (homEquiv f) := by
    intro hs
    have := Fintype.card_le_of_surjective _ hs
    simp at this
    omega
  obtain ⟨i,hi⟩ := not_forall.mp hn
  exact ⟨i, factor_of_miss f i (fun x e => hi ⟨x,e⟩)⟩

/-- Induction on the target simplex. -/
lemma hom_induction {m : ℕ} {P : ∀ {n}, (⦋m⦌ₛ ⟶ ⦋n⦌ₛ) → Prop}
    (hid : P (𝟙 _))
    (step : ∀ {n} (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) i, P f → P (f ≫ δ i))
    (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) : P f := by
  have h := le_of_hom f
  induction n, h using Nat.le_induction with
  | base => rw [end_eq f]; exact hid
  | succ n h ih =>
    obtain ⟨i,g,rfl⟩ := factor_δ f (by omega)
    exact step _ _ (ih g)

lemma diamond {i j : Fin (n+2)} (h : i ≤ j) {f g : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ}
    (e : f ≫ δ j.succ = g ≫ δ i.castSucc) :
    ∃ k, f = k ≫ δ i ∧ g = k ≫ δ j := by
  have hm (x) : homEquiv f x ≠ i := by
    intro he
    have eq := congrArg (fun a => homEquiv a x) e
    simp [he, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.mpr h)] at eq
  obtain ⟨k,rfl⟩ := factor_of_miss f i hm
  rw [Category.assoc, δ_comp_δ h, ← Category.assoc, cancel_mono] at e
  exact ⟨k,rfl,e.symm⟩

lemma δ_injective : Function.Injective (@δ n) :=
  fun _ _ e => SimplexCategory.δ_injective (by simpa using congrArg incl e)

/-! ## Constructing semicosimplicial objects -/

variable {C : Type*} [Category* C]

namespace Build

variable (X : ℕ → C) (d : ∀ {n}, Fin (n+2) → (X n ⟶ X (n+1)))

def eval : {n : ℕ} → (⦋m⦌ₛ ⟶ ⦋n⦌ₛ) → (X m ⟶ X n)
  | 0, f => eqToHom (congrArg X (Nat.eq_zero_of_le_zero (le_of_hom f)))
  | n+1, f =>
    if h : m = n+1 then eqToHom (congrArg X h)
    else
      let e := factor_δ f ((le_of_hom f).lt_of_ne h)
      eval e.choose_spec.choose ≫ d e.choose

lemma eval_id : eval X d (𝟙 ⦋m⦌ₛ) = 𝟙 _ := by cases m <;> simp [eval]

lemma eval_factor (f : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ) (h : m < n+1) :
    ∃ g i, f = g ≫ δ i ∧ eval X d f = eval X d g ≫ d i := by
  rw [eval, dite_eq_right h.ne]
  exact ⟨_, _, (factor_δ f h).choose_spec.choose_spec, rfl⟩

variable (rel : ∀ {n} {i j : Fin (n+2)}, i ≤ j →
    d i ≫ d j.succ = d j ≫ d i.castSucc)
include rel

lemma eval_step (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (i : Fin (n+2)) :
    eval X d (f ≫ δ i) = eval X d f ≫ d i := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero (le_of_hom f)
    obtain ⟨g,j,e,h⟩ := eval_factor X d (f ≫ δ i) (by decide)
    rw [h]
    rw [end_eq f, end_eq g] at e ⊢
    simp only [Category.id_comp] at e
    rw [δ_injective e]
  | succ n ih =>
    have cmp {f g : ⦋m⦌ₛ ⟶ ⦋n+1⦌ₛ} {i j : Fin (n+3)}
        (h : j < i) (e : f ≫ δ i = g ≫ δ j) :
        eval X d f ≫ d i = eval X d g ≫ d j := by
      cases i using Fin.cases
      · exact False.elim (not_lt_of_ge (Fin.zero_le _) h)
      case succ i =>
        cases j using Fin.lastCases
        · exact False.elim (not_lt_of_ge (Fin.le_last _) h)
        case cast j =>
          have hij := Fin.castSucc_lt_succ_iff.mp h
          obtain ⟨k,rfl,rfl⟩ := diamond hij e
          rw [ih, ih, Category.assoc, Category.assoc, rel hij]
    obtain ⟨g,j,e,h⟩ := eval_factor X d (f ≫ δ i) ((le_of_hom f).trans_lt (Nat.lt_succ_self _))
    rw [h]
    rcases lt_trichotomy i j with hij|rfl|hij
    · exact cmp hij e.symm
    · rw [(cancel_mono _).mp e]
    · exact (cmp hij e).symm

lemma eval_comp (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) (g : ⦋n⦌ₛ ⟶ ⦋p⦌ₛ) :
    eval X d (f ≫ g) = eval X d f ≫ eval X d g := by
  induction g using hom_induction with
  | hid => simp [eval_id]
  | step g i ih => rw [← Category.assoc, eval_step X d rel, eval_step X d rel, ih, Category.assoc]

end Build

section
variable (X : ℕ → C) (d : ∀ {n}, Fin (n+2) → (X n ⟶ X (n+1)))
  (rel : ∀ {n} {i j : Fin (n+2)}, i ≤ j → d i ≫ d j.succ = d j ≫ d i.castSucc)

/-- Make a semicosimplicial object from cofaces and the coface relations. -/
@[implicit_reducible] def ofFaces
    (hr : ∀ {n} {i j : Fin (n+2)}, i ≤ j → d i ≫ d j.succ = d j ≫ d i.castSucc) :
    SemiSimplexCategory ⥤ C where
  obj a := X a.len
  map f := Build.eval X d f
  map_id _ := Build.eval_id ..
  map_comp f g := Build.eval_comp X d hr f g

@[simp] lemma ofFaces_obj (n : ℕ) : (ofFaces X d rel).obj ⦋n⦌ₛ = X n := rfl

@[simp] lemma ofFaces_map_δ (i : Fin (n+2)) : (ofFaces X d rel).map (δ i) = d i := by
  change Build.eval X d (δ i) = d i
  simpa [Build.eval_id] using Build.eval_step X d rel (𝟙 _) i

end

section
variable {X Y : SemiSimplexCategory ⥤ C}

def mkNatTrans (app : ∀ n, X.obj ⦋n⦌ₛ ⟶ Y.obj ⦋n⦌ₛ)
    (nat : ∀ {n} i, X.map (δ i) ≫ app (n+1) = app n ≫ Y.map (δ i)) :
    X ⟶ Y where
  app a := app a.len
  naturality := by
    rintro ⟨m⟩ ⟨n⟩ f
    change X.map f ≫ app n = app m ≫ Y.map f
    induction f using hom_induction with
    | hid => simp
    | step f i ih => rw [X.map_comp, Category.assoc, nat, ← Category.assoc, ih, Y.map_comp,
                         Category.assoc]

@[simp] lemma mkNatTrans_app (app : ∀ n, X.obj ⦋n⦌ₛ ⟶ Y.obj ⦋n⦌ₛ) (nat) (n : ℕ) :
    (mkNatTrans app nat).app ⦋n⦌ₛ = app n := rfl

end

/-! ## Vertices, fronts, backs -/

def vertex (i : Fin (n+1)) : ⦋0⦌ₛ ⟶ ⦋n⦌ₛ :=
  homEquiv.symm (.ofStrictMono (fun _ => i) (fun {x y} h =>
    False.elim (h.ne (@Subsingleton.elim (Fin 1) _ x y))))

@[simp] lemma homEquiv_vertex (i : Fin (n+1)) (j) : homEquiv (vertex i) j = i := by
  rw [vertex, Equiv.apply_symm_apply]; rfl

lemma vertex_comp (i : Fin (m+1)) (f : ⦋m⦌ₛ ⟶ ⦋n⦌ₛ) :
    vertex i ≫ f = vertex (homEquiv f i) := by ext; simp

def front (h : a+b=n) : ⦋a⦌ₛ ⟶ ⦋n⦌ₛ :=
  homEquiv.symm (.ofStrictMono (fun i => ⟨i, by simp; omega⟩) (fun _ _ h => h))

def back (h : a+b=n) : ⦋b⦌ₛ ⟶ ⦋n⦌ₛ :=
  homEquiv.symm (.ofStrictMono (fun i => ⟨a+i.val, by simp; omega⟩)
    (fun _ _ h => Nat.add_lt_add_left h _))

@[simp] lemma val_front (h : a+b=n) (i : Fin (a+1)) :
    (homEquiv (front h) i).val = i := by rw [front, Equiv.apply_symm_apply]; rfl
@[simp] lemma val_back (h : a+b=n) (i : Fin (b+1)) :
    (homEquiv (back h) i).val = a + i.val := by rw [back, Equiv.apply_symm_apply]; rfl

@[simp] lemma front_id : front (Nat.add_zero n) = 𝟙 _ := end_eq _
@[simp] lemma back_id : back (Nat.zero_add n) = 𝟙 _ := end_eq _

lemma front_zero : front (Nat.zero_add n) = vertex 0 := by ext i; simp
lemma back_zero : back (Nat.add_zero n) = vertex (Fin.last _) := by ext i; simp

lemma front_front (h : a+b=p) (k : p+c=n) (l : b+c=q) :
    front h ≫ front k = front (by omega : a+q=n) := by ext; simp

lemma back_back (h : b+c=q) (k : a+q=n) (l : a+b=p) :
    back h ≫ back k = back (by omega : p+c=n) := by ext; simp [← l, Nat.add_assoc]

lemma back_front (h : a+b=p) (k : p+c=n) (l : b+c=q) :
    back h ≫ front k = front l ≫ back (by omega : a+q=n) := by ext; simp

lemma edge_exists {i j : Fin (n+1)} (h : i < j) :
    ∃ e : ⦋1⦌ₛ ⟶ ⦋n⦌ₛ, δ 1 ≫ e = vertex i ∧ δ 0 ≫ e = vertex j := by
  let v : Fin 2 → Fin (n+1) := fun k => if k = 0 then i else j
  have hv : StrictMono v := by
    intro x y hxy
    have : x = 0 := by omega
    have : y = 1 := by omega
    subst x y
    simpa [v]
  refine ⟨homEquiv.symm (.ofStrictMono v hv), ?_, ?_⟩ <;>
    ext x <;> simp [v]
  rw [@Subsingleton.elim (Fin 1) _ x 0]; rfl

/-! ## Alternating sums -/

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def alt (f : Fin n → A) : A := ∑ i, sign i.val • f i

lemma alt_eq (f : Fin n → A) : alt f = ∑ i, (-1 : ℤ)^i.val • f i := by
  simp [alt, sign_natCast]

lemma alt_congr {f g : Fin n → A} (h : ∀ i, f i = g i) : alt f = alt g :=
  congrArg alt (funext h)

@[simp] lemma map_alt {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (g : F) (f : Fin n → A) : g (alt f) = alt fun i => g (f i) := by simp [alt]

@[simp] lemma alt_apply (f : Fin n → A →+ B) (x : A) :
    (alt f : A →+ B) x = alt (fun i => f i x) := map_alt (AddMonoidHom.eval x) f

@[simp] lemma alt_nil (f : Fin 0 → A) : alt f = 0 := by simp [alt]

lemma alt_succ (f : Fin (n+1) → A) :
    alt f = f 0 - alt (fun i => f i.succ) := by
  rw [alt, Fin.sum_univ_succ]
  simp [alt, sub_eq_add_neg]

lemma alt_last (f : Fin (n+1) → A) :
    alt f = alt (fun i => f i.castSucc) + sign n • f (Fin.last _) := by
  rw [alt, Fin.sum_univ_castSucc]
  simp [alt]

@[simp] lemma alt_zero : alt (fun _ : Fin n => (0 : A)) = 0 := by simp [alt]

lemma alt_add (f g : Fin n → A) :
    alt (fun i => f i + g i) = alt f + alt g := by simp [alt, smul_add, Finset.sum_add_distrib]

lemma alt_sub (f g : Fin n → A) :
    alt (fun i => f i - g i) = alt f - alt g := by simp [alt, smul_sub, Finset.sum_sub_distrib]

lemma alt_smul {R : Type*} [DistribSMul R A] (r : R) (f : Fin n → A) :
    alt (fun i => r • f i) = r • alt f :=
  (map_alt ({toFun := fun x => r • x, map_zero' := smul_zero _, map_add' := smul_add _}
     : A →+ A) f).symm

lemma alt_concat (h : a+b=n) (f : Fin n → A) :
    alt f = alt (fun i : Fin a => f ⟨i, by omega⟩) +
      sign a • alt (fun i : Fin b => f ⟨a+i.val, by omega⟩) := by
  subst n
  rw [alt, Fin.sum_univ_add]
  rw [← alt_smul]
  simp [alt, sign_add, mul_smul, smul_comm (sign _) (sign a)]
  rfl

-- Same induction as Betti.altSum_altSum (Geo/Betti/Basic);
-- reproduced with our sign, avoiding topology dependencies here.
lemma alt_alt (f : Fin (n+1) → Fin n → A)
    (h : ∀ i j : Fin n, i ≤ j → f j.succ i = f i.castSucc j) :
    alt (fun i => alt (f i)) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [alt_succ]
    have e : (fun i : Fin (n + 1) => alt (f i.succ)) =
        fun i => f 0 i - alt (fun j => f i.succ j.succ) := by
      funext i
      rw [alt_succ, h 0 i (Fin.zero_le i)]
      rfl
    rw [e, alt_sub, ih (fun i j => f i.succ j.succ), sub_zero, sub_self]
    intro i j hij
    exact h i.succ j.succ (Fin.succ_le_succ_iff.mpr hij)

private lemma val_δ (i : Fin (n+2)) (j : Fin (n+1)) :
    (homEquiv (δ i) j).val = if j.val < i.val then j.val else j.val + 1 := by
  rw [homEquiv_δ]
  unfold Fin.succAbove
  split <;> simp
  · assumption
  · exact le_of_not_gt (by assumption)

lemma aw_left (h : a+b=n) (ha : a+1+b=n+1) (i : Fin (a+1)) :
    front h ≫ δ ⟨i, by omega⟩ = δ i.castSucc ≫ front ha ∧
    back h ≫ δ ⟨i, by omega⟩ = back ha := by
  constructor <;> ext <;> simp [val_δ, -homEquiv_δ]
  split <;> omega

lemma aw_right (h : a+b=n) (hb : a+(b+1)=n+1) (i : Fin (b+1)) :
    front h ≫ δ ⟨a+1+i.val, by omega⟩ = front hb ∧
    back h ≫ δ ⟨a+1+i.val, by omega⟩ = δ i.succ ≫ back hb := by
  constructor <;> ext <;> simp [val_δ, -homEquiv_δ]
  · omega
  · split_ifs <;> omega

lemma aw_cut (ha : a+1+b=n) (hb : a+(b+1)=n) :
    δ (Fin.last _) ≫ front ha = front hb ∧
    δ 0 ≫ back hb = back ha := by
  constructor <;> ext <;> simp [val_δ, -homEquiv_δ] <;> omega

/-- Combinatorial Alexander–Whitney Leibniz identity.
Split faces at the cut; the two extra terms cancel. -/
lemma alt_aw (h : a+b=n) (ha : a+1+b=n+1) (hb : a+(b+1)=n+1)
    (φ : (⦋a⦌ₛ ⟶ ⦋n+1⦌ₛ) → (⦋b⦌ₛ ⟶ ⦋n+1⦌ₛ) → A) :
    alt (fun i => φ (front h ≫ δ i) (back h ≫ δ i)) =
      alt (fun i => φ (δ i ≫ front ha) (back ha)) +
      sign a • alt (fun i => φ (front hb) (δ i ≫ back hb)) := by
  rw [alt_last (fun i => φ (δ i ≫ front ha) (back ha)),
    alt_succ (fun i => φ (front hb) (δ i ≫ back hb)),
    alt_concat (by omega : a+1 + (b+1) = n+2)]
  simp [aw_left h ha, aw_right h hb, aw_cut ha hb, smul_sub]
  abel

end OAI.NumberTheory.Transcendence.Cx.Semi
