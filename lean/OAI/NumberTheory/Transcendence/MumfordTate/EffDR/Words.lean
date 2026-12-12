module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Rep

/-! # Sums of words for differential forms

Elementary algebra: wedge, differential, naturality, surjectivity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.DWords

variable {A B : Type*} {i j : ℤ}

def base (a : A) : DWords A := [(a,[])]

def diff [One A] (l : DWords A) : DWords A :=
  l.map fun (a,bs) ↦ (1, a :: bs)

def subst (l : DWords A) (f : A → B) : DWords B :=
  l.map fun (a,bs) ↦ (f a, bs.map f)

def wedge [Mul A] (l m : DWords A) : DWords A :=
  l.flatMap fun (a,bs) ↦ m.map fun (c,ds) ↦ (a*c, bs ++ ds)

@[simp] lemma deg_nil : Deg ([] : DWords A) i := by simp [Deg]

@[simp] lemma deg_append (l m : DWords A) (i) : Deg (l ++ m) i ↔ l.Deg i ∧ m.Deg i := by
  simp [Deg, or_imp, forall_and]

@[simp] lemma deg_cons (a : A) (bs) (l : DWords A) (i) :
    Deg ((a, bs) :: l) i ↔ bs.length = i ∧ l.Deg i := by simp [Deg]

lemma deg_base (a : A) : (base a).Deg 0 := by simp [base]

lemma Deg.append {l m : DWords A} (hl : l.Deg i) (hm : m.Deg i) :
    Deg (l ++ m) i := by simp [hl, hm]

lemma Deg.diff [One A] {l : DWords A} (hl : l.Deg i) :
    l.diff.Deg (i+1) := by
  rintro t ht
  obtain ⟨⟨a,bs⟩,h,rfl⟩ := List.mem_map.mp ht
  simpa using hl _ h

lemma Deg.subst {l : DWords A} (hl : l.Deg i) (f : A → B) :
    (l.subst f).Deg i := by
  rintro t ht
  obtain ⟨⟨a,bs⟩,h,rfl⟩ := List.mem_map.mp ht
  simpa using hl _ h

lemma Deg.wedge [Mul A] {l m : DWords A} (hl : l.Deg i) (hm : m.Deg j) :
    (l.wedge m).Deg (i+j) := by
  rintro t ht
  obtain ⟨⟨a,bs⟩,h,h'⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨c,ds⟩,he,rfl⟩ := List.mem_map.mp h'
  simpa using congrArg₂ (· + ·) (hl _ h) (hm _ he)

section eval

variable [Ring B] (f d : A → B)

@[simp] lemma eval_nil : eval f d [] = 0 := rfl
@[simp] lemma eval_append (l m) : eval f d (l ++ m) = eval f d l + eval f d m := by simp [eval]
@[simp] lemma eval_cons (a bs l) :
    eval f d ((a, bs) :: l) = f a * (bs.map d).prod + eval f d l := rfl
@[simp] lemma eval_base (a) : eval f d (base a) = f a := by simp [base]

lemma eval_subst {X : Type*} (l : DWords X) (g : X → A) :
    eval f d (l.subst g) = eval (fun x ↦ f (g x)) (fun x ↦ d (g x)) l := by
  simp only [eval, subst, List.map_map, Function.comp_def]

lemma map_eval {C : Type*} [Ring C] (g : B →+* C) (l) :
    g (eval f d l) = eval (fun x ↦ g (f x)) (fun x ↦ g (d x)) l := by
  simp only [eval, map_list_sum, List.map_map, Function.comp_def, map_mul, map_list_prod]

lemma eval_wedge [Mul A] (h : ∀ a b, f (a*b) = f a * f b)
    (c : ∀ a y, f a * y = y * f a)
    (l m : DWords A) :
    eval f d (l.wedge m) = eval f d l * eval f d m := by
  induction l with
  | nil => simp [wedge]
  | cons x l ih =>
    rcases x with ⟨a,bs⟩
    simp only [wedge, List.flatMap_cons, eval_append]
    rw [← wedge, ih, eval_cons, add_mul]
    congr 1
    clear ih
    induction m with
    | nil => simp
    | cons y m ih =>
      rcases y with ⟨b,ds⟩
      rw [List.map_cons]
      dsimp only
      rw [eval_cons, eval_cons, ih, mul_add]
      rw [List.map_append, List.prod_append, h]
      rw [mul_assoc _ (f b), ← mul_assoc (f b), c b]
      simp only [mul_assoc]

end eval

section cdga

variable (T : CDGA) (f d : A → T)

lemma Deg.mem {l : DWords A} (h : l.Deg i) (hf : ∀ a, f a ∈ T.deg 0)
    (hd : ∀ a, d a ∈ T.deg 1) :
    eval f d l ∈ T.deg i := by
  have de (bs : List A) : (bs.map d).prod ∈ T.deg bs.length := by
    induction bs with
    | nil => exact T.one_mem
    | cons x bs ih => exact T.mul_mem_of_add_eq (by simp [add_comm]) (hd x) ih
  induction l with
  | nil => simp
  | cons t l ih =>
    rcases t with ⟨a, bs⟩
    obtain ⟨rfl,h'⟩ := (deg_cons ..).mp h
    exact add_mem (T.mul_mem_of_add_eq (zero_add _) (hf a) (de bs)) (ih h')

lemma eval_diff [One A] (h : f 1 = 1) (hd : ∀ a, T.d (f a) = d a)
    (l : DWords A) :
    eval f d l.diff = T.d (eval f d l) := by
  have de (bs : List A) : T.d (bs.map d).prod = 0 := by
    induction bs with
    | nil => exact T.d_one
    | cons x bs ih =>
      rw [List.map_cons, List.prod_cons, T.d_mul, ih, mul_zero, add_zero, ← hd, T.d_d, zero_mul]
  induction l with
  | nil => simp [diff]
  | cons t l ih =>
    rcases t with ⟨a,bs⟩
    change eval f d ((1, a::bs) :: diff l) = _
    rw [eval_cons, ih, h, one_mul, eval_cons, map_add, T.d_mul, hd, de, mul_zero, add_zero]
    rfl

end cdga

section forms

variable [CommRing A] {P : Prelog A} (D : Diff P)

lemma eval_forms_wedge (l m : DWords A) :
    eval D.of D.Dx (l.wedge m) = eval D.of D.Dx l * eval D.of D.Dx m :=
  eval_wedge _ _ (map_mul _) (fun a ↦ D.cdga.comm_deg_zero (D.of_mem a)) l m

lemma eval_forms_diff (l : DWords A) :
    eval D.of D.Dx l.diff = D.cdga.d (eval D.of D.Dx l) :=
  eval_diff _ _ _ (map_one _) D.d_of l

lemma Deg.forms_mem {l : DWords A} (h : l.Deg i) :
    eval D.of D.Dx l ∈ D.cdga.deg i :=
  h.mem _ _ _ D.of_mem D.Dx_mem

private lemma omega_words (h : ∀ x : P.M, IsUnit (P.α x)) (v : D.Omega) :
    ∃ l : DWords A, l.Deg 1 ∧ eval D.of D.Dx l = D.ι v := by
  induction v using Diff.omega_induction with
  | dx a =>
    exact ⟨[(1,[a])], by simp, by simp⟩
  | dlog x =>
    obtain ⟨u,hu⟩ := h x
    refine ⟨[(↑u⁻¹,[P.α x])], by simp, ?_⟩
    rw [eval_cons, eval_nil, add_zero, List.map_cons, List.prod_cons, List.map_nil,
      List.prod_nil, mul_one, D.Dx_α, ← mul_assoc, ← map_mul, ← hu, Units.inv_mul,
      map_one, one_mul, D.ι_dlog]
  | add v w hv hw =>
    obtain ⟨l,hl,el⟩ := hv
    obtain ⟨m,hm,em⟩ := hw
    exact ⟨_,hl.append hm, by simp [el,em]⟩
  | smul a v hv =>
    obtain ⟨l,hl,el⟩ := hv
    refine ⟨(base a).wedge l, (deg_base a).wedge hl, ?_⟩
    rw [eval_forms_wedge, eval_base, el, map_smul, D.smul_def]

lemma forms_words (h : ∀ x : P.M, IsUnit (P.α x))
    {x : D.Forms} (hx : x ∈ D.cdga.deg i) :
    ∃ l : DWords A, l.Deg i ∧ eval D.of D.Dx l = x := by
  refine GA.Exterior.deg_induction (p := fun i (x : D.Forms) _ ↦
    ∃ l : DWords A, l.Deg i ∧ eval D.of D.Dx l = x) hx ?_ ?_ ?_ ?_
  · intro; exact ⟨_,deg_nil, rfl⟩
  · intro a; exact ⟨_,deg_base a, eval_base _ _ _⟩
  · rintro v j x _ ⟨l,hl,rfl⟩
    obtain ⟨m,hm,em⟩ := omega_words D h v
    refine ⟨m.wedge l, add_comm (1 : ℤ) j ▸ hm.wedge hl, ?_⟩
    rw [eval_forms_wedge, em]; rfl
  · rintro j x y _ _ ⟨l,hl,rfl⟩ ⟨m,hm,rfl⟩
    exact ⟨_,hl.append hm, eval_append _ _ _ _⟩

end forms
end OAI.NumberTheory.Transcendence.Effective.DWords
