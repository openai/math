module

public import OAI.NumberTheory.Langlands.Hyper.HighBase
public import OAI.NumberTheory.Langlands.Hyper.Box

/-!
# Diagram on intervals (Type 1) Same proof with larger spaces for
base and probe families, still fitting in Type 1.
-/

@[expose] public section

noncomputable section

/-! ## From Copies -/

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {B Q : Type 1}
  [Ring B] [Algebra k B] [AddCommGroup Q] [Module k Q]

namespace Box.High

/-- Families supported in the face. -/
def families (k : Type) [Field k] (Q : Type 1) [AddCommGroup Q] [Module k Q] (p : Box) :
    Submodule k (ℕ → Q) where
  carrier := {x | ∀ i, i ∉ p.face → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hx hy i hi := by rw [Pi.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' _ _ hx i hi := by rw [Pi.smul_apply,hx i hi,smul_zero]

abbrev Fam (k : Type) [Field k] (Q : Type 1) [AddCommGroup Q] [Module k Q] (p : Box) :=
  ULift.{1} (families k Q p)

namespace Fam

variable {p q : Box}

def eval (i : ℕ) : Fam k Q p →ₗ[k] Q :=
  LinearMap.proj i ∘ₗ (families k Q p).subtype ∘ₗ ULift.moduleEquiv.toLinearMap

lemma ext {x y : Fam k Q p} (h : ∀ i, eval i x = eval i y) : x = y :=
  ULift.ext _ _ (Subtype.ext (funext h))

lemma eval_zero (x : Fam k Q p) (i) (hi : i ∉ p.face) : eval i x = 0 :=
  x.down.property i hi

variable {U : Type*} [AddCommGroup U] [Module k U]

def pack (f : ℕ → U →ₗ[k] Q) (h : ∀ i, i ∉ p.face → ∀ x, f i x = 0) :
    U →ₗ[k] Fam k Q p :=
  ULift.moduleEquiv.symm.toLinearMap ∘ₗ
    (LinearMap.pi f).codRestrict (families k Q p) (fun x i hi => h i hi x)

lemma eval_pack (f : ℕ → U →ₗ[k] Q) (h) (x : U) (i) :
    eval i (pack (p := p) f h x) = f i x := rfl

def res (u : q ⟶ p) : Fam k Q p →ₗ[k] Fam k Q q :=
  pack eval fun _ hi x => eval_zero x _ (mt (fun hm => face_mono u hm) hi)

def omitAt (a : ℕ) (h : p.face ⊆ insert a q.face) :
    Fam k Q p →ₗ[k] Fam k Q q :=
  pack (fun i => if i = a then 0 else eval i) (by
    intro i hi x
    split
    · rfl
    · rename_i ne
      exact eval_zero x i fun hi' => hi ((Finset.mem_insert.mp (h hi')).resolve_left ne))

lemma eval_omitAt (a : ℕ) (h : p.face ⊆ insert a q.face) (x : Fam k Q p) (i) :
    eval i (omitAt a h x) = if i = a then 0 else eval i x := by
  rw [omitAt,eval_pack]; split <;> rfl

/-- Single copy. -/
def single (p : Box) (i : ℕ) : Q →ₗ[k] Fam k Q p :=
  pack (fun j => if i ∈ p.face ∧ i = j then .id else 0) (by
    intro j hj x
    rw [ite_eq_right (fun ⟨hi,e⟩ => hj (e ▸ hi))]
    rfl)

lemma eval_single (p : Box) (i j) (x : Q) :
    eval (k := k) j (single p i x) = if i ∈ p.face ∧ i = j then x else 0 := by
  rw [single,eval_pack]; split <;> rfl

lemma sum_single (x : Fam k Q p) : ∑ i ∈ p.face, single (k := k) p i (eval i x) = x := by
  refine ext fun i => ?_
  by_cases hi : i ∈ p.face
  · rw [map_sum,Finset.sum_eq_single_of_mem _ hi,eval_single,ite_eq_left ⟨hi,rfl⟩]
    intro j _ ne; rw [eval_single,ite_eq_right (fun h => ne h.2)]
  · rw [eval_zero _ _ hi,eval_zero x _ hi]

@[elab_as_elim]
lemma induction {P : Fam k Q p → Prop} (x) (zero : P 0)
    (single : ∀ i x, P (single p i x)) (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  rw [← sum_single x]
  generalize p.face = s
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert _ _ hi ih => rw [Finset.sum_insert hi]; exact add _ _ (single ..) ih

variable (g : Grade k Q)

def scale (t : kˣ) : Fam k Q p →ₗ[k] Fam k Q p :=
  pack (fun i => g.scale t ∘ₗ eval i) (fun _ hi x => by
    rw [LinearMap.comp_apply,eval_zero x _ hi,map_zero])

lemma eval_scale (t) (x : Fam k Q p) (i) :
    eval i (scale g t x) = g.scale t (eval i x) := rfl

def gr (g : Grade k Q) (p : Box) : Grade k (Fam k Q p) where
  scale := scale g
  spanning P hom add x := by
    induction x using induction with
    | zero => exact hom 0 0 .zero
    | add _ _ hx hy => exact add _ _ hx hy
    | single i x =>
      induction x using g.induction with
      | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy
      | homog m x hx =>
        refine hom m _ fun t => ext fun j => ?_
        rw [eval_scale,map_smul,eval_single]
        split
        · exact hx t
        · rw [map_zero,smul_zero]

lemma degree_eval (i) :
    (gr g p).Degree g 0 (eval i) :=
  Grade.degree_zero_iff.mpr fun _ _ => rfl

lemma degree_pack {h : Grade k U} (f : ℕ → U →ₗ[k] Q)
    (hf : ∀ i, h.Degree g 0 (f i)) (support) :
    h.Degree (gr g p) 0 (pack f support) :=
  Grade.degree_zero_iff.mpr fun t x => ext fun i => (hf i).eq t x

lemma degree_omitAt (a) (h) :
    (gr g p).Degree (gr g q) 0 (omitAt a h) :=
  degree_pack g _ (fun _ => by split; exact Grade.degree_zero; exact degree_eval g _) _

def total (p : Box) : Fam k Q p →ₗ[k] Q :=
  ∑ i ∈ p.face, eval i

lemma total_apply (x : Fam k Q p) : total p x = ∑ i ∈ p.face, eval i x :=
  LinearMap.sum_apply ..

end Fam

abbrev copies {b : DGA k B} {g : Grade k Q} (r : Attach b g) : Labelled₁ Box r where
  gen :=
    { obj := Fam k Q
      res := Fam.res
      res_id := fun _ => LinearMap.ext fun _ => Fam.ext fun _ => rfl
      res_comp := fun _ _ _ => Fam.ext fun _ => rfl
      gr := Fam.gr g
      degree := fun _ => Grade.degree_zero_iff.mpr fun _ _ => Fam.ext fun _ => rfl }
  q := Fam.total
  degree p := Grade.degree_zero_iff.mpr fun t x => by
    rw [Fam.total_apply,Fam.total_apply,map_sum]; rfl
  natural {p q} u x := by
    rw [Fam.total_apply,Fam.total_apply]
    exact (Finset.sum_subset (face_mono u) (f := fun i => Fam.eval i x)
      (fun _ _ hi => Fam.eval_zero x _ hi)).symm

variable {b : DGA k B} {g : Grade k Q} (r : Attach b g)
  [CharZero k] {a : ℕ} {p q : Box}

/-- Drop one vertex and transport. Unlike actual restrictions, this doesn't
commute with the differential. -/
def drop (a : ℕ) (h : p.face ⊆ insert a q.face) :
    ((copies r).V.str p).toSigned.Hom ((copies r).V.str q).toSigned :=
  Free.lift (Free.incl _ _) (Free.gen _ _ ∘ₗ Fam.omitAt a h)
    ((Free.degree_gen _ _).comp (Fam.degree_omitAt g a h))

lemma drop_base (h : p.face ⊆ insert a q.face) (x) :
    drop r a h (Free.base _ _ x) = Free.base _ _ x := by
  rw [drop,Free.lift_base]; rfl

lemma drop_gen (h : p.face ⊆ insert a q.face) (x) :
    drop r a h (Free.gen _ _ x) = Free.gen _ _ (Fam.omitAt a h x) := by
  rw [drop,Free.lift_gen]; rfl

variable {p' q' : Box}

lemma drop_res (u : p ⟶ p') (h : p.face ⊆ insert a q.face) (x) :
    drop r a h ((copies r).V.res u x) = drop r a ((face_mono u).trans h) x := by
  induction x using Free.induction b.toSigned ((copies r).gen.gr p') with
  | base => rw [(copies r).tower.res_base,drop_base,drop_base]; rfl
  | gen =>
    rw [(copies r).tower.res_gen,drop_gen,drop_gen]
    exact congrArg _ (Fam.ext fun i => by rw [Fam.eval_omitAt,Fam.eval_omitAt]; rfl)
  | mul _ _ hx hy => rw [map_mul,map_mul,map_mul,hx,hy]
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]

lemma res_drop (u : q' ⟶ q) (h : p.face ⊆ insert a q.face) (x) :
    (copies r).V.res u (drop r a h x) =
      drop r a (h.trans (Finset.insert_subset_insert _ (face_mono u))) x := by
  induction x using Free.induction b.toSigned ((copies r).gen.gr p) with
  | base => rw [drop_base,drop_base,(copies r).tower.res_base]; rfl
  | gen =>
    rw [drop_gen,drop_gen,(copies r).tower.res_gen]
    refine congrArg _ (Fam.ext fun i => ?_)
    rw [Fam.eval_omitAt]
    exact Fam.eval_omitAt a h _ i
  | mul _ _ hx hy => rw [map_mul,map_mul,map_mul,hx,hy]
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]

abbrev aug (p : Box) : ((copies r).V.str p).toSigned.Hom b.toSigned := Free.aug _ _

lemma aug_gen (p : Box) (x) : aug r p (Free.gen _ _ x) = 0 := Free.lift_gen ..

lemma aug_res (u : p ⟶ q) (x) : aug r p ((copies r).V.res u x) = aug r q x := by
  induction x using Free.induction b.toSigned ((copies r).gen.gr q) with
  | base => rw [(copies r).tower.res_base,Free.aug_base,Free.aug_base]; rfl
  | gen => rw [(copies r).tower.res_gen,aug_gen,aug_gen]
  | mul _ _ hx hy => rw [map_mul,map_mul,map_mul,hx,hy]
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]

lemma aug_drop (h : p.face ⊆ insert a q.face) (x) :
    aug r q (drop r a h x) = aug r p x := by
  induction x using Free.induction b.toSigned ((copies r).gen.gr p) with
  | base => rw [drop_base,Free.aug_base,Free.aug_base]
  | gen => rw [drop_gen,aug_gen,aug_gen]
  | mul _ _ hx hy => rw [map_mul,map_mul,map_mul,hx,hy]
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]

lemma drop_apex (h : (apex a).face ⊆ insert a q.face) (x) :
    drop r a h x = Free.base _ _ (aug r (apex a) x) := by
  induction x using Free.induction b.toSigned ((copies r).gen.gr (apex a)) with
  | base => rw [drop_base,Free.aug_base]
  | gen x =>
    have e : Fam.omitAt a h x = 0 := Fam.ext fun i => by
      rw [Fam.eval_omitAt,map_zero]
      split
      · rfl
      · next ne => exact Fam.eval_zero x i (mt Finset.mem_singleton.mp ne)
    rw [drop_gen,aug_gen,e,map_zero,map_zero]
  | mul _ _ hx hy => rw [map_mul,map_mul,map_mul,hx,hy]
  | add _ _ hx hy => rw [map_add,map_add,map_add,hx,hy]

end Box.High
end OAI.NumberTheory.Langlands.Hyper
