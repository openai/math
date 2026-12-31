module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Logic
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Graded

/-!
# Leading grades

`front P i` is the probe on Stack-coordinate i in the stack filtration.
In terms of semantic readings it hears all leading coefficients of
values heard by P (with earlier coefficients zero). Ranks add. Thus
one-sided inclusions often suffice to compute grades.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

variable {p : ℕ} [Fact p.Prime] {l : ℕ} {R S : Type} [CommRing R] [CommRing S]

def Lead (i : Fin l) (x : Stack p l R) (a : R) : Prop :=
  Stack.trunc i.isLt x = Stack.tail p i a

variable {i : Fin l} {x y : Stack p l R} {a b : R}

lemma Lead.add (h : Lead i x a) (k : Lead i y b) : Lead i (x+y) (a+b) := by
  rw [Lead,map_add,map_add,h,k]

lemma lead_iff : Lead i x a ↔ (∀ j, j < i → x.coeff j = 0) ∧ x.coeff i = a := by
  rw [Lead,Stack.tail_eq_snoc,Stack.ext_iff,Fin.forall_fin_succ']
  simp only [Stack.coeff_trunc,Stack.coeff_snoc_castSucc,Stack.coeff_zero]
  rw [← Stack.last,Stack.last_snoc]
  exact and_congr ⟨fun h j e => h ⟨j,e⟩,fun h j => h _ j.isLt⟩ Iff.rfl

lemma Lead.transport (h : Lead i x a) {z : Stack p l S}
    (f : Fin l → R → S) (hf : ∀ j, f j 0 = 0)
    (e : ∀ j, z.coeff j = f j (x.coeff j)) :
    Lead i z (f i a) := by
  rw [lead_iff] at *
  exact ⟨fun j hj => by rw [e, h.1 _ hj, hf], by rw [e,h.2]⟩

lemma Lead.map (h : Lead i x a) (f : R →+* S) :
    Lead i (Stack.map p l f x) (f a) :=
  h.transport (fun _ => f) (fun _ => map_zero f) (Stack.coeff_map p l f x)

lemma lead_cast {x : Stack p (l+1) R} :
    Lead i.castSucc x a ↔ Lead i (Stack.init x) a := by
  rw [Lead,Lead,Stack.trunc_trunc]; rfl

lemma lead_last {x : Stack p (l+1) R} :
    Lead (Fin.last l) x a ↔ x = Stack.tail p l a := by
  change Stack.trunc le_rfl x = _ ↔ _
  rw [Stack.trunc_self]; rfl

abbrev pile (p : ℕ) [Fact p.Prime] (l : ℕ) (R : Type) [CommRing R] [Finite R] :=
  labOf (Stack p l R)

open ALab

def lastFlag (p : ℕ) [Fact p.Prime] (l : ℕ) (R : Type) [CommRing R] [Finite R] :
    Flag (labOf R) (pile p (l+1) R) (pile p l R) where
  i := ⟨Stack.tail p l,True.intro⟩
  p := ⟨Stack.init.toAddMonoidHom,True.intro⟩
  σ := ⟨fun x => Stack.snoc x 0,True.intro⟩
  injective := Function.LeftInverse.injective (g := Stack.last) (Stack.last_tail p l)
  exact' x := by
    change Stack.init x = 0 ↔ ∃ a : R, Stack.tail p l a = x
    refine ⟨fun h => ⟨Stack.last x, Stack.ext_last (by rw [h,Stack.init_tail]) (Stack.last_tail ..)⟩,?_⟩
    rintro ⟨_,rfl⟩
    exact Stack.init_tail ..
  sec _ := Stack.init_snoc ..

variable [Finite R] {B : Bank} [Basis B]

def front : {l : ℕ} → Probe B (Stack p l R) → Fin l → Probe B R
  | 0, _ => Fin.elim0
  | l+1, P => Fin.lastCases (P.ker (lastFlag p l R)) (front (P.quot (lastFlag p l R)))

lemma front_cast (P : Probe B (Stack p (l+1) R)) (i : Fin l) :
    front P i.castSucc = front (P.quot (lastFlag p l R)) i := by simp only [front,Fin.lastCases_castSucc]

lemma front_last (P : Probe B (Stack p (l+1) R)) :
    front P (Fin.last l) = P.ker (lastFlag p l R) := by simp only [front,Fin.lastCases_last]

lemma read_front {M : Model B} {P : Probe B (Stack p l R)} {i : Fin l} {a} :
    M.Read (front P i) a ↔ ∃ x, M.Read P x ∧ ∀ j, Lead i (x j) (a j) := by
  induction l with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    induction i using Fin.lastCases with
    | last =>
      simp only [front_last,Model.read_ker,lead_last]
      refine ⟨fun h => ⟨_,h,fun _ => rfl⟩,?_⟩
      rintro ⟨_,h,e⟩
      rw [funext e] at h
      exact h
    | cast i =>
      rw [front_cast,ih]
      simp only [lead_cast,Model.read_quot]
      constructor
      · rintro ⟨_,⟨x,h,rfl'⟩,e⟩
        rw [funext rfl'] at e
        exact ⟨_,h,e⟩
      · rintro ⟨x,h,e⟩
        exact ⟨_,⟨_,h,fun _ => rfl⟩,e⟩

lemma sum_front (P : Probe B (Stack p l R)) : ∑ i, rk (front P i) = rk P := by
  induction l with
  | zero =>
    have e : P = floorQ := eq_by fun M x => by
      rw [show x = fun _ => (0 : Stack p 0 R) from funext fun _ => Subsingleton.elim _ _]
      exact iff_of_true (M.read_const _ _) (M.read_const _ _)
    simp [e,rk_floor]
  | succ l ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [front_cast,front_last,ih,Em.rk_quot_add_ker]

lemma front_mono {P Q : Probe B (Stack p l R)} (h : P ≤ Q) (i) : front P i ≤ front Q i :=
  le_by fun _ _ k => by
    obtain ⟨_,x,e⟩ := read_front.mp k
    exact read_front.mpr ⟨_,x.mono h,e⟩

lemma front_c (t : ℝ) (i : Fin l) :
    front (Em.c B.geo (pile p l R) t) i = Em.c B.geo (labOf R) t := by
  induction l with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    induction i using Fin.lastCases with
    | last => rw [front_last,Em.ker_c]
    | cast => rw [front_cast,Em.quot_c,ih]

lemma front_translate (P : Probe B (Stack p l R)) (t) (i) :
    front (P.translate t) i = (front P i).translate t := by
  induction l with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    induction i using Fin.lastCases with
    | last => rw [front_last,front_last,Em.ker_translate]
    | cast => rw [front_cast,front_cast,Em.quot_translate,ih]

lemma front_dist (P Q : Probe B (Stack p l R)) (i) :
    dist (front P i) (front Q i) ≤ dist P Q := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg]
  induction l with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    refine le_trans ?_ (Em.dist_quot_ker (lastFlag p l R) _ _)
    induction i using Fin.lastCases with
    | last => rw [front_last,front_last]; exact le_add_of_nonneg_left (sq_nonneg _)
    | cast =>
      rw [front_cast,front_cast]
      exact (ih ..).trans (le_add_of_nonneg_right (sq_nonneg _))

lemma grades_eq {f g : Fin l → Probe B R} (h : ∀ i, f i ≤ g i)
    (k : ∑ i, rk (g i) ≤ ∑ i, rk (f i)) (i) : f i = g i := by
  by_contra ne
  exact k.not_gt (Finset.sum_lt_sum (fun i _ => rk_strictMono.monotone (h i))
    ⟨i,Finset.mem_univ _,rk_strictMono (lt_of_le_of_ne (h i) ne)⟩)

lemma inf_strict {P Q : Probe B (Stack p l R)}
    (h : ∀ i, front (P ⊓ Q) i = front P i ⊓ front Q i) (i) :
    front P i ⊔ front Q i = front (P ⊔ Q) i := by
  refine grades_eq (f := fun i => front P i ⊔ front Q i) (g := front (P ⊔ Q))
    (fun i => sup_le (front_mono le_sup_left _) (front_mono le_sup_right _)) ?_ i
  rw [← add_le_add_iff_right (∑ i, rk (front (P ⊓ Q) i))]
  calc _ = rk P + rk Q := by rw [sum_front, sum_front, rk_sup_add_rk_inf]
       _ ≤ _ := by
         rw [← Finset.sum_add_distrib]
         simp only [h,rk_sup_add_rk_inf,Finset.sum_add_distrib,sum_front,le_rfl]

variable [Finite S]

section
variable (P : Probe B (Stack p l R)) (Q : Probe B (Stack p l S))
    (F : Stack p l S →+ Stack p l R) (g : Fin l → S →+ R)
    (hg : ∀ i x a, Lead i x a → Lead i (F x) (g i a))
include hg

lemma front_both (i) :
    both (front P i) (front Q i) (g i) ≤ front (both P Q F) i := by
  apply le_by
  intro M b h
  obtain ⟨x,h,k⟩ := read_front.mp h
  obtain ⟨a,h⟩ := Model.read_both.mp h
  exact Model.read_both.mpr ⟨read_front.mpr ⟨_,a,fun j => hg i _ _ (k j)⟩, read_front.mpr ⟨_,h,k⟩⟩

lemma front_listen (i) :
    front (listen P Q F) i ≤ listen (front P i) (front Q i) (g i) := by
  apply le_by
  intro M b h
  obtain ⟨a,s,t⟩ := Model.read_listen.mp h
  obtain ⟨x,u,s⟩ := read_front.mp s
  obtain ⟨y,v,t⟩ := read_front.mp t
  refine read_front.mpr ⟨fun j => x j + F (y j), Model.read_listen.mpr ⟨_,?_,v⟩,
    fun j => ?_⟩
  · simpa using u
  · exact sub_add_cancel (b j) (g i (a j)) ▸ (s j).add (hg i _ _ (t j))

lemma strict_listen
    (h : ∀ i, front (both P Q F) i ≤ both (front P i) (front Q i) (g i)) (i) :
    front (listen P Q F) i = listen (front P i) (front Q i) (g i) := by
  refine grades_eq (front_listen P Q F g hg) ?_ i
  rw [← add_le_add_iff_right (∑ i, rk (front (both P Q F) i))]
  conv_rhs => rw [sum_front,sum_front,rk_listen_add]
  have e i := (h i).antisymm (front_both P Q F g hg i)
  rw [← Finset.sum_add_distrib]
  simp only [e,rk_listen_add,Finset.sum_add_distrib,sum_front,le_rfl]

lemma front_pull (i) :
    pull (front P i) (labOf S) (g i) ≤ front (pull P (pile p l S) F) i := by
  simpa only [pull,floorQ,front_c] using front_both P floorQ F g hg i

end

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W
