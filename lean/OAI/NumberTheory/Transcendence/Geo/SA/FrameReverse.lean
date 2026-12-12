module

public import OAI.NumberTheory.Transcendence.Geo.SA.FrameOps

/-! # Effectively reversing weak equivalences of frames

Construct an effective map in the other direction inducing the inverse
on cohomology. Idea: cone acyclic, so (by search) construct contracting
homotopy; extract one matrix component.

* `reverse`: given a weak equivalence, produce some effective
  reverse weak equivalence, with inverse law.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.FramePerf
open Betti Frame
open scoped BettiEff

def Acyclic (F : Frame) : Prop :=
  ∀ (A : Type) [AddCommGroup A], (F.cochain A).Acyclic

variable {F G : Frame} {A B : Type} [AddCommGroup A] [AddCommGroup B] {i j k : ℤ}

lemma Weak.acyclic {f : F ⟶ G} (hf : Weak f) : Acyclic (cone f) :=
  fun A _ => Cx.fiber.acyclic_iff.mpr (hf A)

/-! ## Filler search -/

lemma Acyclic.fill (h : Acyclic F) (c : F.gen i →₀ A)
    (hc : F.IsCycle c) : ∃ d, F.boundary rfl d = c := by
  let N := (F.boundary (A := A) (i := i) rfl).range
  let q := QuotientAddGroup.mk' N
  let x := F.adj.symm q
  have hq : F.adj x = q := F.adj.apply_symm_apply _
  have hx : (F.cochain _).Cycle x := by
    apply F.adj.injective
    rw [map_zero]
    refine AddMonoidHom.ext fun d => ?_
    rw [← adj_boundary, hq]
    exact (QuotientAddGroup.eq_zero_iff (N := N) _).mpr ⟨d,rfl⟩
  change c ∈ N
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change q c = 0
  rw [← hq]
  obtain ⟨y,e⟩ := Cx.exact_iff.mp (h _ i) x hx
  rw [← e, ← adj_boundary, hc.boundary_zero, map_zero]

abbrev Chains (F : Frame) (i : ℤ) := F.gen i →₀ ℤ

lemma find_solver :
    Can (EFR F, ALL _ : Acyclic F,
      FIND s : (i : ℤ) → Chains F i → Chains F (i+1),
        ∀ i c, F.IsCycle c → F.boundary rfl (s i c) = c) := by
  eff_intro' F h
  eff_apply can_choose_find ℤ (fun i => Chains F i → Chains F (i+1))
    (fun i s => ∀ c, F.IsCycle c → F.boundary rfl (s c) = c)
  · eff
  eff_intro i
  eff_apply can_choose_find (Chains F i) (fun _ => Chains F (i+1))
    (fun c d => F.IsCycle c → F.boundary rfl d = c)
  · eff
  eff_intro c
  eff_search
  · by_cases hc : F.IsCycle c
    · obtain ⟨d,e⟩ := h.fill c hc
      exact ⟨d,fun _ => e⟩
    · exact ⟨0,fun hc' => (hc hc').elim⟩
  · eff
  · eff

/-! ## Chain contraction -/

@[elab_as_elim] lemma induction_chain {motive : Chains F i → Prop} (c : Chains F i)
    (zero : motive 0)
    (add : ∀ c d, motive c → motive d → motive (c+d))
    (mul : ∀ (n : ℤ) c, motive c → motive (n • c))
    (unit : ∀ g, motive (Finsupp.single g 1)) : motive c :=
  Finsupp.induction_linear c zero add fun g n => by
    simpa using mul n _ (unit g)

/-- Degree +1 maps on integral chains. -/
abbrev Up (F : Frame) :=
  ∀ i j : ℤ, i+1=j → (Chains F i →+ Chains F j)

def Contracting (T : Up F) : Prop :=
  ∀ {i j k : ℤ} (u : i+1=j) (v : j+1=k) (c : Chains F j),
    F.boundary v (T j k v c) = c - T i j u (F.boundary u c)

section
variable (s : ∀ i, Chains F i → Chains F (i+1)) (b : ℤ)

def recur (i j : ℤ) (e : i+1=j) : Chains F i →+ Chains F j :=
  if _ : b ≤ i then
    Finsupp.liftAddHom fun g => AddMonoidHom.smul.flip (cast (congrArg (Chains F) e)
      (s i (Finsupp.single g 1 -
        recur (i-1) i (sub_add_cancel i 1)
          (F.boundary (sub_add_cancel i 1) (Finsupp.single g 1)))))
  else 0
termination_by (i-b+1).toNat
decreasing_by omega

lemma recur_contracting
    (hs : ∀ i c, F.IsCycle c → F.boundary rfl (s i c) = c)
    (hb : ∀ i, F.gen i → b ≤ i)
    {i j k : ℤ} (u : i+1=j) (v : j+1=k) (c : Chains F j) :
    F.boundary v (recur s b j k v c) = c - recur s b i j u (F.boundary u c) := by
  subst k
  obtain rfl : i = j-1 := by omega
  induction c using induction_chain with
  | zero => simp
  | add c d hc hd =>
    simp only [map_add, hc, hd]
    abel
  | mul n c hc =>
    rw [map_zsmul, map_zsmul, hc, map_zsmul, map_zsmul, smul_sub]
  | unit g =>
    have h := hb j g
    rw [recur, dite_eq_left h, Finsupp.liftAddHom_apply_single]
    have one (x : Chains F (j+1)) : AddMonoidHom.smul.flip x (1:ℤ) = x := one_smul ℤ x
    rw [cast_eq, one]
    apply hs
    rw [isCycle_iff _ u, map_sub,
      recur_contracting hs hb (sub_add_cancel (j-1) 1) u, boundary_boundary,
      map_zero, sub_zero, sub_self]
termination_by (j-b+1).toNat
decreasing_by omega

end

lemma contract :
    Can (EFR F, ALL _ : Acyclic F, FIND T : Up F, Contracting T) := by
  eff_intro' F h
  eff_obtain b hb : frBound F
  · eff
  eff_obtain s hs := find_solver F h
  · eff
  eff_use recur s b
  · eff_rec ih on i => (i-b+1).toNat
    eff_intro j e
    subst j
    rw [recur]
    simp only [cast_eq]
    eff_cases hi : b ≤ i
    · eff
    · rw [dite_eq_left hi]
      eff_have := ih (i-1) (by omega)
      · eff
      eff
    · rw [dite_eq_right hi]
      eff
  · exact recur_contracting s b hs hb

/-! ## Transpose contraction -/

/-- Natural contracting homotopy on cochains. -/
structure Contraction (F : Frame) where
  s {A : Type} [AddCommGroup A] {i j : ℤ} (u : i+1=j) :
    (F.cochain A).E j →+ (F.cochain A).E i
  eqn {A : Type} [AddCommGroup A] {i j k : ℤ} (u : i+1=j) (v : j+1=k)
      (x : (F.cochain A).E j) :
    (F.cochain A).d u (s u x) + s v ((F.cochain A).d v x) = x
  post {A B : Type} [AddCommGroup A] [AddCommGroup B] (p : A →+ B)
      {i j : ℤ} (u : i+1=j) (x : (F.cochain A).E j) :
    (F.post p).f i (s u x) = s u ((F.post p).f j x)

local notation "ev" => Frame.pair _ (AddMonoidHom.smul.flip : _ →+ ℤ →+ _)

lemma unit (x : (F.cochain A).E i) (g : F.gen i) :
    ev x (Finsupp.single g 1) = F.eval x g := by
  rw [pair_single]
  exact one_smul ℤ _

lemma unit_post (p : A →+ B) (x : (F.cochain A).E i) (c : Chains F i) :
    ev ((F.post p).f i x) c = p (ev x c) := by
  induction c using induction_chain with
  | zero => simp
  | add _ _ h e => simp [h,e]
  | mul _ _ h => rw [map_zsmul, h, map_zsmul, map_zsmul]
  | unit => rw [unit, eval_post, unit]

def lower (T : Up F) (u : i+1=j) :
    (F.cochain A).E j →+ (F.cochain A).E i where
  toFun x := F.eval.symm fun g => ev x (T i j u (Finsupp.single g 1))
  map_zero' := by simp; rfl
  map_add' _ _ := by rw [← map_add, map_add (F.pair _)]; rfl

lemma ev_lower (T : Up F) (u : i+1=j) (x : (F.cochain A).E j) (c : Chains F i) :
    ev (lower T u x) c = ev x (T i j u c) := by
  induction c using induction_chain with
  | zero => simp
  | add _ _ h e => simp [h,e]
  | mul _ _ h => rw [map_zsmul, h, map_zsmul, map_zsmul]
  | unit =>
    rw [unit]
    exact congrFun (F.eval.apply_symm_apply _) _

def contractionOfUp (T : Up F) (h : Contracting T) : Contraction F where
  s u := lower T u
  eqn u v x := by
    apply F.eval_ext
    intro g
    rw [← unit, ← unit, map_add, AddMonoidHom.add_apply, ← pair_boundary, ev_lower,
      ev_lower, ← pair_boundary, h u v, map_sub, add_sub_cancel]
  post p _ _ u x := by
    apply F.eval_ext
    intro g
    rw [← unit, ← unit, unit_post, ev_lower, ev_lower, unit_post]

def contractionData [CoReps F] (H : Contraction F) : ETask :=
  BCoef A, addGroupOps A ⟶ₑ INPUT i j, ALL u : i+1=j, getE (H.s (A := A) u)

lemma contract_cochain :
    Can (EFR F, ALL _ : Acyclic F, SOME H, contractionData (F := F) H) := by
  eff_intro' F h
  eff_obtain T hT := contract F h
  · eff
  eff_use contractionOfUp T hT
  eff_intro' A i j u x
  eff_change getE (F.eval.symm fun g => ev x (T i j u (Finsupp.single g 1)))
  eff

/-! ## Extract reverse -/

open Cx.fiber

variable (f : F ⟶ G)

/-- Include into the shifted summand. -/
def inc :
    (F.cochain A).E i →+ ((cone f).cochain A).E (i+1) where
  toFun x := mk 0 ((F.cochain A).reindex (by omega) x)
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

lemma d_inc (x : (F.cochain A).E i) :
    ((cone f).cochain A).d rfl (inc f x) = -inc f ((F.cochain A).d rfl x) := by
  ext <;> simp [cone, inc]

lemma post_inc (p : A →+ B) (x : (F.cochain A).E i) :
    ((cone f).post p).f (i+1) (inc f x) = inc f ((F.post p).f i x) := by
  ext <;> simp [cone, inc]

variable {f} (H : Contraction (cone f))

def reverseMap : G ⟶ F where
  pull A _ := {
    f i := fst.comp ((H.s rfl).comp (inc f))
    comm := by
      intro i j e x
      subst j
      have h := congrArg (fun x => fst x) (H.eqn rfl rfl (inc f x))
      dsimp only at h
      rw [d_inc, map_neg, ← sub_eq_add_neg, map_sub, fst_d] at h
      exact sub_eq_zero.mp h }
  naturality := by
    intro A B _ _ p
    ext i x
    have h := H.post p rfl (inc f x)
    rw [post_inc] at h
    exact congrArg (fun x => fst x) h

def IsInverse (f : F ⟶ G) (g : G ⟶ F) : Prop :=
  Weak g ∧ ∀ (A : Type) [AddCommGroup A] i,
    Function.LeftInverse ((g.pull A).H i) ((f.pull A).H i)

lemma reverse_left :
    Function.LeftInverse (((reverseMap H).pull A).H i) ((f.pull A).H i) := by
  intro a
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj a
  rw [Cx.Hom.H_cl _ hx, Cx.Hom.H_cl _ (hx.map _)]
  symm
  rw [Cx.cl_eq_cl hx ((hx.map _).map _)]
  let z : ((cone f).cochain A).E i := mk x 0
  have e := H.eqn (sub_add_cancel i 1) rfl z
  have d : ((cone f).cochain A).d rfl z = inc f ((f.pull A).f i x) := by
    ext <;> simp [cone, z, inc, hx.d_zero]
  rw [d] at e
  have h := congrArg (fun x => fst x) e
  dsimp only at h
  rw [map_add, fst_d] at h
  exact ⟨_, eq_sub_of_add_eq h⟩

lemma isInverse_reverse (hf : Weak f) :
    IsInverse f (reverseMap H) := by
  refine ⟨?_,fun _ _ _ => reverse_left H⟩
  intro A _ i
  have L := reverse_left (A := A) (i := i) H
  exact ⟨(L.rightInverse_of_surjective (hf A i).surjective).injective, L.surjective⟩

lemma reverse :
    Can (EFR F G, ALL (f : F ⟶ G) (_ : Weak f), frMap f ⟶ₑ
      SOME g, ensureE (IsInverse f g) (frMap g)) := by
  eff_intro' F G f hf +_
  eff_obtain H := contract_cochain (cone f) hf.acyclic
  · eff
  eff_use reverseMap H
  eff_split
  · eff_intro' A i x
    eff_change getE (fst (H.s rfl
      (mk 0 ((F.cochain A).reindex (by omega) x))))
    eff
  · exact isInverse_reverse H hf

end OAI.NumberTheory.Transcendence.Effective.FramePerf
