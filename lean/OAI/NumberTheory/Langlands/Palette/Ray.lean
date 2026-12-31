module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Flash
public import OAI.NumberTheory.Langlands.CohomLow

/-!
# Ray to the local complex
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Hyper HeckeLFunctions

namespace Palette

variable {C D : Type 1} [SmallCategory C] [SmallCategory D] {A B : Arena}
  {L L' : Type} [AddCommGroup L] [Module ℂ L] [AddCommGroup L'] [Module ℂ L']
  {T : Trial ℂ C L} {U : Trial ℂ D L'} {P : Palette A L} {Q : Palette B L'}
  {X : C} {Y : D} {F G : Flash ℂ}

/-- Data to compare the global and local complexes through grade two. -/
structure Ray (P : Palette A L) (T : Trial ℂ C L) (X : C) (F : Flash ℂ) where
  aug : Arena.Augmentation A
  v : A.gr.piece 1 →ₗ[ℂ] F.V
  w : A.gr.piece 2 →ₗ[ℂ] F.W
  m : P.tie T X →ₗ[ℂ] F.M
  prod (x y) : F.μ (v x) (v y) = w ⟨_, A.homog_mul x.prop y.prop⟩
  comm (z) : F.p (m z) = w z.val.1

namespace Ray

variable (r : P.Ray T X F)

/-- Map on the base. -/
def base : A →ₗ[ℂ] F.R :=
  F.pack r.aug.L.toLinearMap (r.v ∘ₗ (A.gr.coord 1).toLinearMap) 0
    (r.w ∘ₗ (A.gr.coord 2).toLinearMap)

lemma a (x) : F.a (r.base x) = r.aug.L x := rfl
lemma b (x) : F.b (r.base x) = r.v (A.gr.coord 1 x) := rfl
lemma c (x) : F.c (r.base x) = 0 := rfl
lemma d (x) : F.d (r.base x) = r.w (A.gr.coord 2 x) := rfl

variable {i : ℤ} {x : A}

private lemma diff (hx : A.gr.Homog i x) {j} (e : i ≠ j) :
    A.gr.coord j x = 0 :=
  Subtype.ext ((hx.proj j).trans (ite_eq_right (Ne.symm e)))

lemma one : r.base 1 = 1 := by
  apply F.ext
  · rw [a,r.aug.one,F.a_one]
  · rw [b,diff A.homog_one (by decide),map_zero,F.b_one]
  · rw [c,F.c_one]
  · rw [d,diff A.homog_one (by decide),map_zero,F.d_one]

include r in
lemma scalar (hx : A.gr.Homog 0 x) : ∃ c : ℂ, x = c • 1 :=
  ⟨_, ((r.aug.const x).trans hx.proj_self).symm⟩

lemma form (hx : A.gr.Homog 1 x) : r.base x = F.form (r.v ⟨x,hx⟩) := by
  refine F.ext ?_ ?_ rfl ?_
  · rw [a,r.aug.kill hx (by decide),F.a_form]
  · rw [b,F.b_form]; exact congrArg _ (Subtype.ext hx.proj_self)
  · rw [d,diff hx (by decide),map_zero,F.d_form]

lemma last (hx : A.gr.Homog 2 x) : r.base x = F.last (r.w ⟨x,hx⟩) := by
  refine F.ext ?_ ?_ rfl ?_
  · rw [a,r.aug.kill hx (by decide),F.a_last]
  · rw [b,diff hx (by decide),map_zero,F.b_last]
  · rw [d,F.d_last]; exact congrArg _ (Subtype.ext hx.proj_self)

lemma other (hx : A.gr.Homog i x) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) :
    r.base x = 0 := by
  apply F.ext <;> rw [map_zero]
  · rw [a,r.aug.kill hx h0]
  · rw [b,diff hx h1,map_zero]
  · rw [c]
  · rw [d,diff hx h2,map_zero]

lemma homog (j) (hx : A.gr.Homog i x) : (F.gr j).Homog i (r.base x) := by
  by_cases h0 : i = 0
  · subst i
    obtain ⟨z,rfl⟩ := r.scalar hx
    rw [map_smul,one]
    exact (F.homog_one _).smul _
  by_cases h1 : i = 1
  · subst i; rw [r.form hx]; exact F.homog_form _ _
  by_cases h2 : i = 2
  · subst i; rw [r.last hx]; exact F.homog_last _ _
  rw [r.other hx h0 h1 h2]
  exact .zero

lemma mul (x y) : r.base (x*y) = r.base x * r.base y := by
  induction x using A.gr.induction with
  | add _ _ hx hy => rw [add_mul,map_add,map_add,add_mul,hx,hy]
  | homog i x hi _ hx =>
    induction y using A.gr.induction with
    | add _ _ hx hy => rw [mul_add,map_add,map_add,mul_add,hx,hy]
    | homog j y hj _ hy =>
      by_cases h : i = 0
      · subst i
        obtain ⟨z,rfl⟩ := r.scalar hx
        rw [smul_mul_assoc,one_mul,map_smul,map_smul,one,smul_mul_assoc,one_mul]
      by_cases g : j = 0
      · subst j
        obtain ⟨z,rfl⟩ := r.scalar hy
        rw [mul_smul_comm,mul_one,map_smul,map_smul,one,mul_smul_comm,mul_one]
      by_cases e : 2 < i+j
      · rw [F.high (r.homog 2 (A.homog_mul hx hy)) e]
        refine (F.high ?_ e).symm
        intro t
        rw [F.mult,r.homog 2 hx,r.homog 2 hy,
          smul_mul_assoc,mul_smul_comm,zpow_add₀ t.ne_zero,mul_smul]
      · have : i = 1 := by omega
        have : j = 1 := by omega
        subst i j
        rw [r.form hx,r.form hy,r.last (A.homog_mul hx hy)]
        apply F.ext <;> simp [r.prod]

lemma isMap : A.signed.dga.IsMap F.dga r.base where
  degree := .of_pres fun _ _ => r.homog 1
  one := r.one
  mul := r.mul
  comm x := by
    change F.diff _ = r.base 0
    simp [F.diff_eq,r.c]

/-- Image of generator. -/
def gen : P.family.packets T X →ₗ[ℂ] F.R :=
  F.slip ∘ₗ r.m ∘ₗ P.untie T r.aug X ∘ₗ (P.family.packetGr T X).proj 1

lemma gen_kill {x} (hx : (P.family.packetGr T X).Homog i x) (hi : i ≠ 1) :
    r.gen x = 0 := by
  simp [gen,hx.proj_eq,Ne.symm hi]

lemma gen_tied (z) : r.gen (P.tied T X z) = F.slip (r.m z) := by
  simp [gen,(P.homog_tied T X z).proj_self,P.untie_tied]

lemma gen_d (x) : F.diff (r.gen x) = r.base (A.relation.d (P.family.label T x)) := by
  induction x using (P.family.packetGr T X).induction with
  | add _ _ hx hy => simp [hx,hy]
  | homog i x hx =>
    by_cases hi : i = 1
    · subst i
      obtain ⟨z,rfl⟩ : ∃ z, P.tied T X z = x := ⟨_,P.tied_untie T r.aug hx⟩
      rw [r.gen_tied,P.label_tied,A.relation_d,A.mu_simpleQ,map_neg,r.last z.val.1.prop,
        F.diff_eq,F.c_slip,r.comm]
    rw [r.gen_kill hx hi,map_zero]
    by_cases hj : i < 1
    · rw [P.generators_from T X hj hx,map_zero,map_zero,map_zero]
    rw [F.high (r.homog 2 (A.relation.degree.homog
      (((P.family.packet_homog T).mp hx).1))) (by omega)]

local notation "S" => P.stage T

lemma exists_map :
    ∃ f : (S).V.obj X →ₗ[ℂ] F.R, ((S).V.str X).IsMap F.dga f ∧
      (∀ x, f ((S).sections.app X x) = r.base x) ∧
      ∀ x, f (P.gen T X x) = r.gen x := by
  refine P.slot.stage_free T A.relation r.isMap X r.gen (.of_pres ?_) r.gen_d
  intro i x hx
  by_cases hi : i = 1
  · subst i; exact F.homog_slip _ _
  · rw [r.gen_kill hx hi]; exact .zero

def map : ((S).V.str X).Hom F.dga := r.exists_map.choose_spec.1.hom

lemma map_base (x) : r.map ((S).sections.app X x) = r.base x :=
  r.exists_map.choose_spec.2.1 x

lemma map_gen (x) : r.map (P.gen T X x) = r.gen x :=
  r.exists_map.choose_spec.2.2 x

lemma map_knot (z) : r.map (P.knot T X z) = F.slip (r.m z) :=
  (r.map_gen _).trans (r.gen_tied z)

lemma internal : ((S).internal.gr X).Degree (F.gr 2) 0 r.map.toLinearMap := by
  refine (P.slot.stage_internal T A.relation (F.gr 2) (F.mult 2) X r.map.toLinearMap
    (map_mul r.map) ?_ ?_).degree
  · intro i x hx
    change (F.gr 2).Homog i (r.map ((S).sections.app X x))
    rw [map_base]
    exact r.homog 2 hx
  · intro i x hx
    change (F.gr 2).Homog (i+1) (r.map (P.gen T X x))
    rw [map_gen]
    by_cases hi : i = 1
    · subst i; exact F.homog_slip _ _
    · rw [r.gen_kill hx hi]; exact .zero

variable (s : Q.Ray U Y G) {f : A.Hom B} {g : T.M.obj X →ₗ[ℂ] U.M.obj Y}
  (h : P.Bridge T Q U f g) (k : F.Hom G)
  (hv : ∀ x, k.v (r.v x) = s.v (f.grade 1 x))
  (hw : ∀ x, k.w (r.w x) = s.w (f.grade 2 x))

include hv hw in
lemma natural_base (x) : k.map (r.base x) = s.base (f x) := by
  have coord (i) : f.grade i (A.gr.coord i x) = B.gr.coord i (f x) :=
    Subtype.ext (f.proj i x).symm
  apply G.ext <;> simp [a,b,c,d,hv,hw,coord,r.aug.natural s.aug f]

variable (hm : ∀ (z : P.tie T X) (z' : Q.tie U Y), f.grade 2 z.val.1 = z'.val.1 → g z.val.2 = z'.val.2 →
    k.m (r.m z) = s.m z')

include hm in
lemma natural_gen (x) : k.map (r.gen x) = s.gen (h.packets x) := by
  induction x using (P.family.packetGr T X).induction with
  | add _ _ hx hy => simp [hx,hy]
  | homog i x hx =>
    by_cases hi : i = 1
    case neg => rw [r.gen_kill hx hi,map_zero,s.gen_kill (h.degree.pres hx) hi]
    subst i
    obtain ⟨z,rfl⟩ : ∃ z, P.tied T X z = x := ⟨_,P.tied_untie T r.aug hx⟩
    let z' : Q.tie U Y := ⟨(f.grade 2 z.val.1, g z.val.2), by
      obtain ⟨l,e,d⟩ := h
      exact (e _).trans ((congrArg l z.prop).trans (d _).symm)⟩
    have e : h.packets (P.tied T X z) = Q.tied U Y z' := by
      refine Q.family.packets_ext U ?_ (fun φ => ?_)
      · rw [h.label,P.label_tied,Q.label_tied,f.mapQ_simpleQ]
      · rw [h.valF,P.val_tied,Q.val_tied,map_smul,f.arg_apply,map_one]; rfl
    rw [e,r.gen_tied,s.gen_tied]
    apply G.ext <;> simp [hm z z' rfl rfl]

include hv hw hm in
theorem natural (x) : k.map (r.map x) = s.map (h.map x) := by
  induction x using P.induction T X with
  | add _ _ hx hy => simp [hx,hy]
  | mul _ _ hx hy => simp [h.isMap.mul,hx,hy]
  | base => rw [map_base,h.base,map_base,r.natural_base s k hv hw]
  | gen => rw [map_gen,h.gen,map_gen,r.natural_gen s h k hm]

end Ray
end Palette
end OAI.NumberTheory.Langlands
