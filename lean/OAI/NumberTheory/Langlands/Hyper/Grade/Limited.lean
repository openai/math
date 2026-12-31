module

public import OAI.NumberTheory.Langlands.Hyper.Sub
public import OAI.NumberTheory.Langlands.Hyper.Construct

/-!
# Degreewise linear maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

namespace Grade

variable {k : Type} [Field k] {V W U : Type*}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]
  (g : Grade k V) {f f' : V →ₗ[k] W}

/-- Linear map concentrated in degree i. -/
def Single (i : ℤ) (f : V →ₗ[k] W) : Prop :=
  ∀ t x, f (g.scale t x) = (t:k)^i • f x

/-- Linear map concentrated in finitely many degrees. -/
def Limited (f : V →ₗ[k] W) : Prop :=
  ∃ s : Finset ℤ, ∀ i ∉ s, ∀ x, g.Homog i x → f x = 0

lemma limited_zero : g.Limited (0 : V →ₗ[k] W) := ⟨∅, fun _ _ _ _ => rfl⟩

variable {g}

lemma Limited.post (hf : g.Limited f) (u : W →ₗ[k] U) : g.Limited (u.comp f) :=
  hf.imp fun _ h i hi x hx => by rw [LinearMap.comp_apply,h i hi x hx,map_zero]

lemma Limited.pre {h : Grade k U} (hf : g.Limited f)
    (u : U →ₗ[k] V) (hu : h.Degree g 0 u) : h.Limited (f.comp u) :=
  hf.imp fun _ he i hi _ hx => he i hi _ (hu.pres hx)

lemma Limited.add (hf : g.Limited f) (hf' : g.Limited f') : g.Limited (f+f') := by
  obtain ⟨s,h⟩ := hf
  obtain ⟨t,h'⟩ := hf'
  refine ⟨s ∪ t, fun i hi x hx => ?_⟩
  simp only [Finset.mem_union,not_or] at hi
  simp [h i hi.1 x hx,h' i hi.2 x hx]

lemma Limited.smul (hf : g.Limited f) (c : k) : g.Limited (c • f) :=
  hf.imp fun _ he i hi x hx => by simp [he i hi x hx]

lemma single_zero (g : Grade k V) (i) : g.Single i (0 : V →ₗ[k] W) :=
  fun _ _ => by simp

variable (g W) in
def finDual : Submodule k (V →ₗ[k] W) where
  carrier := {f | g.Limited f}
  zero_mem' := g.limited_zero
  add_mem' := Limited.add
  smul_mem' := fun _ _ h => h.smul _

variable [CharZero k] {i j : ℤ}

lemma Single.kill (hf : g.Single i f) {x} (hx : g.Homog j x) (h : j ≠ i) : f x = 0 :=
  Homog.zero_of_ne (g := pure k W i) (fun t => by
    rw [pure_scale, ← hf,hx,map_smul]) homog_pure h

lemma Single.limited (hf : g.Single i f) : g.Limited f :=
  ⟨{i},fun _ hj _ hx => hf.kill hx (by simpa using hj)⟩

lemma single_proj (g : Grade k V) (f : V →ₗ[k] W) (i) :
    g.Single i (f.comp (g.proj i)) := by
  intro t x
  induction x using g.induction with
  | homog j x hx =>
    simp only [hx t, LinearMap.comp_apply,map_smul,hx.proj_eq]
    split
    · subst j; rfl
    · simp
  | add _ _ hx hy => simp only [map_add,hx,hy,smul_add]

lemma Limited.decomp (hf : g.Limited f) :
    ∃ s : Finset ℤ, ∑ i ∈ s, f.comp (g.proj i) = f := by
  obtain ⟨s,h⟩ := hf
  refine ⟨s,LinearMap.ext fun x => ?_⟩
  induction x using g.induction with
  | add _ _ hx hy => rw [map_add,hx,hy,map_add]
  | homog i x hx =>
    by_cases hi : i ∈ s
    · rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem i hi]
      · simp [hx.proj_self]
      · intro j _ hj; simp [hx.proj_eq,hj]
    · rw [LinearMap.sum_apply,Finset.sum_eq_zero,h i hi x hx]
      intro j hj
      simp [hx.proj_eq, show j ≠ i from fun e => hi (e ▸ hj)]

variable (g W)

def finDualGr : Grade k (g.finDual W) where
  scale t :=
    { toFun := fun f =>
        ⟨f.val.comp (g.scale t), Limited.pre f.prop _ (degree_zero_iff.mpr fun u x => by
          rw [← scale_mul, ← scale_mul, mul_comm])⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  spanning P homog add f := by
    let h (i) : g.finDual W := ⟨_, (g.single_proj f.val i).limited⟩
    obtain ⟨s,he⟩ := Limited.decomp f.prop
    have e : ∑ i ∈ s, h i = f := by
      apply (g.finDual W).subtype_injective
      rw [map_sum]
      exact he
    rw [← e]
    exact Finset.sum_induction h P add (homog 0 _ Weight.zero) fun i _ =>
      homog i _ fun t => Subtype.ext (LinearMap.ext (g.single_proj _ i t))

lemma finDualGr_scale (t f) :
    ((g.finDualGr W).scale t f).val = f.val.comp (g.scale t) := rfl

variable {W}

section
omit [CharZero k]

lemma homog_prod (h : Grade k W) {x} :
    (g.prod h).Homog i x ↔ g.Homog i x.1 ∧ h.Homog i x.2 :=
  ⟨fun hx => ⟨fun t => congrArg Prod.fst (hx t),fun t => congrArg Prod.snd (hx t)⟩,
    fun hx t => Prod.ext (hx.1 t) (hx.2 t)⟩

lemma homog_raise (m) {x} : (g.raise m).Homog i x ↔ g.Homog (i - m) x := by
  constructor
  · intro hx t
    rw [sub_eq_add_neg,add_comm,zpow_add₀ t.ne_zero,mul_smul,
      ← hx,raise_scale,zpow_neg,inv_smul_smul₀ (zpow_ne_zero m t.ne_zero)]
  · intro hx t
    rw [raise_scale,hx, smul_smul,← zpow_add₀ t.ne_zero,add_sub_cancel]

end

end Grade
end OAI.NumberTheory.Langlands.Hyper
