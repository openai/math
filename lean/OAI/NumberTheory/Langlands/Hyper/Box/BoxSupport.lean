module

public import OAI.NumberTheory.Langlands.Hyper.Box.Copies
public import OAI.NumberTheory.Langlands.Hyper.ConstantBox
public import OAI.NumberTheory.Langlands.Hyper.Rows

/-!
# Support lemma for the diagram (P3 §22)

Each vertex deletion acts as zero in the horizontal relative calculation by box
contraction to that vertex. Thus one-minus-deletion acts as identity; but composing
these for enough different vertices gives strict zero by support.

Combine with `Rows` and the calculation for the constant diagram.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {B Q : Type}
  [Ring B] [Algebra k B] [AddCommGroup Q] [Module k Q]

namespace Box

section

variable {A : Type*} [Ring A] [Algebra k A] (d : ℕ → A →ₐ[k] A)

inductive Light (j : ℤ) : A → Prop
  | zero : Light j 0
  | mono (s : Finset ℕ) (hj : s.card ≤ j) (x) (hx : ∀ a, d a x = if a ∈ s then 0 else x) :
    Light j x
  | add {x y} : Light j x → Light j y → Light j (x+y)

def cut : ℕ → A →ₗ[k] A
  | 0 => .id
  | n+1 => cut n - (d n).toLinearMap ∘ₗ cut n

variable {d} {i j : ℤ} {x y : A}

lemma Light.mul (hx : Light d i x) (hy : Light d j y) : Light d (i+j) (x*y) := by
  induction hx with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ ha hb => rw [add_mul]; exact ha.add hb
  | mono s hi x hx =>
    induction hy with
    | zero => rw [mul_zero]; exact .zero
    | add _ _ ha hb => rw [mul_add]; exact ha.add hb
    | mono t hj y hy =>
      refine .mono (s ∪ t) (by have := Finset.card_union_le s t; omega) _ ?_
      intro a
      rw [map_mul,hx,hy]
      by_cases e : a ∈ s <;> by_cases f : a ∈ t <;> simp [e,f]

lemma Light.kill (hx : Light d i x) (n : ℕ) (hn : i < n) : cut d n x = 0 := by
  induction hx with
  | zero => rw [map_zero]
  | add _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | mono s hi x hx =>
    have aux (m : ℕ) : cut d m x = 0 ∨ (cut d m x = x ∧ Finset.range m ⊆ s) := by
      induction m with
      | zero => exact Or.inr ⟨by rw [cut]; rfl,by simp⟩
      | succ m ih =>
        rw [cut,LinearMap.sub_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply]
        rcases ih with eq|⟨eq,sub⟩
        · exact Or.inl (by rw [eq,map_zero,sub_self])
        rw [eq,hx]
        split
        · rename_i hm
          exact Or.inr ⟨sub_zero _, by rw [Finset.range_add_one]; exact Finset.insert_subset hm sub⟩
        · exact Or.inl (sub_self _)
    refine (aux n).resolve_right (fun ⟨_,sub⟩ => ?_)
    have h := Finset.card_le_card sub
    rw [Finset.card_range] at h
    omega

end

variable {b : DGA k B} {g : Grade k Q} (r : Attach b g) [CharZero k]

def deletions (p : Box) (a : ℕ) : (copies r).V.obj p →ₐ[k] (copies r).V.obj p :=
  (drop r a (Finset.subset_insert ..)).toAlgHom

lemma single_light (p : Box) (i : ℕ) (x : Q) {j : ℤ} (hj : 1 ≤ j) :
    Light (deletions r p) j (Free.gen _ _ (Fam.single p i x)) := by
  refine .mono {i} (by simpa) _ fun a => ?_
  rw [deletions,Signed.Hom.toAlgHom_coe,drop_gen]
  split
  · rename_i hi
    obtain rfl := Finset.mem_singleton.mp hi
    refine (congrArg _ (Fam.ext ?_)).trans (map_zero _)
    intro l
    rw [map_zero,Fam.eval_omitAt,Fam.eval_single]
    split
    · rfl
    · next ne => rw [ite_eq_right (fun h => ne h.2.symm)]
  · rename_i hi
    refine congrArg _ (Fam.ext fun l => ?_)
    rw [Fam.eval_omitAt,Fam.eval_single]
    split
    · rename_i e
      subst l
      rw [ite_eq_right (fun h => hi (Finset.mem_singleton.mpr h.2.symm))]
    · rfl

lemma light (hb : b.From 0) (hg : g.From 1) (p : Box) :
    ∀ j x, ((copies r).V.str p).Homog j x → Light (deletions r p) j x := by
  apply Free.homog_induction
  · intro j x hx
    rcases lt_or_ge j 0 with hj|hj
    · rw [hb hj hx,map_zero]; exact .zero
    · refine .mono ∅ (by simpa) _ fun a => ?_
      rw [deletions,Signed.Hom.toAlgHom_coe,drop_base,ite_eq_right (by simp)]
  · intro j x hx
    rcases lt_or_ge j 1 with hj|hj
    · have e : x = 0 := Fam.ext fun i =>
        (hg hj ((Fam.degree_eval g i).pres hx)).trans (map_zero _).symm
      rw [e,map_zero]; exact .zero
    · clear hx
      induction x using Fam.induction with
      | zero => rw [map_zero]; exact .zero
      | add _ _ hx hy => rw [map_add]; exact hx.add hy
      | single => exact single_light r _ _ _ hj
  · exact fun _ _ _ _ _ => Light.add
  · exact fun _ _ _ _ _ _ => Light.mul

/-! Horizontal calculation -/

abbrev horizontal := (copies r).V.coeff.freeze

variable {a : ℕ} {r} {R : Resolution k} {m : ℤ}
  (f : Cycle R.toCoeff (horizontal r) m)

def bend (S : Bend a) :
    Cycle (R.toCoeff.pull S.F) (horizontal r) m :=
  .mk (fun p => (drop r a (S.growth p)).toLinearMap ∘ₗ f.app (S.F.obj p)) (by
    intro p q u x
    change (copies r).V.res u (drop r a _ _) =
      drop r a _ (f.app _ (R.res (S.F.map u) x))
    rw [res_drop,← f.natural]
    exact (drop_res r (S.F.map u) (S.growth p) _).symm)
    (fun p => by
      have h := (drop r a (S.growth p)).degree.comp (f.degree _)
      rw [zero_add] at h
      exact h)
    (fun p x => by
      have e : f.app _ ((R.dg _).d x) = 0 := (f.comm _ _).symm
      rw [LinearMap.comp_apply,LinearMap.comp_apply]
      change 0 = drop r a _ (f.app _ ((R.dg _).d x))
      rw [e,map_zero])

lemma bend_app (S : Bend a) (p x) :
    (bend f S).app p x = drop r a (S.growth p) (f.app (S.F.obj p) x) := rfl

abbrev del (a : ℕ) : Cycle R.toCoeff (horizontal r) m := bend f (start a)

lemma roof_del (h : ∀ p x, aug r p (f.app p x) = 0) (a : ℕ) :
    H.roof R (del f a) = 0 := by
  refine (contract_roof R a (bend f) ?_).trans ?_
  · intro S T α p x
    rw [bend_app,bend_app, ← f.natural]
    exact drop_res r (α.app p) (S.growth p) _
  · suffices bend f (star a) = 0 by rw [this,map_zero]
    refine Cycle.ext fun p x => (drop_apex r ((star a).growth p) _).trans ?_
    exact (congrArg (Free.base _ _) (h (apex a) x)).trans (map_zero _)

lemma vanish (hb : b.From 0) (hg : g.From 1) (j : ℤ)
    (hom : ∀ p x, ((copies r).V.str p).Homog j (f.app p x))
    (h : ∀ p x, aug r p (f.app p x) = 0) :
    H.roof R f = 0 := by
  have aux (n : ℕ) : ∃ f' : Cycle R.toCoeff (horizontal r) m, H.roof R f = H.roof R f' ∧
      (∀ p x, aug r p (f'.app p x) = 0) ∧
      ∀ p x, f'.app p x = cut (deletions r p) n (f.app p x) := by
    induction n with
    | zero => exact ⟨f,rfl,h,fun _ _ => by rw [cut]; rfl⟩
    | succ n ih =>
      obtain ⟨f',e,h',ef⟩ := ih
      refine ⟨f' - del f' n, by rw [map_sub,roof_del f' h',sub_zero,e], ?_, ?_⟩
      · intro p x
        rw [Cycle.sub_app,LinearMap.sub_apply,map_sub]
        exact sub_eq_zero.mpr (aug_drop r (Finset.subset_insert n _) _).symm
      · intro p x
        rw [cut,LinearMap.sub_apply,LinearMap.comp_apply,← ef]; rfl
  obtain ⟨f',e,_,ef⟩ := aux (j.toNat+1)
  have z : f' = 0 := Cycle.ext fun p x =>
    (ef p x).trans ((light r hb hg p j _ (hom p x)).kill _ (by omega))
  rw [e,z,map_zero]

variable (r)

/-- Support lemma. -/
theorem support (hb : b.From 0) (hg : g.From 1) :
    Function.Bijective ((copies r).base.onCoh ⊥) := by
  refine section_bijective _ (Rows.Criterion.bijective ?_)
  exact
    { p := fun p => ULift.moduleEquiv.symm.toLinearMap ∘ₗ (aug r p).toLinearMap
      cochain := ⟨fun u x => ULift.ext _ _ (aug_res r u x).symm,
        fun p t x => ULift.ext _ _ ((aug r p).degree t x)⟩
      retract := fun _ x => ULift.ext _ _ (Free.aug_base _ _ x.down)
      nonneg := fun p j hj _ hx => by
        have k := (light r hb hg p j _ hx).kill 0 (by omega)
        rw [cut] at k
        exact k
      vanish := fun _ _ _ z hz h =>
        vanish z hb hg _ hz fun p x => congrArg ULift.down (h p x) }

end Box
end OAI.NumberTheory.Langlands.Hyper
