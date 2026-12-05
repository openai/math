module

public import OAI.Yamabe.Cohomology.Presheaf
import Mathlib.Order.Zorn

namespace OAI

/-! Descent by flabbiness. -/

set_option autoImplicit false
noncomputable section

namespace Yamabe.Cohomology.AlexanderSpanier.Presheaf
open TopologicalSpace

variable {X : Type*} [TopologicalSpace X]
  {F : Presheaf X} {U : Opens X}

structure Patch (P : ∀ V : Opens X, V ≤ U → F V → Prop) where
  V : Opens X
  e : V ≤ U
  a : F V
  satisfies : P V e a

theorem global (hf : F.Flabby)
    (P : ∀ V : Opens X, V ≤ U → F V → Prop)
    (loc : ∀ V e a, (∀ x ∈ V, ∃ W : Opens X, x ∈ W ∧ ∃ f : W ≤ V,
      P W (f.trans e) (F.res f a)) → P V e a)
    (step : ∀ V e a, P V e a → ∀ x ∈ U, ∃ W : Opens X, x ∈ W ∧ ∃ f b, P W f b ∧
      F.res (inf_le_left (b := V)) b = F.res inf_le_right a) :
    ∃ a, P U le_rfl a := by
  let R (x y : Patch P) := ∀ W (e : W ≤ x.V) (f : W ≤ y.V),
    F.res e x.a = F.res f y.a
  have : Std.Symm R := ⟨fun _ _ h W e f => (h W f e).symm⟩
  obtain ⟨S,hS,max⟩ := zorn_subset {s | s.Pairwise R} (by
    intro c hc cd
    exact ⟨⋃₀ c, (Set.pairwise_sUnion cd.directedOn).mpr (fun _ x => hc x),
      fun _ x => Set.subset_sUnion_of_mem x⟩)
  change S.Pairwise R at hS
  let V := ⨆ x : S, x.val.V
  have f (x : S) : x.val.V ≤ V := le_iSup (fun x : S => x.val.V) x
  have e : V ≤ U := iSup_le fun _ => Patch.e _
  obtain ⟨a,ha⟩ := hf.glue' _ (fun _ hx => Opens.mem_iSup.mp hx) f
    (fun i => i.val.a) (by
      rintro ⟨i,hi⟩ ⟨j,hj⟩
      by_cases h : i = j
      · subst j; rfl
      · exact hS hi hj h _ _ _)
  have pa : P V e a := loc _ _ _ (by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨_,hi,f i, (ha i).symm ▸ i.val.satisfies⟩)
  have l : U ≤ V := by
    intro x hx
    obtain ⟨W,hw,g,b,pb,hb⟩ := step _ _ _ pa x hx
    let q : Patch P := ⟨W,g,b,pb⟩
    have hpw : (insert q S).Pairwise R := by
      rw [Set.pairwise_insert_of_symm]
      refine ⟨hS, ?_⟩
      intro i hi _ T h₁ h₂
      let j : S := ⟨i,hi⟩
      change F.res (show T ≤ W from h₁) b = F.res h₂ j.val.a
      rw [← ha j, F.trans]
      have k : T ≤ W ⊓ V := le_inf h₁ (h₂.trans (f j))
      simpa using congrArg (F.res k) hb
    have hs : insert q S ⊆ S := max hpw (Set.subset_insert ..)
    exact f ⟨q,hs (Set.mem_insert ..)⟩ hw
  suffices ∀ W (g : W ≤ U), W = U → (∃ b, P W g b) → ∃ a, P U le_rfl a from
    this V e (le_antisymm e l) ⟨a,pa⟩
  rintro _ _ rfl h; exact h

variable {n : ℤ} {V W : Opens X}

theorem adjust (hf : F.Flabby)
    (e : V ≤ W) {a : F V} {b : F W} (ha : (F V).HasDegree n a) (hb : (F W).HasDegree n b)
    (hd : (F V).d (a - F.res e b) = 0)
    (hc : (F V).cl (a - F.res e b) = 0) :
    ∃ b', (F W).HasDegree n b' ∧ (F W).d b' = (F W).d b ∧
      (F W).cl b' = (F W).cl b ∧ F.res e b' = a := by
  obtain ⟨z,hz⟩ := ((F V).cl_zero hd).mp hc
  obtain ⟨t,rfl⟩ := hf.surj e z
  refine ⟨b + (F W).p n ((F W).d t), hb.add ((F W).hasDegree_p ..),
    by simp [(F W).d_project], by simp [(F W).pd], ?_⟩
  rw [map_add, ← (F.res e).p, ← (F.res e).d, hz,
    (ha.sub ((F.res e).maps_hasDegree hb)).eq, add_sub_cancel]

public section

/-- Separation of cohomology classes if cohomology vanishes one degree lower. -/
theorem eq_zero (hf : F.Flabby) (hz : F.Vanishes (n-1))
    (a : (F U).H) (ha : (F U).ClassHasDegree n a)
    (loc : ∀ x ∈ U, ∃ V : Opens X, x ∈ V ∧ ∃ e : V ≤ U, (F.res e).onCohomology a = 0) :
    a = 0 := by
  obtain ⟨a,hpa,hd,rfl⟩ := ha.rep
  let P V (e : V ≤ U) b := (F V).HasDegree (n-1) b ∧ (F V).d b = F.res e a
  obtain ⟨b,_,hb⟩ : ∃ b, P U le_rfl b := by
    refine global hf P ?_ ?_
    · intro V e b h
      constructor
      · refine hf.ext _ _ (fun x hx => ?_)
        obtain ⟨W,hw,f,hf,_⟩ := h x hx
        exact ⟨W,hw,f, by rw [← (F.res f).p, hf.eq]⟩
      · refine hf.ext _ _ (fun x hx => ?_)
        obtain ⟨W,hw,f,_,hf⟩ := h x hx
        exact ⟨W,hw,f, by rw [← (F.res f).d, hf, F.trans]⟩
    · rintro V e b ⟨hb,db⟩ x hx
      obtain ⟨W,hw,f,h⟩ := loc x hx
      rw [(F.res f).h_cl hd] at h
      obtain ⟨c,hc,dc⟩ := ((F.res f).maps_hasDegree hpa).primitive ((F.res f).dx hd) h
      have l : W ⊓ V ≤ W := inf_le_left
      have r : W ⊓ V ≤ V := inf_le_right
      have hdif : (F _).d (F.res r b - F.res l c) = 0 := by
        rw [map_sub,(F.res r).d,(F.res l).d,db,dc,F.trans,F.trans,sub_self]
      obtain ⟨c',hc',dc',_,eq⟩ := adjust hf l ((F.res r).maps_hasDegree hb) hc hdif
        (hz _ _ ((((F.res r).maps_hasDegree hb).sub ((F.res l).maps_hasDegree hc)).cl hdif))
      exact ⟨W,hw,f,c',⟨hc',dc'.trans dc⟩,eq⟩
  rw [F.self] at hb
  rw [← hb,(F U).cl_d]

theorem sep (hf : F.Flabby) (hz : F.Vanishes (n-1))
    (a b : (F U).H) (ha : (F U).ClassHasDegree n a) (hb : (F U).ClassHasDegree n b)
    (loc : ∀ x ∈ U, ∃ V : Opens X, x ∈ V ∧ ∃ e : V ≤ U,
      (F.res e).onCohomology a = (F.res e).onCohomology b) : a = b := by
  apply sub_eq_zero.mp
  refine eq_zero hf hz _ (ha.sub hb) (fun x hx => ?_)
  obtain ⟨V,hv,e,h⟩ := loc x hx
  exact ⟨V,hv,e, by rw [map_sub,h,sub_self]⟩

/-- Descent for cohomology if cohomology vanishes one degree lower. -/
theorem descent (hf : F.Flabby) (hz : F.Vanishes (n-1))
    {ι : Type*} (V : ι → Opens X) (cover : ∀ x ∈ U, ∃ i, x ∈ V i)
    (incl : ∀ i, V i ≤ U)
    (a : ∀ i, (F (V i)).H) (ha : ∀ i, (F (V i)).ClassHasDegree n (a i))
    (h : ∀ i j, (F.res (inf_le_left (b := V j))).onCohomology (a i) = (F.res inf_le_right).onCohomology (a j)) :
    ∃ b, (F U).ClassHasDegree n b ∧ ∀ i, (F.res (incl i)).onCohomology b = a i := by
  let P W (_e : W ≤ U) c := (F W).HasDegree n c ∧ (F W).d c = 0 ∧
    ∀ i T (f : T ≤ W) (g : T ≤ V i), (F.res f).onCohomology ((F W).cl c) = (F.res g).onCohomology (a i)
  suffices ∃ c, P U le_rfl c by
    obtain ⟨c,hc,hd,rep⟩ := this
    exact ⟨_, hc.cl hd, fun i => (rep i _ _ le_rfl).trans (F.self_h ..)⟩
  refine global hf P ?_ ?_
  · intro W e c hh
    have hc : (F W).HasDegree n c := hf.ext _ _ (by
      intro x hx
      obtain ⟨S,hs,f,hf,_⟩ := hh x hx
      exact ⟨S,hs,f, by rw [← (F.res f).p, hf.eq]⟩)
    have hd : (F W).d c = 0 := hf.ext _ _ (by
      intro x hx
      obtain ⟨S,hs,f,_,hf,_⟩ := hh x hx
      exact ⟨S,hs,f, by rw [← (F.res f).d,hf,map_zero]⟩)
    refine ⟨hc,hd,?_⟩
    intro i T f g
    refine sep hf hz _ _ ((F.res f).maps_classHasDegree (hc.cl hd)) ((F.res g).maps_classHasDegree (ha i)) ?_
    intro x hx
    obtain ⟨S,hs,k,_,_,rep⟩ := hh x (f hx)
    refine ⟨T ⊓ S,⟨hx,hs⟩,inf_le_left,?_⟩
    rw [F.trans_h,F.trans_h,← rep i _ inf_le_right _,
      ← (F.res k).h_cl hd, F.trans_h]
  · rintro W e c ⟨hc,hd,rep⟩ x hx
    obtain ⟨i,hi⟩ := cover x hx
    obtain ⟨b,hb,db,eb⟩ := (ha i).rep
    have l : V i ⊓ W ≤ V i := inf_le_left
    have r : V i ⊓ W ≤ W := inf_le_right
    obtain ⟨b',hb',db',eb',eq⟩ := adjust hf l ((F.res r).maps_hasDegree hc) hb
      (by rw [map_sub,(F.res r).dx hd, (F.res l).dx db, sub_self])
      (by rw [map_sub, ← (F.res r).h_cl hd, ← (F.res l).h_cl db,
               rep i _ r l, eb, sub_self])
    refine ⟨_,hi,incl i,b',⟨hb',db'.trans db,?_⟩,eq⟩
    intro j T f g
    rw [eb',eb]
    simpa using congrArg (F.res (le_inf f g)).onCohomology (h i j)

/-- Vanishing through degree n if local vanishing through degree n. -/
theorem z_of_loc (hf : F.Flabby) (hs : F.BoundedBelow)
    (hl : ∀ i ≤ n, ∀ U (a : (F U).H), (F U).ClassHasDegree i a →
      ∀ x ∈ U, ∃ V : Opens X, x ∈ V ∧ ∃ e : V ≤ U, (F.res e).onCohomology a = 0) :
    F.Vanishes n := by
  obtain ⟨b,hb⟩ := hs
  suffices ∀ k : ℕ, ∀ i ≤ n, i < b + k → F.Vanishes i by
    exact this (n - b + 1).toNat n le_rfl (by omega)
  intro k
  induction k with
  | zero => exact fun i _ hi U => hb U i (by simpa using hi)
  | succ k ih =>
    intro i hi hik U a ha
    exact eq_zero hf (ih (i-1) (by omega) (by omega)) a ha (hl i hi U a ha)

theorem z_of_basis (hf : F.Flabby) (hs : F.BoundedBelow)
    (hl : ∀ i ≤ n, ∀ x (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ (F V).Vanishes i) :
    F.Vanishes n := by
  apply z_of_loc hf hs
  intro i hi U a ha x hx
  obtain ⟨V,hv,e,hz⟩ := hl i hi x U hx
  exact ⟨V,hv,e,hz _ ((F.res e).maps_classHasDegree ha)⟩

theorem acyclic_of_basis (hf : F.Flabby) (hs : F.BoundedBelow)
    (hl : ∀ x (U : Opens X), x ∈ U →
      ∃ V : Opens X, x ∈ V ∧ V ≤ U ∧ ∀ i, (F V).Vanishes i) :
    ∀ i, F.Vanishes i := by
  intro i
  apply z_of_basis hf hs
  intro j _ x U hx
  obtain ⟨V,hv,e,hz⟩ := hl x U hx
  exact ⟨V,hv,e,hz j⟩

end

end Yamabe.Cohomology.AlexanderSpanier.Presheaf

end

end OAI
