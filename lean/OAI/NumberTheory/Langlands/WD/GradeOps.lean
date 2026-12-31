module

public import OAI.NumberTheory.Langlands.WD.GradePrimitive
public import OAI.NumberTheory.Langlands.WD.Class
import OAI.NumberTheory.Langlands.FRep.Indecomp
import OAI.NumberTheory.Langlands.FRep.FRepExact

/-!
# Operations on monodromy grades and primitive quotients
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  (A B : WD k W) (j : ℤ) (m : ℕ)

open Function

section Dual

omit [CharZero k] [TopologicalSpace W] [WeilDegree W] in
private theorem dual_subquot (X : FRep k W) (S T : X.Subrep) (h : T ≤ S)
    (Sa Ta : X.dual.Subrep)
    (hs : Sa.toSubmodule = S.toSubmodule.dualAnnihilator)
    (ht : Ta.toSubmodule = T.toSubmodule.dualAnnihilator) :
    (X.dual.subquot Ta Sa).Iso (X.subquot S T).dual := by
  let r := (X.subtype S).dualMap
  let p := (X.inclusion h).dualMap
  let f : (X.dual.sub Ta).Hom (X.sub S).dual := r.comp (X.dual.subtype Ta)
  have hk : f.ker = X.dual.subInter Ta Sa := by
    apply SetLike.ext
    intro x
    change r x.val = 0 ↔ x.val ∈ Sa.toSubmodule
    rw [hs, Submodule.mem_dualAnnihilator]
    exact ⟨fun he y hy => congrArg (fun z => (X.sub S).pair z ⟨y, hy⟩) he,
           fun he => LinearMap.ext fun y => he _ y.property⟩
  have hp (x : X.dual) : p (r x) = 0 ↔ x ∈ Ta.toSubmodule := by
    rw [ht, Submodule.mem_dualAnnihilator]
    exact ⟨fun he y hy => congrArg (fun z => (X.sub T).pair z ⟨y, hy⟩) he,
           fun he => LinearMap.ext fun y => he _ y.property⟩
  have hr : f.range = p.ker := by
    apply SetLike.ext
    intro y
    constructor
    · rintro ⟨x,rfl⟩; exact (hp x.val).mpr x.property
    · have surj : Surjective r := (X.shortExact_sub_quot S).dual.surjective
      obtain ⟨x, rfl⟩ := surj y
      exact fun hy => ⟨⟨x, (hp x).mp hy⟩, rfl⟩
  have i : (X.dual.subquot Ta Sa).Iso ((X.sub S).dual.sub f.range) := by
    unfold FRep.subquot
    rw [← hk]
    exact ⟨f.quotKerEquivRange⟩
  have e := (X.shortExact_subquot h).dual
  refine i.trans ?_
  rw [hr, show p.ker = _ from e.ker]
  exact FRep.Iso.symm ⟨FRep.Hom.equivRange _ e.injective⟩

theorem fil_dual :
    A.dual.fil j = (A.fil (-j-1)).dualAnnihilator := by
  change Jordan.fil (-A.N.dualMap) j = (Jordan.fil A.N _).dualAnnihilator
  rw [← Jordan.fil_dual A.nilpotent, ← neg_one_smul k A.N.dualMap,
    Jordan.fil_smul (neg_ne_zero.mpr one_ne_zero)]

theorem gr_dual :
    (A.dual.gr j).Iso (A.gr (-j)).dual := by
  refine dual_subquot A.r _ _ (A.filSub_mono (by omega)) _ _ ?_ (A.fil_dual j)
  have e := A.fil_dual (j-1)
  rw [show -(j-1)-1 = -j by omega] at e
  exact e

theorem gr_dual' :
    (A.dual.gr j).Iso ((A.gr j).dual.tateWeil (-j)) := by
  refine (A.gr_dual j).trans ?_
  rw [← FRep.dual_tateWeil]
  exact (A.gr_neg j).dual

end Dual

theorem top_iso_of_gr_step (X : FRep k W)
    (h : (A.gr m).Iso (X.prod ((A.gr ↑(m+2 : ℕ)).tateWeil 1))) :
    (A.top m).Iso X :=
  FRep.iso_prod_cancel_right.mp ((A.gr_step m).symm.trans h)

theorem iso_top_iff_iso_gr :
    (∀ m, (A.top m).Iso (B.top m)) ↔ ∀ j, (A.gr j).Iso (B.gr j) := by
  constructor
  · intro h j
    rw [← FRep.cl_eq_iff, A.gr_sum (A.N_pow_large (le_max_left _ B.r.dim)),
      B.gr_sum (B.N_pow_large (le_max_right A.r.dim _))]
    exact Finset.sum_congr rfl fun m _ => ((h m).tateWeil _).cl
  · intro h m
    refine A.top_iso_of_gr_step m _ (((h m).trans (B.gr_step m)).trans ?_)
    exact (FRep.Iso.refl _).prod ((h _).symm.tateWeil 1)

theorem top_dual :
    (A.dual.top m).Iso ((A.top m).dual.tateWeil (-m)) := by
  let j : ℤ := ↑(m+2 : ℕ)
  apply top_iso_of_gr_step
  refine (A.gr_dual' m).trans (((A.gr_step m).dual.tateWeil _).trans ?_)
  refine ((FRep.dual_prod ..).tateWeil _).trans ?_
  rw [FRep.tateWeil_prod, FRep.dual_tateWeil, FRep.tateWeil_tateWeil]
  refine (FRep.Iso.refl _).prod ?_
  have h := (A.gr_dual' j).tateWeil 1
  rw [FRep.tateWeil_tateWeil, show -j+1 = -1 + -m by dsimp [j]; omega] at h
  exact h.symm

section

variable {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (f : W' →* W) (hf : Compatible f)
  (χ : W →* k) (hχ : IsOpen (χ.ker : Set W)) (a : kˣ) (b : ℤ)

theorem gr_comp : (A.comp f hf).gr j = (A.gr j).comp f := rfl

theorem top_comp : (A.comp f hf).top m = (A.top m).comp f := rfl

omit [CharZero k] [TopologicalSpace W] [WeilDegree W] in
private theorem subquot_twist {V : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (σ τ : Representation k W V) (h : ∀ g x, τ g x = χ g • σ g x)
    (S T : (FRep.of σ).Subrep) (S' T' : (FRep.of τ).Subrep)
    (hs : S'.toSubmodule = S.toSubmodule) (ht : T'.toSubmodule = T.toSubmodule) :
    (FRep.of τ).subquot S' T' = ((FRep.of σ).subquot S T).twist χ := by
  obtain ⟨s, ps⟩ := S'
  obtain ⟨t, pt⟩ := T'
  cases hs
  cases ht
  apply FRep.ext_action (k := k) (G := W) (V := (FRep.of σ).subquot S T)
  intro g x
  obtain ⟨x, rfl⟩ := (FRep.of σ).mkSubquot_surjective S T x
  change (FRep.of σ).mkSubquot S T ⟨τ g x.val, _⟩ =
    χ g • ((FRep.of σ).mkSubquot S T (((FRep.of σ).sub S).ρ g x))
  rw [← map_smul]
  exact congrArg _ (Subtype.ext (h g _))

theorem gr_twistChar : (A.twistChar χ hχ).gr j = (A.gr j).twist χ :=
  subquot_twist χ A.r.ρ (A.twistChar χ hχ).r.ρ (fun _ _ => rfl) _ _ _ _ rfl rfl

theorem top_twistChar : (A.twistChar χ hχ).top m = (A.top m).twist χ := by
  have h (n : ℕ) :
      ((A.twistChar χ hχ).coinvFil n).toSubmodule = (A.coinvFil n).toSubmodule :=
    Eq.refl ((LinearMap.ker (A.N ^ n)).map (LinearMap.range A.N).mkQ)
  refine subquot_twist χ A.coinv.ρ (A.twistChar χ hχ).coinv.ρ ?_ _ _ _ _ (h _) (h _)
  intro g x
  obtain ⟨x, rfl⟩ := A.coinvProjection_surjective x
  exact map_smul A.coinvProjection (χ g) (A.r.ρ g x)

theorem gr_unram : (A.unram a).gr j = (A.gr j).unram a := A.gr_twistChar ..

theorem gr_tate : (A.tate b).gr j = (A.gr j).tateWeil b := A.gr_unram ..

theorem top_unram : (A.unram a).top m = (A.top m).unram a := A.top_twistChar ..

theorem top_tate : (A.tate b).top m = (A.top m).tateWeil b := A.top_unram ..

theorem fil_scale {c : k} (hc : c ≠ 0) : (A.scale c).fil = A.fil :=
  Jordan.fil_smul hc

theorem gr_scale {c : k} (hc : c ≠ 0) : (A.scale c).gr j = A.gr j := by
  have h (i : ℤ) : (A.scale c).filSub i = A.filSub i :=
    Subrepresentation.ext (congrFun (A.fil_scale hc) i)
  exact congrArg₂ A.r.subquot (h _) (h _)

end


section Sums

private theorem iso_sum (F : WD k W → FRep k W)
    (map : ∀ {X Y : WD k W}, X.Hom Y → (F X).Hom (F Y))
    (comp : ∀ {X Y Z : WD k W} (g : Y.Hom Z) (f : X.Hom Y),
      map (g.comp f) = (map g).comp (map f))
    (add : ∀ {X Y : WD k W} (f g : X.Hom Y), map (f+g) = map f + map g)
    (id : ∀ X, map (Hom.id X) = 1) :
    (F (A.prod B)).Iso ((F A).prod (F B)) := by
  have step {X Y Z : WD k W} (g : Y.Hom Z) (f : X.Hom Y) (x : F X) :
      map g (map f x) = map (g.comp f) x := by rw [comp]; rfl
  have left (x : F A) : map (A.fst B) (map (A.inl B) x) = x := by
    rw [step, show (A.fst B).comp (A.inl B) = Hom.id A by ext; rfl, id]; rfl
  have right (x : F B) : map (A.snd B) (map (A.inr B) x) = x := by
    rw [step, show (A.snd B).comp (A.inr B) = Hom.id B by ext; rfl, id]; rfl
  refine iso_prod_of_ker (map (A.inl B)) (map (A.inr B)) (map (A.snd B))
    (LeftInverse.injective left) ?_ ?_
  · intro z
    constructor
    · rintro ⟨x, rfl⟩
      have h0 : map (0 : A.Hom B) = 0 := by
        simpa using (add (0 : A.Hom B) 0)
      rw [step, show (A.snd B).comp (A.inl B) = 0 by ext; rfl, h0]
      rfl
    · intro hz
      have h : (A.inl B).comp (A.fst B) + (A.inr B).comp (A.snd B) = Hom.id _ := by
        ext x; exact Prod.ext (add_zero x.1) (zero_add x.2)
      have h' := congrArg map h
      rw [add, comp, comp, id] at h'
      have e : map (A.inl B) (map (A.fst B) z) + map (A.inr B) (map (A.snd B) z) = z :=
        DFunLike.congr_fun h' z
      rw [hz, map_zero, add_zero] at e
      exact ⟨_, e⟩
  · simp_rw [right]
    exact bijective_id

theorem gr_prod : ((A.prod B).gr j).Iso ((A.gr j).prod (B.gr j)) :=
  iso_sum A B (gr · j) (fun f => f.mapGr j) (fun g f => g.mapGr_comp f j)
    (fun f g => f.mapGr_add g j) (Hom.mapGr_id · j)

theorem top_prod : ((A.prod B).top m).Iso ((A.top m).prod (B.top m)) :=
  iso_sum A B (top · m) (fun f => f.mapTop m) (fun g f => g.mapTop_comp f m)
    (fun f g => f.mapTop_add g m) (Hom.mapTop_id · m)

end Sums

namespace Class
variable (x y : Class k W)
  {ι : Type*} (s : Finset ι) (v : ι → Class k W)

def gr (x : Class k W) (j : ℤ) := (x.out.gr j).cl

@[simp] theorem gr_cl : A.cl.gr j = (A.gr j).cl := (A.out_cl.gr j).cl

@[simp] theorem gr_add : (x+y).gr j = x.gr j + y.gr j := by
  cases x; cases y; simp only [← cl_prod, gr_cl, ← FRep.cl_prod]
  exact (gr_prod ..).cl

@[simp] theorem gr_zero : (0 : Class k W).gr j = 0 := by
  rw [← cl_zero, gr_cl, ← FRep.Class.dim_eq_zero, FRep.Class.dim_cl]
  exact dim_gr_large _ (by simp)

def grHom (j : ℤ) : Class k W →+ FRep.Class k W :=
  ⟨⟨(gr · j), gr_zero j⟩, gr_add j⟩

@[simp] theorem gr_sum : (∑ i ∈ s, v i).gr j = ∑ i ∈ s, (v i).gr j :=
  map_sum (grHom j) v s

@[simp] theorem gr_nsmul (n : ℕ) : (n • x).gr j = n • x.gr j :=
  map_nsmul (grHom j) _ _

def top (x : Class k W) (m : ℕ) := (x.out.top m).cl

@[simp] theorem top_cl : A.cl.top m = (A.top m).cl := (A.out_cl.top m).cl

@[simp] theorem top_add : (x+y).top m = x.top m + y.top m := by
  cases x; cases y; simp only [← cl_prod, top_cl, ← FRep.cl_prod]
  exact (top_prod ..).cl

@[simp] theorem top_zero : (0 : Class k W).top m = 0 := by
  rw [← cl_zero, top_cl, ← FRep.Class.dim_eq_zero, FRep.Class.dim_cl]
  exact dim_top_large _ (by simp)

def topHom (m : ℕ) : Class k W →+ FRep.Class k W :=
  ⟨⟨(top · m), top_zero m⟩, top_add m⟩

@[simp] theorem top_sum : (∑ i ∈ s, v i).top m = ∑ i ∈ s, (v i).top m :=
  map_sum (topHom m) v s

@[simp] theorem top_nsmul (n : ℕ) : (n • x).top m = n • x.top m :=
  map_nsmul (topHom m) _ _

end Class

variable {ι : Type} [Finite ι] (D : ι → WD k W)

theorem gr_pi (j : ℤ) : ((pi D).gr j).Iso (FRep.pi fun i => (D i).gr j) := by
  let := Fintype.ofFinite ι
  simp only [← FRep.cl_eq_iff, ← Class.gr_cl, cl_pi, Class.gr_sum, FRep.cl_pi]

theorem top_pi (m : ℕ) : ((pi D).top m).Iso (FRep.pi fun i => (D i).top m) := by
  let := Fintype.ofFinite ι
  simp only [← FRep.cl_eq_iff, ← Class.top_cl, cl_pi, Class.top_sum, FRep.cl_pi]

end OAI.NumberTheory.Langlands.WD
