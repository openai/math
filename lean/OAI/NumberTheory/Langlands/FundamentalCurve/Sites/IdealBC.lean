module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Membership

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

section algebra
variable {R S X Y : Type*} [CommRing R] [CommRing S] [CommRing X] [CommRing Y]
  [Algebra R S] [Algebra R X] [Algebra S Y] [Algebra R Y] [IsScalarTower R S Y]
  {p : X →ₐ[R] Y}

theorem expand_ideal (hp : IsBaseChange S p.toLinearMap) (I : Ideal X) :
    expand S p (I.restrictScalars R) = (I.map p).restrictScalars S := by
  refine le_antisymm (expand_le.mpr (fun _ h => Ideal.mem_map_of_mem p h)) ?_
  let M := I.restrictScalars R
  have h : (⊤ : Submodule R X) * M ≤ M :=
    Submodule.mul_le.mpr (fun x _ _ hy => I.mul_mem_left x hy)
  let N := expand S p M
  have hm : (⊤ : Submodule S Y) * N ≤ N := by
    have ht : expand S p (⊤ : Submodule R X) = ⊤ := expand_top (p := p.toLinearMap) hp
    rw [← ht]
    exact le_trans (expand_mul S p.toRingHom ⊤ M).ge (expand_mono S p h)
  let J : Ideal Y := { N with
    smul_mem' := fun x _ hy => hm (Submodule.mul_mem_mul (Submodule.mem_top (x := x)) hy) }
  show I.map p ≤ J
  exact Ideal.map_le_iff_le_comap.mpr (fun _ h => mem_expand S p (show _ ∈ M from h))

theorem map_comap_flat [Module.Flat R S] (hp : IsBaseChange S p.toLinearMap)
    (I : Ideal X) :
    (I.comap (algebraMap R X)).map (algebraMap R S) =
      (I.map p).comap (algebraMap S Y) := by
  let M := I.restrictScalars R
  have e := expand_comap (IsBaseChange.linearMap R S) hp (Algebra.linearMap R X)
    (Algebra.linearMap S Y)
    (fun r => by
      change algebraMap S Y (algebraMap R S r) = p (algebraMap R X r)
      rw [p.commutes, IsScalarTower.algebraMap_apply R S Y]) M
  have hi : expand S p.toLinearMap M = _ := expand_ideal hp I
  rw [hi] at e
  exact e

end algebra

variable {k : Type} [CommRing k]
variable {X T U P : Aff k}

theorem IsFlatMap.map_iInf {f : T ⟶ X} (hf : IsFlatMap f)
    {ι : Type*} [Finite ι] (I : ι → Ideal X.unop) :
    (⨅ i, I i).map (coeff f) = ⨅ i, (I i).map (coeff f) := by
  let := affAlg f
  have : Module.Flat X.unop T.unop := hf
  exact expand_iInf (IsBaseChange.linearMap X.unop T.unop) I

theorem IsFlatMap.map_comap {f : T ⟶ X} (hf : IsFlatMap f)
    {p : P ⟶ T} {q : P ⟶ U} {g : U ⟶ X} (sq : IsPullback p q f g) (I : Ideal U.unop) :
    (I.comap (coeff g)).map (coeff f) = (I.map (coeff q)).comap (coeff p) := by
  affine_pushout p q f g sq
  have : Module.Flat X.unop T.unop := hf
  exact map_comap_flat (S := T.unop)
    ((Algebra.isPushout_iff X.unop T.unop U.unop P.unop).mp inferInstance) I

theorem coeff_square {f : T ⟶ X} {p : P ⟶ T} {q : P ⟶ U} {g : U ⟶ X}
    (sq : IsPullback p q f g) (a : X.unop) :
    coeff p (coeff f a) = coeff q (coeff g a) :=
  congrArg (fun i : P ⟶ X => coeff i a) sq.w

namespace Joint
variable {ι : Type*} {Y : ι → Aff k} {f : ∀ i, Y i ⟶ X}

theorem lift_coeff (hf : Joint f) (flat : ∀ i, IsFlatMap (f i))
    (g : U ⟶ X) (I : Ideal X.unop) (d : U.unop)
    (h : ∀ i, ∃ (P : Aff k) (p : P ⟶ Y i) (q : P ⟶ U),
      IsPullback p q (f i) g ∧ ∃ x ∈ I.map (coeff (f i)), coeff p x = coeff q d) :
    ∃ a ∈ I, coeff g a = d := by
  let := affAlg g
  let M := Submodule.map (Algebra.linearMap X.unop U.unop) I
  suffices d ∈ M from Submodule.mem_map.mp this
  rw [mem_iff_colon_top]
  apply hf.ideal_top
  intro i
  obtain ⟨P,p,q,sq,x,hx,e⟩ := h i
  affine_pushout p q (f i) g sq
  have : Module.Flat X.unop (Y i).unop := flat i
  let bc := (Algebra.isPushout_iff X.unop (Y i).unop U.unop P.unop).mp inferInstance
  apply (mem_expand_iff bc).mp
  let N := expand (Y i).unop (coeff q) M
  change coeff q d ∈ N

  have incl : I.map (coeff (f i)) ≤ N.comap (Algebra.linearMap _ _) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change coeff p (coeff (f i) a) ∈ N
    rw [coeff_square sq]
    exact mem_expand _ _ (Submodule.mem_map.mpr ⟨a, ha, rfl⟩)
  rw [← e]
  exact incl hx

theorem glue_coeff [Finite ι] (hf : Joint f) (flat : ∀ i, IsFlatMap (f i))
    (x : ∀ i, (Y i).unop)
    (h : ∀ i j, ∃ (P : Aff k) (p : P ⟶ Y i) (q : P ⟶ Y j),
      IsPullback p q (f i) (f j) ∧ coeff p (x i) = coeff q (x j)) :
    ∃! a, ∀ i, coeff (f i) a = x i := by
  classical
  suffices ∀ s : Finset ι, ∃ a, ∀ i ∈ s, coeff (f i) a = x i by
    let ft := Fintype.ofFinite ι
    obtain ⟨a, ha⟩ := this Finset.univ
    exact ⟨a, fun i => ha i (Finset.mem_univ i), fun b hb =>
      hf.eq_of_coeff flat (fun i => (hb i).trans (ha i (Finset.mem_univ i)).symm)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s _ ih =>
    obtain ⟨a, ha⟩ := ih
    let y i := x i - coeff (f i) a
    have hy (i l : ι) : ∃ (P : Aff k) (p : P ⟶ Y i) (q : P ⟶ Y l),
        IsPullback p q (f i) (f l) ∧ coeff p (y i) = coeff q (y l) := by
      obtain ⟨P,p,q,sq,e⟩ := h i l
      exact ⟨P,p,q,sq,by unfold y; rw [map_sub, map_sub, e, coeff_square sq]⟩
    let I := ⨅ l : s, Ideal.comap (coeff (f l)) ⊥
    have hym (i : ι) : y i ∈ I.map (coeff (f i)) := by
      unfold I
      rw [(flat i).map_iInf, Ideal.mem_iInf]
      intro l
      obtain ⟨P,p,q,sq,e⟩ := hy i l
      rw [(flat i).map_comap sq, Ideal.map_bot, Ideal.mem_comap, e]
      simp [y, ha l l.2]
    obtain ⟨b, hb, e⟩ := hf.lift_coeff flat (f j) I (y j) (fun i => by
      obtain ⟨P,p,q,sq,e⟩ := hy i j
      exact ⟨P,p,q,sq,y i,hym i,e⟩)
    refine ⟨b + a, fun i hi => ?_⟩
    rw [map_add]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [e]; exact sub_add_cancel ..
    · have : coeff (f i) b = 0 := (Ideal.mem_iInf.mp hb) ⟨i,hi⟩
      rw [this, zero_add, ha i hi]

theorem glue_ideal [Finite ι] (hf : Joint f) (flat : ∀ i, IsFlatMap (f i))
    (I : ∀ i, Ideal (Y i).unop)
    (h : ∀ i j, ∃ (P : Aff k) (p : P ⟶ Y i) (q : P ⟶ Y j),
      IsPullback p q (f i) (f j) ∧ (I i).map (coeff p) = (I j).map (coeff q)) :
    ∃! J : Ideal X.unop, ∀ i, J.map (coeff (f i)) = I i := by
  let J := ⨅ i, Ideal.comap (coeff (f i)) (I i)
  have e (i) : J.map (coeff (f i)) = I i := by
    apply le_antisymm (Ideal.map_le_iff_le_comap.mpr (iInf_le _ i))
    unfold J
    rw [(flat i).map_iInf]
    refine le_iInf fun j => ?_
    obtain ⟨P,p,q,sq,he⟩ := h i j
    rw [(flat i).map_comap sq, ← he]
    exact Ideal.le_comap_map
  exact ⟨J, e, fun J' e' => le_antisymm
    (hf.ideal_le flat (fun i => ((e' i).trans (e i).symm).le))
    (hf.ideal_le flat (fun i => ((e' i).trans (e i).symm).ge))⟩

end Joint

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
