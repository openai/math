module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Wire.WirePair

/-! # The clearance ratio specializes to one on the diagonal -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Wire
open AG Space GD _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {s : Pixel G} {d : ℕ}
variable {H : Hasse s d} {ι : X ⟶ Y} {n : ℤ}
variable {A B C : CommAlgCat.{0} k} {y z : Y A}
variable (w : H.Wire ι y) (t : H.Wire ι z)
variable {K : Type} [Field K] [Algebra k K]

/-- Two jigs agree over a common map. -/
def Same (f : A ⟶ B) : Prop :=
  Y.map f y = Y.map f z ∧ ∀ x ey ez, w.frame x f ey = t.frame x f ez

lemma same_map (p q : A ⟶ B) (g : B ⟶ C) (h : p ≫ g = q ≫ g) :
    Same (w.map p) (w.map q) g := by
  refine ⟨by rw [← Y.map_comp,h,Y.map_comp],fun x ey ez => ?_⟩
  unfold map Jig.map
  simp only
  congr 1

private lemma scalar_trivial (P : H.Proper n)
    {x : s.space (CommAlgCat.of k K)} {a} (h : s.gd.Edge a x x) :
    ∃ v, H.L.sheaf.act h v = v ∧ v ≠ 0 := by
  let p := point (s.inc.app x) ⊥
  by_contra! bad
  suffices g : ∀ m ≤ d+1, p ∈ (H.step m).set from (P.last ▸ g _ le_rfl : p ∈ (⊥ : Pixel G).set)

  intro m
  induction m with
  | zero =>
    intro _
    dsimp [p]
    rw [P.start, ← ptMap_point]
    apply s.mem
  | succ m ih =>
    intro hm
    let i : Fin (d+1) := ⟨m,hm⟩
    let z : (H.step i.val).space (CommAlgCat.of k K) :=
      ⟨x.val,(mem_red_iff _).mpr fun q => Subsingleton.elim (α := PrimeSpectrum K) ⊥ q ▸ ih (by omega)⟩
    obtain ⟨l,r,v,e⟩ := a
    have el : l = x := h.1
    have er : r = x := h.2
    subst l; subst r
    have he : (H.step i.val).gd.Edge ⟨z,z,v,e⟩ z z := ⟨rfl,rfl⟩
    have hp : point z ⊥ ∈ (H.sec i).zeroSet :=
      (H.sec i).mem_zeroSet (bad _ (H.invariant i he)) _
    rw [← P.zero, Set.mem_preimage, ptMap_point] at hp
    exact hp

variable {w t}
lemma Ratio.diagonal (P : H.Proper n)
    (inj : Function.Injective (ι.app (A := CommAlgCat.of k K)))
    {f : A ⟶ CommAlgCat.of k K} {x x' a} {h : s.gd.Edge a x x'} {ey ez r}
    (hr : Ratio w t f h ey ez r) (e : Same w t f) :
    f r = 1 := by
  have ex : x = x' := Subtype.ext (inj (ey.symm.trans (e.1.trans ez)))
  subst x'
  obtain ⟨v,hv,nz⟩ := scalar_trivial P h
  unfold Ratio at hr
  rw [e.2 _ _ ez] at hr
  let F := t.frame x f ez
  have : H.L.sheaf.act h v = f r • v := by
    rw [← F.coeff_smul_vec v, map_smul, hr, smul_comm]
  rw [hv] at this
  have g : F.coeff v ≠ (0 : K) := (map_ne_zero_iff _ F.coeffL.injective).mpr nz
  apply mul_right_cancel₀ g
  rw [one_mul]
  exact (F.coeff_smul _ _).symm.trans (congrArg _ this.symm)

lemma Ratio.diagonal_seal (P : H.Proper n)
    (inj : Function.Injective (ι.app (A := CommAlgCat.of k K)))
    (I : Ideal A)
    {x x' a} {h : s.gd.Edge a x x'} {ey ez r}
    (hr : Ratio w t (sealedMap I) h ey ez r) (f : A ⟶ CommAlgCat.of k K)
    (hf : I ≤ RingHom.ker f.hom) (e : Same w t f) :
    f r = 1 := by
  have hi : I.radical ≤ RingHom.ker f.hom :=
    (RingHom.ker_isPrime f.hom).radical ▸ Ideal.radical_mono hf

  let q : resin I ⟶ CommAlgCat.of k K :=
    CommAlgCat.ofHom (Ideal.Quotient.liftₐ _ f.hom fun _ hn => hi hn)
  have hq : sealedMap I ≫ q = f := by ext; rfl
  rw [← hq] at e ⊢
  exact (hr.map q).diagonal P inj e

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Wire
