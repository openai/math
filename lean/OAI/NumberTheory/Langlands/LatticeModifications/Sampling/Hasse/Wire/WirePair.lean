module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Wire

/-! # Comparing two wires -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Wire
open AG Space GD _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {s : Pixel G} {d : ℕ}
variable {H : Hasse s d} {ι : X ⟶ Y} {n : ℤ}
variable {A B C : CommAlgCat.{0} k} {y z : Y A}
variable (w : H.Wire ι y) (t : H.Wire ι z)

private lemma amount {x x' : s.space B} {a} (h : s.gd.Edge a x x')
    (F : H.L.val.Frame x) (D : H.L.val.Frame x') :
    ∃ u : B, IsUnit u ∧ H.L.sheaf.act h F.vec = u • D.vec := by
  obtain ⟨v,e⟩ := (H.L.sheaf.act_bij h).2 D.vec
  let m := H.L.sheaf.act h F.vec
  refine ⟨_, isUnit_iff_exists_inv.mpr ⟨F.coeff v,?_⟩, (D.coeff_smul_vec m).symm⟩
  calc
    _ = D.coeff (H.L.sheaf.act h (F.coeff v • F.vec)) := by
      rw [map_smul,D.coeff_smul,mul_comm]
    _ = _ := by rw [F.coeff_smul_vec,e,D.coeff_vec]

private lemma eval_mul {i : Fin d} {f : A ⟶ B}
    (x x' : (H.step i.val).space B) {a}
    (h : s.gd.Edge a ((H.elm i).app x) ((H.elm i).app x')) (ey ez)
    {u : B} (hu : H.L.sheaf.act h (w.frame _ f ey).vec = u • (t.frame _ f ez).vec) :
    f (t.val i) = u * f (w.val i) := by
  obtain ⟨l,r,v,e⟩ := a
  have el : l = _ := h.1
  have er : r = _ := h.2
  subst l; subst r
  have he : (H.step i.val).gd.Edge ⟨x,x',v,e⟩ x x' := ⟨rfl,rfl⟩
  rw [w.read i x f ey, t.read i x' f ez, ← H.invariant i.castSucc he]

  suffices ∀ b, (t.frame _ f ez).coeff (H.L.sheaf.act h b) =
      u * (w.frame _ f ey).coeff b from this _
  intro b
  conv_lhs => rw [← (w.frame _ f ey).coeff_smul_vec b]
  rw [map_smul, hu, QC.Line.Frame.coeff_smul, QC.Line.Frame.coeff_smul,
    QC.Line.Frame.coeff_vec, mul_one, mul_comm]

private lemma eval_field (P : H.Proper n) {K : Type} [Field K] [Algebra k K]
    {i : Fin d} {f : A ⟶ CommAlgCat.of k K}
    {x x'} {a} (h : s.gd.Edge a x x') (ey ez) {u}
    (hu : H.L.sheaf.act h (w.frame _ f ey).vec = u • (t.frame _ f ez).vec)
    (hv : ∀ j, j < i → f (w.val j) = 0) :
    f (t.val i) = u * f (w.val i) := by
  have hx : point (s.inc.app x) ⊥ ∈ s.set := by rw [← ptMap_point]; apply s.mem
  have c := (w.cut P ey hx i.isLt.le).mpr hv
  have e : G.Edge a.val (s.inc.app x) (s.inc.app x') := by
    rw [← h.1, ← h.2]; exact a.edge
  have c' := (H.step i.val).stable (point a.val ⊥)
  rw [ptMap_point,ptMap_point,e.1,e.2] at c'
  exact eval_mul w t
    ⟨x.val,(mem_red_iff _).mpr fun p => Subsingleton.elim (α := PrimeSpectrum K) ⊥ p ▸ c⟩
    ⟨x'.val, (mem_red_iff _).mpr fun p => Subsingleton.elim (α := PrimeSpectrum K) ⊥ p ▸ c'.mp c⟩
    h ey ez hu


/-- Approximate agreement to leading order when earlier readings are small. -/
structure Follows (I : Ideal A) (xs ys : Fin d → A) (a : A) : Prop where
  unit : ∃ b, a * b - 1 ∈ I.radical
  error (i : Fin d) : ys i - a * xs i ∈ (I ⊔ Ideal.span (xs '' Set.Iio i)).radical

def Ratio (f : A ⟶ B) {x x'} {a} (h : s.gd.Edge a x x')
    (ey : Y.map f y = ι.app (s.inc.app x)) (ez : Y.map f z = ι.app (s.inc.app x'))
    (r : A) : Prop :=
  H.L.sheaf.act h (w.frame _ f ey).vec = f r • (t.frame _ f ez).vec

lemma Ratio.map {w t} {f : A ⟶ B} {x x'} {a} {h : s.gd.Edge a x x'} {ey ez} {r}
    (hr : Ratio (H := H) (ι := ι) (y := y) (z := z) w t f h ey ez r) (g : B ⟶ C) :
    Ratio w t (f ≫ g) (h.map g)
      (by rw [Y.map_comp,ey,s.inc.naturality,ι.naturality])
      (by rw [Y.map_comp,ez,s.inc.naturality,ι.naturality]) r := by
  unfold Ratio at *
  rw [← w.toJig.natural x f ey, ← t.toJig.natural x' f ez,
    QC.Line.Frame.vec_map, QC.Line.Frame.vec_map,
    ← H.L.sheaf.map_act g h _ rfl rfl rfl, hr, QC.map_smul']
  rfl

abbrev resin (I : Ideal A) := CommAlgCat.of k (A ⧸ I.radical)
abbrev sealedMap (I : Ideal A) : A ⟶ resin I :=
  CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I.radical)

lemma exists_follows (P : H.Proper n) (I : Ideal A)
    {x x'} {a} (h : s.gd.Edge a x x') (ey ez) :
    ∃ r, Ratio w t (sealedMap I) h ey ez r ∧ Follows I w.val t.val r := by
  have surj : Function.Surjective (sealedMap I) := Ideal.Quotient.mk_surjective
  obtain ⟨u,hu,e⟩ := amount h (w.frame _ _ ey) (t.frame _ _ ez)
  obtain ⟨r,rfl⟩ := surj u
  have hr : Ratio w t (sealedMap I) h ey ez r := e
  refine ⟨r,hr,?_,?_⟩
  · obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨b,rfl⟩ := surj v
    refine ⟨b,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    change sealedMap I (_ - _) = 0
    rw [map_sub,map_mul,hv,map_one,sub_self]
  intro i
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro m ⟨hm,hp⟩
  let p : PrimeSpectrum A := ⟨m,hp⟩
  have hn (c) : c ∈ m ↔ toResidue p c = 0 :=
    calc
      _ ↔ c ∈ (primeMap (toResidue p) ⊥).asIdeal := by rw [primeMap_toResidue]
      _ ↔ _ := Iff.rfl
  rw [hn,map_sub,map_mul,sub_eq_zero]

  have hi : I.radical ≤ m := hp.radical ▸ Ideal.radical_mono (sup_le_iff.mp hm).1
  let g : resin I ⟶ residueAlg p := CommAlgCat.ofHom
    (Ideal.Quotient.liftₐ I.radical (toResidue p).hom fun c hc => (hn c).mp (hi hc))
  have hv (j) (hj : j < i) : toResidue p (w.val j) = 0 :=
    (hn _).mp ((sup_le_iff.mp hm).2 (Ideal.subset_span ⟨_,hj,rfl⟩))
  exact eval_field w t P _ _ _ (hr.map g) hv

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Wire
