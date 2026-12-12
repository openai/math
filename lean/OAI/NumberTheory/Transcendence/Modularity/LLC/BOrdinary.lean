module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BStable
public import OAI.NumberTheory.Transcendence.Modularity.LLC.BHighJet

/-!
# Ordinary labels via stabilizers

The marker at an ordinary interior point has a preferred line on the local
factor: the kernel. The local stabilizer is the conjugate of K1 associated
to that line. Importantly it **determines** the line, since the latter
detects fixedness under conjugates of a transvection. This leads to a
closed partition which extends uniquely and disjointly to cusps due to
the cusp stabilizer bound.
-/

open AlgebraicGeometry CategoryTheory

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.StrataSpec.Ordinary

open GLq Matrix

variable {q : Nat.Primes} {m n : Lvl}

public lemma pow_dvd {d : ℕ} (x : ℤ_[q]) :
    (q.val : ℤ_[q]) ^ d ∣ x ↔ PadicInt.toZModPow d x = 0 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]

public lemma not_unit (x : ℤ_[q]) : ¬ IsUnit x ↔ (q.val : ℤ_[q]) ∣ x := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p]
  rfl

public lemma one_plus_unit (x : ℤ_[q]) (h : (q.val : ℤ_[q]) ∣ x - 1) : IsUnit x := by
  by_contra hn
  have := dvd_sub ((not_unit x).mp hn) h
  rw [sub_sub_cancel] at this
  exact (not_unit _).mpr this isUnit_one

local notation "V" q:arg => (Fin 2 → ℤ_[q])

private lemma last_row {d : ℕ} (f : V q →+ ZMod (q.val ^ d)) (hf : Function.Surjective f) :
    ∃ k : GLq.K q, ∀ v, f v = PadicInt.toZModPow d (((integral q k).val *ᵥ v) 1) := by
  obtain rfl|hd := eq_or_ne d 0
  · have : Subsingleton (ZMod (q.val ^ 0)) := by rw [pow_zero]; infer_instance
    exact ⟨1, fun _ => Subsingleton.elim ..⟩
  have : NeZero (q.val ^ d) := ⟨pow_ne_zero _ q.property.ne_zero⟩
  let ρ := PadicInt.toZModPow (p := q.val) d
  have lin (a : ℤ_[q]) (v : V q) : f (a • v) = ρ a * f v := by
    obtain ⟨u,hu⟩ : (q.val : ℤ_[q]) ^ d ∣ a - (ρ a).val :=
      (pow_dvd _).mpr (by rw [map_sub,map_natCast,ZMod.natCast_zmod_val]; exact sub_self ..)
    conv_lhs => rw [sub_eq_iff_eq_add.mp hu]
    rw [add_smul,mul_smul, ← Nat.cast_pow,Nat.cast_smul_eq_nsmul,
      Nat.cast_smul_eq_nsmul,map_add,map_nsmul,map_nsmul,
      nsmul_eq_mul,ZMod.natCast_self,zero_mul,zero_add,nsmul_eq_mul,ZMod.natCast_zmod_val]
  let e (i : Fin 2) : V q := Pi.single i 1
  let a (i : Fin 2) : ℤ_[q] := (f (e i)).val
  have ha (v) : f v = ρ (a 0 * v 0 + a 1 * v 1) := by
    have hv : v = v 0 • e 0 + v 1 • e 1 := by ext i; fin_cases i <;> simp [e]
    conv_lhs => rw [hv,map_add,lin,lin]
    simp [a,mul_comm]
  obtain ⟨u,hu⟩ := hf 1
  let A := !![u 1,-u 0;a 0,a 1]
  have hA : IsUnit A.det := by
    apply one_plus_unit
    refine (dvd_pow_self _ hd).trans ((pow_dvd _).mpr ?_)
    rw [map_sub,map_one, ← hu, ha]
    change ρ _ - _ = _
    simp only [A,det_fin_two_of,neg_mul,sub_neg_eq_add]
    rw [mul_comm, mul_comm (u 0),add_comm,sub_self]
  refine ⟨(integral q).symm (GeneralLinearGroup.mk'' A hA), fun v => ?_⟩
  rw [MulEquiv.apply_symm_apply,ha,mulVec,dotProduct,Fin.sum_univ_two]
  rfl

variable {x : (X m).pt (kBar q)} {α : Mark m (kBar q)}

private lemma onto_q (hx : Models x α) (P : α.E.Pt) (hP : (q.val ^ m.depth q) • P = 0) :
    ∃ v, α.col (Col.single q v) = P := by
  have hm := hx.safe
  obtain ⟨u,hu⟩ := hx.onto P (by rw [show m.val • P = _ from congrArg (· • P) hm.away_mul.symm,mul_smul,hP,smul_zero])
  obtain ⟨v,rfl⟩ := Col.mod_surjective _ u
  rw [← Mark.col_apply] at hu
  refine ⟨Col.proj q v, sub_eq_zero.mp ?_⟩
  rw [← one_smul ℕ (_ - P),
    ← ((q.property.coprime_iff_not_dvd.mpr hm.not_dvd_away).pow_left (m.depth q)).gcd_eq_one,
    ← addOrderOf_dvd_iff_nsmul_eq_zero,Nat.dvd_gcd_iff]
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_dvd_iff_nsmul_eq_zero,
    smul_sub,α.killed_single hm,hP,sub_self,smul_sub,← hu]
  refine ⟨rfl, sub_eq_zero.mpr (α.away_col hm (funext fun i => ?_))⟩
  exact congrArg (fun t : ℤ_[q] => (t : ℚ_[q])) (congrFun (Col.proj_single ..) i)

@[expose] public def Frame (α : Mark m (kBar q)) (k : GLq.K q) : Prop :=
  ∀ v, α.col (Col.single q v) = 0 ↔
    (q.val : ℤ_[q]) ^ m.depth q ∣ ((integral q k⁻¹).val *ᵥ v) 1

public lemma exists_frame [EC.KernelTheory] [StableLaw] (hx : Models x α) (ho : ¬ isSS x) :
    ∃ k, Frame α k := by
  obtain ⟨e⟩ := (EC.KernelTheory.charLaw (kBar q) q).ordinary α.E
    (mt (ss_models hx).mpr ho) (m.depth q)
  let f : V q →+ α.E.torsion (q.val ^ m.depth q) :=
    (α.col.comp (Col.single q)).codRestrict _ (α.killed_single hx.safe)
  have hf : Function.Surjective f := fun P =>
    let ⟨v,hv⟩ := onto_q hx P.val P.property
    ⟨v,Subtype.ext hv⟩
  obtain ⟨k,hk⟩ := last_row (e.symm.toAddMonoidHom.comp f) (e.symm.surjective.comp hf)
  refine ⟨k⁻¹,fun v => ?_⟩
  rw [inv_inv,pow_dvd, ← hk v,AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom,map_eq_zero_iff _ e.symm.injective,Subtype.ext_iff]
  rfl

public lemma label_eq {d : ℕ} (k t : GLq.K q) :
    k • (1 : OL q d) = t • 1 ↔ red q d (k⁻¹ * t) 1 0 = 0 := by
  rw [eq_comm, ← inv_smul_eq_iff, ← mul_smul, OL.smul_one_eq_one, mem_K0_red]

public lemma Frame.col {k : GLq.K q} (hf : Frame α k) (t : GLq.K q) :
    k • (1 : OL q (m.depth q)) = t • 1 ↔ α.col (OL.col0 t) = 0 := by
  rw [label_eq, OL.col0,hf,mulVec_mulVec, ← Units.val_mul, ← map_mul,pow_dvd,red_apply]
  simp

private def Stabilizes (d : ℕ) (k t : GLq.K q) : Prop :=
  (red q d (k⁻¹ * t)).val 1 = (red q d k⁻¹).val 1

private lemma row_mul {R} [CommRing R] {a b : GL (Fin 2) R} (c : GL (Fin 2) R) :
    (a * c).val 1 = (b * c).val 1 ↔ a.val 1 = b.val 1 := by
  have h {a b c : GL (Fin 2) R} (h : a.val 1 = b.val 1) :
      (a * c).val 1 = (b * c).val 1 := congrArg (· ᵥ* c.val) h
  exact ⟨fun e => by simpa using h (c := c⁻¹) e, h⟩

private lemma stab_iff (d : ℕ) (k t : GLq.K q) :
    Stabilizes d k t ↔ (k⁻¹ * t * k).val ∈ K1 q d := by
  rw [mem_K1_red,Stabilizes, ← row_mul (red q d k), ← map_mul, ← map_mul,
    inv_mul_cancel,map_one]
  simp [funext_iff, Fin.forall_fin_two]

private lemma Stabilizes.congr {d : ℕ} {k k' t : GLq.K q} (h : Stabilizes d k t)
    (he : k • (1 : OL q d) = k' • 1) : Stabilizes d k' t := by
  have h₀ := (label_eq ..).mp he.symm
  unfold Stabilizes at *
  rw [show k'⁻¹ = k'⁻¹ * k * k⁻¹ from (mul_inv_cancel_right ..).symm,
    mul_assoc,map_mul,map_mul (red q d) (k'⁻¹ * k) k⁻¹]
  funext j
  rw [Units.val_mul,Units.val_mul,mul_apply,mul_apply,Fin.sum_univ_two,Fin.sum_univ_two]
  rw [h₀,zero_mul,zero_mul,h]

private def test (k : GLq.K q) :=
  k * (integral q).symm (G2.n _ 1) * k⁻¹

private lemma test_eq (d : ℕ) (k t : GLq.K q) :
    Stabilizes d k (test t) ↔ k • (1 : OL q d) = t • 1 := by
  have e : red q d ((integral q).symm (G2.n _ 1)) = G2.n _ 1 := by
    ext i j; rw [red_apply,MulEquiv.apply_symm_apply]
    fin_cases i <;> fin_cases j <;> simp
  rw [label_eq,Stabilizes, ← row_mul (red q d t), ← map_mul, ← map_mul,test,
    mul_assoc,mul_assoc _ t⁻¹ t,inv_mul_cancel,mul_one, ← mul_assoc,map_mul,e]
  simp [funext_iff,Fin.forall_fin_two,mul_apply,Fin.sum_univ_two]

private def Fixes (x : (X m).pt (kBar q)) (k : GLq.K q) : Prop :=
  (move (Dom.single_K m k.property)).pt x = x

private lemma stab_frame [Moves] (hx : Models x α) {k : GLq.K q} (hf : Frame α k)
    (t : GLq.K q) :
    Fixes x t ↔ Stabilizes (m.depth q) k t := by
  rw [Fixes,hx.local_stabilizes_iff t, Stabilizes]
  conv_lhs =>
    ext v
    rw [← sub_eq_zero, ← map_sub, ← map_sub,hf,mulVec_sub,mulVec_mulVec,
      ← Units.val_mul, ← map_mul,pow_dvd,Pi.sub_apply,map_sub,sub_eq_zero]
  constructor
  · intro h
    funext j
    rw [red_apply,red_apply]
    simpa using h (Pi.single j 1)
  · intro h v
    simp only [mulVec,dotProduct,map_sum,map_mul (PadicInt.toZModPow _), ← red_apply,h]

open Limits in
public lemma closed_eq {X Y : Scheme.{0}} [Y.IsSeparated] (f g : X ⟶ Y) :
    ∃ S : Set X, IsClosed S ∧ ∀ x : X.pt (kBar q),
      x.support ∈ S ↔ f.pt x = g.pt x := by
  refine ⟨_,(equalizer.ι f g).isClosedEmbedding.isClosed_range, fun x => ?_⟩
  rw [← Scheme.Hom.ac_mem_range]
  constructor
  · rintro ⟨y,rfl⟩
    rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, equalizer.condition]
  · intro h
    have e : x.hom ≫ f = x.hom ≫ g := congrArg Scheme.pt.hom h
    exact ⟨⟨equalizer.lift x.hom e⟩, Scheme.pt.ext (equalizer.lift_ι x.hom e)⟩

private def Lower (x : (X m).pt (kBar q)) (l : OL q (m.depth q)) : Prop :=
  ∀ k, k • (1 : OL q (m.depth q)) = l → ∀ t, Stabilizes (m.depth q) k t → Fixes x t

private lemma closed_lower (l : OL q (m.depth q)) :
    ∃ S : Set (ordinary q m), IsClosed S ∧ ∀ x ho, ⟨Fiber.ofPt x,ho⟩ ∈ S ↔ Lower x l := by
  choose Z hc he using fun t : GLq.K q => closed_eq (q := q) (move (Dom.single_K m t.property)) (𝟙 _)
  have hc' : IsClosed (⋂ k : GLq.K q, ⋂ (_ : k • (1 : OL q (m.depth q)) = l),
      ⋂ t, ⋂ (_ : Stabilizes (m.depth q) k t), Z t) :=
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ => hc _
  refine ⟨_, hc'.preimage ((Fiber.fst ..).continuous.comp continuous_subtype_val), fun x ho => ?_⟩
  simp only [Set.mem_preimage, Function.comp_apply,Fiber.fst_ofPt,Set.mem_iInter,he,
    Scheme.pt.pt_id]
  rfl

private def Upper (x : (X m).pt (kBar q)) (k : GLq.K q) : Prop :=
  ∀ t, Fixes x t → Stabilizes (m.depth q) k t

private lemma Lower.eq {l : OL q (m.depth q)} (hl : Lower x l)
    {k : GLq.K q} (hu : Upper x k) :
    k • (1 : OL q (m.depth q)) = l := by
  obtain ⟨a,rfl⟩ := MulAction.exists_smul_eq (GLq.K q) 1 l
  exact (test_eq ..).mp (hu _ (hl a rfl _ ((test_eq ..).mpr rfl)))

variable [Moves] [EC.KernelTheory] [StableLaw] [GoodLaw]

private lemma exists_upper (hm : Safe q m) (ho : ¬ isSS x) :
    ∃ k, Upper x k := by
  by_cases hy : x.support ∈ Y m
  · obtain ⟨α,hx⟩ := Models.exists_of_interior hm.good_kBar hy
    obtain ⟨k,hk⟩ := exists_frame hx ho
    exact ⟨k,fun t => (stab_frame hx hk t).mp⟩
  · obtain ⟨k,hk⟩ := GoodLaw.cusp_bound hm hy
    exact ⟨k,fun t ht => (stab_iff ..).mpr (hk t ht)⟩

private lemma partition (hm : Safe q m) :
    IsLabel ((ordinary q m).domRestrict label) ∧
    ∀ x : (X m).pt (kBar q), ¬ isSS x → Lower x (lab x) := by
  choose S hc he using fun l : OL q (m.depth q) => closed_lower l
  have cover (z : ordinary q m) : z ∈ ⋃ l, S l := by
    refine Fiber.of_models hm.good_kBar (isOpen_ordinary ..) (· ∈ ⋃ l, S l)
      (isClosed_iUnion_of_finite hc) ?_ z
    intro x α hx ho
    obtain ⟨k,hk⟩ := exists_frame hx ((ofPt_mem_ordinary _).mp ho)
    rw [Set.mem_iUnion]
    exact ⟨k • 1, (he _ _ _).mpr fun _ e t h => (stab_frame hx hk t).mpr (h.congr e)⟩
  have uniq {a b} {z} (ha : z ∈ S a) (hb : z ∈ S b) : a = b := by
    obtain ⟨x,⟨_,ho⟩,⟨ha,hb⟩,e⟩ := Fiber.exists_ofPt_mem
      (Z := Subtype.val '' (S a ∩ S b)) ⟨z, z, ⟨ha,hb⟩, rfl⟩
      (((hc a).inter (hc b)).isLocallyClosed.image .subtypeVal
        (isOpen_ordinary q m).isOpenEmbedding_subtypeVal.isOpen_range.isLocallyClosed)
    cases e.symm
    obtain ⟨k,hu⟩ := exists_upper hm ((ofPt_mem_ordinary x).mp ho)
    exact (((he _ _ _).mp ha).eq hu).symm.trans (((he _ _ _).mp hb).eq hu)
  choose f hf using fun z => Set.mem_iUnion.mp (cover z)
  have hl : IsLabel f := by
    constructor
    · intro U
      apply isClosed_compl_iff.mp
      have e : (f ⁻¹' U)ᶜ = ⋃ l : ↥(Uᶜ), S l := Set.ext fun z => by
        rw [Set.mem_iUnion]
        exact ⟨fun h => ⟨⟨f z,h⟩,hf z⟩, fun ⟨l,h⟩ =>
          show f z ∈ Uᶜ from uniq h (hf z) ▸ l.property⟩
      rw [e]
      exact isClosed_iUnion_of_finite fun l => hc _
    · intro x α hx ho t
      obtain ⟨k,hk⟩ := exists_frame hx ((ofPt_mem_ordinary _).mp ho)
      rw [← (((he _ x ho).mp (hf _)).eq (k := k) (fun s => (stab_frame hx hk s).mp))]
      exact hk.col t
  have h := isLabel_of_exists hm ⟨f,hl⟩
  obtain rfl := hl.unique h hm
  exact ⟨h,fun x ho => (he _ x ((ofPt_mem_ordinary x).mpr ho)).mp
    (hf ⟨_,(ofPt_mem_ordinary x).mpr ho⟩)⟩

private lemma fixes_iff (hm : Safe q m) (ho : ¬ isSS x)
    {k : GLq.K q} (hk : lab x = k • 1) (t : GLq.K q) :
    Fixes x t ↔ Stabilizes (m.depth q) k t := by
  have hl := (partition hm).2 x ho
  obtain ⟨a,ha⟩ := exists_upper hm ho
  exact ⟨fun h => (ha t h).congr ((hl.eq ha).trans hk), hl k hk.symm t⟩

private lemma fixes_test (hm : Safe q m) (ho : ¬ isSS x) (t : GLq.K q) :
    Fixes x (test t) ↔ lab x = t • 1 := by
  obtain ⟨k,hk⟩ := MulAction.exists_smul_eq (GLq.K q) 1 (lab x)
  rw [fixes_iff hm ho hk.symm,test_eq,hk]

private lemma lab_map' (x : (X m).pt (kBar q)) (σ : kBar q →+* kBar q) :
    lab (x.map σ) = lab x := by
  by_cases hm : Safe q m
  · by_cases ho : isSS x
    · rw [lab_of_isSS ho, lab_of_isSS ((isSS_map ..).mpr ho)]
    obtain ⟨k,hk⟩ := MulAction.exists_smul_eq (GLq.K q) 1 (lab x)
    rw [← hk, ← fixes_test hm (mt (isSS_map ..).mp ho), Fixes, Scheme.pt.pt_map,
      show (move (Dom.single_K m (test k).property)).pt x = x from (fixes_test hm ho k).mpr hk.symm]
  · rw [lab,lab,label_unsafe _ hm,label_unsafe _ hm]

private lemma lab_move' {g} (hm : Safe q m) (hg : Dom m n g) (h : g q ∈ GLq.K q)
    {x : (X n).pt (kBar q)} (ho : ¬ isSS x) :
    lab ((move hg).pt x) =
      (⟨g q,h⟩ : GLq.K q)⁻¹ • OL.reduce (Lvl.depth_mono q hg.le) (lab x) := by
  let u : GLq.K q := ⟨_,h⟩
  obtain ⟨k,hk⟩ := MulAction.exists_smul_eq (GLq.K q) 1 (lab x)
  have e : move hg ≫ move (Dom.single_K m (test (u⁻¹ * k)).property) =
      move (Dom.single_K n (test k).property) ≫ move hg := by
    rw [move_comp,move_comp]
    refine move_congr ?_
    ext r : 1
    obtain rfl|hne := eq_or_ne r q
    · simpa [GLAd.single,u] using congrArg Subtype.val
        (show u * test (u⁻¹ * k) = test k * u by simp [test,mul_assoc])
    · simp [GLAd.single,hne]
  rw [← hk,OL.reduce_smul,OL.reduce_one, ← mul_smul,
    ← fixes_test hm (mt (isSS_move ..).mp ho),Fixes, ← Scheme.pt.pt_comp, e, Scheme.pt.pt_comp]
  exact congrArg (move hg).pt ((fixes_test (hm.mono hg.le) ho k).mpr hk.symm)

end OAI.NumberTheory.Transcendence.Modularity.LLC.StrataSpec.Ordinary

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.StrataSpec

open Ordinary

public theorem LabelLaw.assemblyStep [Moves] [EC.KernelTheory] [StableLaw] [GoodLaw] : LabelLaw where
  isLabel hm := (partition hm).1
  lab_map := lab_map'
  lab_move := lab_move'
  fixed_of_first hm _ hk _ ho hl := by
    refine (fixes_iff hm ho (hl.trans (one_smul (GLq.K _) _).symm) ⟨_,hk⟩).trans ?_
    rw [stab_iff,inv_one,one_mul,mul_one]

end OAI.NumberTheory.Transcendence.Modularity.LLC.StrataSpec
