module

public import OAI.NumberTheory.Transcendence.Modularity.Galois.LocalKW
import OAI.NumberTheory.Transcendence.Arith.CFT.CompactRange
import OAI.NumberTheory.Transcendence.Arith.CFT.Compactness
import OAI.NumberTheory.Transcendence.Arith.CFT.HeckeFinite
import OAI.NumberTheory.Transcendence.Arith.Place.QBot

/-! # Reciprocity product law over ℚ -/

public section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable [Reciprocity]

lemma link_one_iff_mem_comm {g : GK K} :
    Link g 1 ↔ g ∈ (commutator (GK K)).topologicalClosure := by
  constructor
  · intro hl
    refine mem_of_mod_abelian isClosed_closure (Subgroup.le_topologicalClosure _) g ?_
    intro A _ _ _ _ χ hc _
    exact hl.eval_one ⟨χ, hc⟩
  · intro hg χ ψ _
    rw [map_one]
    suffices (commutator (GK K)).topologicalClosure ≤ χ.toUnits.ker from
      congrArg Units.val (show χ.toUnits g = 1 from this hg)
    refine Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker _) ?_
    exact isClosed_eq χ.locallyConstant_toUnits.continuous continuous_const

lemma exists_compatible_right_t2 {A : Type*} [CommGroup A] [TopologicalSpace A]
    [T2Space A] (F : GK K →ₜ* A) :
    ∃ f, Compatible F f := by
  choose r hr using exists_link_left (K := K)
  have hh {g x} (h : Link g x) : F g = F (r x) := by
    have hf : (commutator (GK K)).topologicalClosure ≤ F.toMonoidHom.ker :=
      Subgroup.topologicalClosure_minimal _ (Abelianization.commutator_subset_ker _)
        (isClosed_eq F.continuous continuous_const)
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
    exact hf (link_one_iff_mem_comm.mp (by simpa using h.mul (hr x).inv))
  have hL : IsClosed {z : GK K × Idele K | Link z.1 z.2} := by
    simp_rw [link_iff, Set.ofPred_forall]
    exact isClosed_iInter (fun χ => isClosed_eq (χ.continuous.comp continuous_fst)
      (χ.hecke.continuous.comp continuous_snd))
  have hc : Continuous (F ∘ r) := by
    rw [continuous_iff_isClosed]
    intro s hs
    convert isClosedMap_snd_of_compactSpace _ (hL.inter (hs.preimage
      (F.continuous.comp continuous_fst))) using 1
    ext z
    exact ⟨fun h => ⟨(_, _), ⟨hr z, h⟩, rfl⟩, by
      rintro ⟨⟨g, z⟩, ⟨hl, hg⟩, rfl⟩
      show F (r z) ∈ s
      rw [← hh hl]
      exact hg⟩
  exact ⟨⟨⟨⟨F ∘ r, (hh Link.one).symm.trans (map_one _)⟩,
    fun x y => (hh ((hr x).mul (hr y))).symm.trans (map_mul ..)⟩, hc⟩, fun _ _ => hh⟩

end OAI.NumberTheory.Transcendence.Arith.CFT

namespace OAI.NumberTheory.Transcendence.Modularity

open NumberField Arith Arith.Local Arith.CFT

local notation "B" => (⊥ : IntermediateField ℚ ℂ)

private noncomputable def arch : InfinitePlace B :=
  .mk (archEmb B 1)

variable {A : Type*} [CommGroup A] [TopologicalSpace A] [T2Space A]

private abbrev imageRat (K : Type*) [Field K] [CharZero K] : ℚˣ →* Kˣ :=
  Units.map (algebraMap ℚ K).toMonoidHom

private lemma val_imageRat (K : Type*) [Field K] [CharZero K] (x : ℚˣ) :
    (imageRat K x).val = (x.val : K) := rfl

private lemma arch_real : arch.IsReal :=
  InfinitePlace.isReal_mk_iff.mpr ((archConj_mem_GK_iff B 1).mp (by rw [GK_bot]; trivial))

private lemma arch_unique (w : InfinitePlace B) : w = arch := by
  have e : w.embedding = archEmb B 1 := by
    ext x
    obtain ⟨x, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      finrank_QBot).surjective x
    simp
  rw [← w.mk_embedding, e]; rfl

private noncomputable def vp (q : Nat.Primes) : PPlace B q :=
  ⟨FinPlace.botEquiv.symm q, congrArg Subtype.val
    (FinPlace.botEquiv.apply_symm_apply q)⟩

variable [Reciprocity]

private lemma link_inf_rat (x : ℚˣ) :
    Link (K := B) ⟨if 0 < x.val then 1 else conjQ, by rw [GK_bot]; trivial⟩
      (Idele.single _ (Idele.diag (imageRat B x) (.inf arch))) := by
  intro χ ψ hm
  rw [← Hecke.component_apply, Hecke.component_inf]
  have h : Place.Infinity.sign arch (Idele.diag (imageRat B x) _) = 1 ↔ 0 < x.val := by
    simp [Place.Infinity.sign_eq_one_iff, arch_real]
  split
  · next hx =>
    rw [ite_eq_left (h.mpr hx)]
    exact map_one χ
  · next hx =>
    rw [ite_eq_right (mt h.mp hx)]
    simpa only [archConj_one, arch] using (hm.parity 1 (by rw [GK_bot]; trivial)).symm

/-- Product law on principal idèles. Outside the finite set the argument
is a local unit and the character is unramified. -/
theorem prod_art_rat (χ : GQ →* A) (hc : Continuous χ) (S : Finset Nat.Primes)
    (hu : ∀ q ∉ S, ∀ g ∈ inertia q.val, χ (loc q g) = 1)
    (x : ℚˣ) (hx : ∀ q ∉ S, ‖(x.val : ℚ_[q])‖ = 1) :
    χ (if 0 < x.val then 1 else conjQ) *
      ∏ q ∈ S, χ (loc q (art q (Units.map (algebraMap ℚ ℚ_[q]).toMonoidHom x))) = 1 := by
  classical
  obtain ⟨f, hf⟩ := exists_compatible_right_t2 (K := B)
    ⟨χ.comp (GK _).subtype, hc.comp continuous_subtype_val⟩
  let d := Idele.diag (imageRat B x)
  let L (v) := f (Idele.single v (d v))
  have hp : HasProd L 1 := by
    rw [← hf.diag (imageRat B x)]
    exact (Idele.hasProd_single d).map f f.continuous
  have harch : χ (if 0 < x.val then 1 else conjQ) = L (.inf arch) :=
    hf (link_inf_rat x)
  let v (q) := (vp q).place
  have inj : Function.Injective v := fun _ _ e => FinPlace.botEquiv.symm.injective (Place.fin.inj e)
  have hfin (q) : L (v q) = χ (loc q (art q (imageRat ℚ_[q] x))) := by
    have h := hf ((isArt_art (imageRat ℚ_[q] x)).link (vp q))
    have e : pushQp (vp q) (imageRat ℚ_[q] x) = d (v q) := by
      apply Units.ext
      rw [val_pushQp, val_imageRat]
      simp [d, v]
    rw [e] at h
    exact h.symm
  have one : ∀ a ∉ insert (Place.inf arch) (S.image v), L a = 1 := by
    rintro (w | w) hw
    · exact (hw (by rw [arch_unique w]; simp)).elim
    obtain ⟨q, rfl⟩ := FinPlace.botEquiv.symm.surjective w
    have hq : q ∉ S := fun h => hw (Finset.mem_insert_of_mem (Finset.mem_image_of_mem v h))
    change L (v q) = 1
    rw [hfin]
    apply hu q hq
    let y := imageRat ℚ_[q] x
    have hy : y.val.valuation = 0 := by
      simpa using (valuation_eq_iff y 1).mpr (by rw [Units.val_one, norm_one]; exact hx q hq)
    rw [← ker_residueAction, MonoidHom.mem_ker, residueAction_art, hy, zpow_zero]
  have he := (hp.unique (hasProd_prod_of_ne_finset_one one)).symm
  rw [Finset.prod_insert (by simp [v, PPlace.place]), Finset.prod_image inj.injOn, ← harch] at he
  simp_rw [hfin] at he
  exact he

theorem prod_art_neg_one (χ : GQ →* A) (hc : Continuous χ) (S : Finset Nat.Primes)
    (hu : ∀ q ∉ S, ∀ g ∈ inertia q.val, χ (loc q g) = 1) :
    χ conjQ * ∏ q ∈ S, χ (loc q (art q (-1))) = 1 := by
  have h (q : Nat.Primes) : Units.map (algebraMap ℚ ℚ_[q]).toMonoidHom (-1) = -1 :=
    Units.ext (by simp)
  simpa only [h, ite_eq_right (show ¬ (0:ℚ) < (-1 : ℚˣ).val by decide)] using
    prod_art_rat χ hc S hu (-1) (by simp)

theorem prod_art_prime (χ : GQ →* A) (hc : Continuous χ) (S : Finset Nat.Primes)
    (hu : ∀ q ∉ S, ∀ g ∈ inertia q.val, χ (loc q g) = 1)
    (p : Nat.Primes) (hp : p ∈ S) :
    (∏ q ∈ S, χ (loc q (art q (Units.mk0 p.val (Nat.cast_ne_zero.mpr p.2.ne_zero))))) = 1 := by
  let x : ℚˣ := Units.mk0 p.val (Nat.cast_ne_zero.mpr p.2.ne_zero)
  have xpos : 0 < x.val := Nat.cast_pos.mpr p.2.pos
  have h (q : Nat.Primes) : Units.map (algebraMap ℚ ℚ_[q]).toMonoidHom x =
      Units.mk0 (p.val : ℚ_[q]) (Nat.cast_ne_zero.mpr p.2.ne_zero) :=
    Units.ext (by simp [x])
  have hx : ∀ q ∉ S, ‖(x.val : ℚ_[q])‖ = 1 := by
    intro q hq
    rw [show x.val = p.val from rfl, Rat.cast_natCast, Padic.norm_natCast_eq_one_iff,
      Nat.coprime_primes q.2 p.2]
    exact fun e => hq ((show q = p from Subtype.ext e).symm ▸ hp)
  simpa only [h, ite_eq_left xpos, map_one, one_mul] using prod_art_rat χ hc S hu x hx

end OAI.NumberTheory.Transcendence.Modularity
