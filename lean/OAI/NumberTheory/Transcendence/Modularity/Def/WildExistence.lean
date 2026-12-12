module

public import OAI.NumberTheory.Transcendence.Modularity.Def.WildProbe
public import OAI.NumberTheory.Transcendence.Modularity.Galois.UnitParam

/-!
# Construction of wild trials; spots and determinant parameters

Continuing Probe. A maximal trial (priority on minimizing ideal)
is rigid, assuming spots transverse. Indeed an unobstructed probe
would allow us to adjust to a trial at the strictly smaller ideal
given by its kernel.

We prove the needed spots and determinant characters exist.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Def.Wild

open IsLocalRing Function Filter Matrix
open Arith Arith.Local Arith.LocalCoh LocalEP


variable {p : Nat.Primes} {A : RingP p} {ι : Type} {ρ : Residual p} {s : ι → Spot p}
  {e : G p →* Aˣ} {vals : ι → A}

/-! ## Zorn construction -/

namespace Trial

lemma start (hc : Continuous ρ) (ec : Continuous e)
    (er : ∀ g, residue A (e g).val = primeRes A (ρ g).det.val)
    (vr : ∀ i, residue A (vals i) = primeRes A ((s i).atVal ρ)) :
    ∃ x, Trial ρ s e vals (maximalIdeal A) x := by
  choose f hf using exists_red A
  let v := f ∘ ρ
  have vc : Continuous v := continuous_of_discreteTopology.comp hc
  let a g := e g * (v g).det⁻¹
  have ac : Continuous a := ec.mul (GeneralLinearGroup.continuous_det.comp vc).inv
  let x g := scale (a g) * v g
  have xr (g) : Red (x g) (ρ g) := by
    have ha : (a g).val - 1 ∈ maximalIdeal A := by
      rw [← residue_eq_zero_iff, map_sub, map_one, sub_eq_zero]
      have : residue A (v g).det.val = _ := (hf (ρ g)).det
      unfold a
      rw [Units.val_mul, map_mul, er, ← this, ← map_mul, Units.mul_inv, map_one]
    simpa [x,v] using ((small_scale ha).red le_rfl).mul (hf (ρ g))
  refine ⟨x, le_rfl, (continuous_scale.comp ac).mul vc, xr,
    fun g => by unfold x a; rw [map_mul, scale_det, inv_mul_cancel_right],
    fun g h => ?_, fun i => ?_⟩
  · change gl (residue A) (defect x g h) = 1
    rw [defect, map_mul, map_mul, map_inv, xr, xr, xr, map_mul, map_mul, mul_inv_cancel]
  · rw [← residue_eq_zero_iff, map_sub, sub_eq_zero, vr]
    exact red_iff.mp (xr _) _ _

structure Attempt (ρ : Residual p) (s : ι → Spot p) (e : G p →* Aˣ) (vals : ι → A) where
  I : Ideal A
  x : G p → GL₂ A
  trial : Trial ρ s e vals I x

/-- Order by reverse inclusion of ideal, moreover requiring stability of
the cochain mod m^n if the ideal is unchanged mod m^n. This ensures the
limit cochain along a chain remains continuous. -/
instance : Preorder (Attempt ρ s e vals) where
  le u v := v.I ≤ u.I ∧ ∀ n : ℕ, u.I ≤ v.I ⊔ maximalIdeal A ^ n →
    ∀ g i j, v.x g i j - u.x g i j ∈ maximalIdeal A ^ n
  le_refl u := ⟨le_rfl, by simp⟩
  le_trans u v w h j := ⟨j.1.trans h.1, fun n hn g i l => by
    simpa using add_mem (j.2 n (h.1.trans hn) g i l)
      (h.2 n (hn.trans (sup_le_sup_right j.1 _)) g i l)⟩

open scoped Topology

lemma upper (c : Set (Attempt ρ s e vals)) (hc : IsChain (· ≤ ·) c) [Nonempty c] :
    ∃ v, ∀ u ∈ c, u ≤ v := by
  have := hc.directedOn.isDirectedOrder
  let I := ⨅ u : c, u.val.I
  have iLe (u : c) : I ≤ u.val.I := iInf_le _ u
  obtain ⟨x, hx⟩ := exists_clusterPt_of_compactSpace
    (map (fun u : c => u.val.x) atTop)
  have lim (J : Ideal A) (f : (G p → GL₂ A) → A) (hf : Continuous f)
      (he : ∀ᶠ u : c in atTop, f u.val.x ∈ J) : f x ∈ J := by
    have hmem := (hx.mono (le_principal_iff (s := f ⁻¹' J) |>.mpr he)).mem_closure
    rwa [((show IsClosed (J : Set A) from inferInstance).preimage hf).closure_eq] at hmem
  have close (u : c) (n : ℕ) (hn : u.val.I ≤ I ⊔ maximalIdeal A ^ n) g i j :
      x g i j - u.val.x g i j ∈ maximalIdeal A ^ n :=
    lim _ (fun y => y g i j - _) (by fun_prop)
      ((eventually_ge_atTop u).mono fun v h => h.2 n (hn.trans (sup_le_sup_right (iLe v) _)) ..)
  have exists_close (n : ℕ) : ∃ u : c, u.val.I ≤ I ⊔ maximalIdeal A ^ n := by
    let J := I ⊔ maximalIdeal A ^ n
    have op : IsOpen (J : Set A) := J.toAddSubgroup.isOpen_of_mem_nhds
      (mem_of_superset ((isOpen_maximalIdeal_pow A n).mem_nhds (Ideal.zero_mem _))
        (show maximalIdeal A ^ n ≤ J from le_sup_right))
    have dir : Directed (· ⊇ ·) (fun u : c => (u.val.I : Set A)) := by
      intro u v
      obtain ⟨w, h, j⟩ := exists_ge_ge u v
      exact ⟨w, h.1, j.1⟩
    exact CNL.directed_le_of_iInter_subset dir (fun _ => inferInstance) op
      (by rw [← Submodule.coe_iInf]; exact (show I ≤ J from le_sup_left))
  obtain ⟨u₀, h0⟩ := exists_close 1
  refine ⟨⟨I, x, (iLe u₀).trans u₀.val.trial.proper, ?_, ?_, ?_, ?_, ?_⟩,
    fun u hu => ⟨iLe ⟨u,hu⟩, close ⟨u,hu⟩⟩⟩
  · refine continuous_gl fun i j => continuous_iff_continuousAt.mpr fun g =>
      ((CNL.isAdic A).hasBasis_nhds _).tendsto_right_iff.mpr fun n _ => ?_
    obtain ⟨u, hn⟩ := exists_close n
    have := u.val.trial.cont
    have hf : Continuous (fun a => u.val.x a i j - u.val.x g i j) := by fun_prop
    filter_upwards [hf.continuousAt (x := g) ((isOpen_maximalIdeal_pow A n).mem_nhds (by simp))]
      with a ha
    refine ⟨x a i j - x g i j, ?_, add_sub_cancel ..⟩
    simpa using sub_mem (add_mem (close u n hn a i j) ha) (close u n hn g i j)
  · intro g
    apply red_iff.mpr
    intro i j
    rw [← red_iff.mp (u₀.val.trial.red g), ← sub_eq_zero, ← map_sub,
      residue_eq_zero_iff]
    simpa using close u₀ 1 h0 g i j
  · intro g
    apply Units.ext
    rw [← sub_eq_zero, ← Ideal.mem_bot]
    refine lim ⊥ (fun y => (y g).det.val - _) ((Units.continuous_val.comp
      (GeneralLinearGroup.continuous_det.comp (continuous_apply _))).sub continuous_const) ?_
    exact Eventually.of_forall fun u => by rw [u.val.trial.det, sub_self]; exact zero_mem _
  · intro g a
    rw [small_iff]
    intro i j
    refine (Submodule.mem_iInf ..).mpr fun u =>
      lim _ (fun y => ((defect y g a).val - 1) i j) (by unfold defect; fun_prop) ?_
    exact (eventually_ge_atTop u).mono fun v h => h.1 (small_iff.mp (v.val.trial.small ..) i j)
  · intro i
    exact (Submodule.mem_iInf ..).mpr fun u =>
      lim _ (fun y => (s i).atVal y - vals i) (by unfold Spot.atVal; fun_prop)
        ((eventually_ge_atTop u).mono fun v h => h.1 (v.val.trial.slot i))

lemma deep (hs : A.Strict) {I : Ideal A} (t : Probe I)
    {a} (ha : a ∈ I) (hne : t.read a ≠ 0) :
    ∃ (J : Ideal A), J ≤ I ∧ (∃ b ∈ J, t.read b ≠ 0) ∧
      ∀ n : ℕ, I ≤ t.ker hs ⊔ maximalIdeal A ^ n → J ≤ maximalIdeal A ^ n := by
  classical
  have hn := t.vanishes_deep
  have h := Nat.find_spec hn
  have hz : Nat.find hn ≠ 0 := fun he => hne (h a ha (by simp [he]))
  have j := Nat.find_min hn (show Nat.find hn - 1 < Nat.find hn by omega)
  push Not at j
  obtain ⟨b,hb,hj,hne'⟩ := j
  refine ⟨_, inf_le_left, ⟨b, ⟨hb,hj⟩, hne'⟩, fun n hle => inf_le_right.trans ?_⟩
  apply Ideal.pow_le_pow_right
  by_contra! hn'
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp (hle ha)
  have hyI : y ∈ I := by simpa [← he] using sub_mem ha hx.1
  rw [← he, t.add hx.1 hyI, hx.2, h y hyI (Ideal.pow_le_pow_right (by omega) hy),
    add_zero] at hne
  exact hne rfl

lemma arrange {I : Ideal A} {x : G p → GL₂ A} (h : Trial ρ s e vals I x)
    (hs : Transverse ρ s) (t : Probe I)
    (hz : cls (ad p ρ) (h.obstruction t) = 0) :
    ∃ z, IsLocallyConstant z ∧ (h.obstruction t).val + d (ad p ρ) z = 0 ∧
      ∀ i, t.read ((s i).atVal x - vals i) + (s i).lin ρ z = 0 := by
  obtain ⟨w, hw, he⟩ := (cls_eq_zero _).mp hz
  obtain ⟨c, hc⟩ := hs.2 (fun i => (s i).lin ρ w - t.read ((s i).atVal x - vals i))
  obtain ⟨cl, cz⟩ := (mem_Z ..).mp c.property
  refine ⟨_, cl.sub hw, ?_, fun i => ?_⟩
  · rw [(d (ad p ρ)).map_sub, he, cz, add_sub_cancel]
  · rw [map_sub, show (s i).lin ρ c = _ from congrFun hc i]
    abel

lemma exists_rigid (hA : A.Strict) (hc : Continuous ρ) (hs : Transverse ρ s)
    (ec : Continuous e) (er : ∀ g, residue A (e g).val = primeRes A (ρ g).det.val)
    (vr : ∀ i, residue A (vals i) = primeRes A ((s i).atVal ρ)) :
    ∃ I x, ∃ h : Trial ρ s e vals I x, h.Rigid := by
  obtain ⟨u, hu⟩ := exists_maximal_of_chains_bounded
    (α := Attempt ρ s e vals) (r := (· ≤ ·)) (fun c ch => by
      cases isEmpty_or_nonempty c
      · obtain ⟨x,h⟩ := start hc ec er vr
        exact ⟨⟨_,_,h⟩, fun v hv => isEmptyElim (⟨v,hv⟩ : c)⟩
      · exact upper c ch) le_trans
  refine ⟨_, _, u.trial, ?_⟩
  intro t hz a ha
  by_contra hne
  obtain ⟨J, hJ, ⟨b,hb,hb'⟩, hj⟩ := deep hA t ha hne
  obtain ⟨z, hzl, hzo, hzs⟩ := u.trial.arrange hs t hz
  choose f fsmall fdet flog using t.exists_sl u.trial.proper hJ hb hb'
  let w := f ∘ z
  have j : Change u.I w :=
    ⟨fun g => (fsmall _).mono hJ, fun g => fdet _, (hzl.comp _).continuous⟩
  have wl (g) : t.log (w g) = z g := flog _
  have r := u.trial.bump j
  have le' : t.ker hA ≤ u.I := fun _ h => h.1
  have r' : Trial ρ s e vals (t.ker hA) (w*u.x) :=
    ⟨le'.trans r.proper, r.cont, r.red, r.det,
    fun g a => small_iff.mpr fun i l => ⟨small_iff.mp (r.small ..) ..,
      congrArg (fun y : G p → G p → sl (k p) => (y g a).val i l)
        ((u.trial.obstruction_bump j t wl).trans hzo)⟩,
    fun i => ⟨r.slot i, (u.trial.slot_bump j t wl i).trans (hzs i)⟩⟩
  refine hne ((hu ⟨_, _, r'⟩ ⟨le', fun n hn g i l => ?_⟩).1 ha).2
  have ws : Small (maximalIdeal A ^ n) (w g) := (fsmall _).mono (hj n hn)
  exact gl_eq_iff.mp (by change gl _ (w g * u.x g) = _; rw [ map_mul, ws, one_mul]) i l

end Trial

/-- Extract coordinates from any separating set of functionals. -/
lemma coordinates {K V α : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (f : α → Module.Dual K V)
    (sep : ∀ x, (∀ i, f i x = 0) → x = 0) :
    ∃ (ι : Type) (s : ι → α), Finite ι ∧ Nat.card ι = Module.finrank K V ∧
      Bijective (fun x i => f (s i) x) := by
  obtain ⟨ι,s,-,h,li⟩ := exists_linearIndependent' K f
  have := li.finite
  let := Fintype.ofFinite ι
  let L := LinearMap.pi (f ∘ s)
  have inj : Injective L := (injective_iff_map_eq_zero _).mpr fun x hx => sep x fun a => by
    have ha : f a ∈ Submodule.span K (Set.range (f ∘ s)) := by
      rw [h]
      exact Submodule.subset_span (Set.mem_range_self a)
    generalize f a = g at ha ⊢
    induction ha using Submodule.span_induction with
    | mem _ hi => obtain ⟨i,rfl⟩ := hi; exact congrFun hx i
    | zero => simp
    | add _ _ _ _ hi hj => simp [hi, hj]
    | smul _ _ _ hi => simp [hi]
  have hf : Module.finrank K V = Module.finrank K (ι → K) := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective inj)
    simpa [Subspace.dual_finrank_eq] using li.fintype_card_le_finrank
  exact ⟨ι, s, inferInstance, by simp [hf, Nat.card_eq_fintype_card],
    inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hf).mp inj⟩

lemma exists_transverse (ρ : Residual p) [Finite (Z (ad p ρ))] :
    ∃ (ι : Type) (s : ι → Spot p), Finite ι ∧ Nat.card ι = Module.finrank (k p) (Z (ad p ρ)) ∧
      Transverse ρ s := by
  refine coordinates (K := k p) (V := Z (ad p ρ)) (fun s => (Spot.lin s ρ).comp (Z (ad p ρ)).subtype) ?_
  intro x hx
  apply Subtype.ext
  funext g
  apply Subtype.ext
  change (x.val g).val = 0
  rw [← Units.mul_left_inj (ρ g), zero_mul]
  exact Matrix.ext fun i j => hx ⟨g,i,j⟩

/-! ## Determinant parameters -/

lemma no_divisible (S : Set Aˣ) (hr : ∀ x ∈ S, residue A x.val = 1)
    (hp : ∀ x ∈ S, ∃ y ∈ S, x = y ^ p.val) :
    ∀ x ∈ S, x = 1 := by
  have deep (n : ℕ) : ∀ x ∈ S, x.val - 1 ∈ maximalIdeal A ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      obtain ⟨y,hy,rfl⟩ := hp x hx
      rw [Units.val_pow_eq_pow_val, ← geom_sum_mul, pow_succ']
      refine Ideal.mul_mem_mul ?_ (ih y hy)
      rw [← residue_eq_zero_iff, map_sum]
      simp only [map_pow, hr y hy, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
      rw [← map_natCast (primeRes A), ZMod.natCast_self, map_zero]
  intro x hx
  apply Units.ext
  rw [Units.val_one, ← sub_eq_zero, ← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A) Ideal.IsPrime.ne_top']
  exact (Submodule.mem_iInf ..).mpr fun n => deep n x hx

lemma disconnected_units {O : Type} [CommRing O] (R : CNL O) : TotallyDisconnectedSpace Rˣ := by
  refine totallyDisconnectedSpace_iff_connectedComponent_one.mpr
    (Set.Subset.antisymm (fun u hu => Set.mem_singleton_iff.mpr (Units.ext ?_))
      (Set.singleton_subset_iff.mpr mem_connectedComponent))
  rw [Units.val_one, ← sub_eq_zero, ← Ideal.mem_bot,
    ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) Ideal.IsPrime.ne_top']
  refine (Submodule.mem_iInf ..).mpr fun n => ?_
  have h : IsClopen ((maximalIdeal R ^ n : Ideal R) : Set R) :=
    ⟨inferInstance, isOpen_maximalIdeal_pow ..⟩
  exact (h.preimage (Units.continuous_val.sub (continuous_const (y := (1 : R))))).connectedComponent_subset
    (by simp) hu

open Multiplicative

lemma principal_exp (b : Aˣ) (hb : residue A b.val = 1) :
    ∃ f : Multiplicative ℤ_[p] →* Aˣ, Continuous f ∧ f (ofAdd 1) = b ∧
      ∀ z, residue A (f z).val = 1 := by
  have := disconnected_units A
  have hr (z : ZHat) : residue A (ZHat.pow b z).val = 1 := by
    rw [← sub_eq_zero, ← map_one (residue A), ← map_sub, residue_eq_zero_iff]
    refine ZHat.denseRange_natCast.induction_on z
      ((show IsClosed (maximalIdeal A : Set A) from inferInstance).preimage ?_) ?_
    · exact (Units.continuous_val.comp (ZHat.continuous_pow.comp
        (continuous_const.prodMk continuous_id))).sub continuous_const
    · intro n
      rw [← residue_eq_zero_iff, ZHat.pow_natCast, Units.val_pow_eq_pow_val, map_sub, map_pow, hb,
        one_pow, map_one, sub_self]

  have hp : ∀ x ∈ ZHat.pow b '' {z | z p = 0}, x = 1 := by
    apply no_divisible
    · rintro _ ⟨z,-,rfl⟩; exact hr z
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨y,rfl⟩ : (p.val : ZHat) ∣ z := by
        change z p = 0 at hz
        simpa using (ZHat.prime_pow_dvd p 1 (x := z)).mpr (by rw [hz]; exact dvd_zero _)
      refine ⟨_, ⟨y, ?_, rfl⟩, by rw [mul_comm, ZHat.pow_mul, ZHat.pow_natCast]⟩
      simpa [Nat.cast_eq_zero, p.2.ne_zero] using hz
  let f : Multiplicative ℤ_[p] →* Aˣ := {
    toFun := fun z => ZHat.pow b (Pi.single p z.toAdd)
    map_one' := by simp
    map_mul' := fun z w => by rw [toAdd_mul, Pi.single_add, ZHat.pow_add]
  }
  refine ⟨f, ZHat.continuous_pow.comp (continuous_const.prodMk (continuous_single _)),
    ?_, fun _ => hr _⟩
  have h := hp _ ⟨Pi.single p 1 - 1, by simp, rfl⟩
  rw [sub_eq_add_neg, ZHat.pow_add, ZHat.pow_neg, ZHat.pow_one, mul_inv_eq_one] at h
  exact h

abbrev tau (p : Nat.Primes) := if p.val = 2 then 1 else 2

def gen (p : Nat.Primes) (i : Fin (tau p)) : G p :=
  if i.val = 0 then AbGen.b p else Frob p

abbrev CharPnt (A : RingP p) := G p →* Aˣ

structure Allowed (e : CharPnt A) : Prop where
  cont : Continuous e
  red (g) : residue A (e g).val = primeRes A (cycRed p g).val
  dyadic : p.val = 2 → e (Frob p) = 1 ∧ e (art p (-1)) = -1

def cyclo (A : RingP p) : CharPnt A :=
  (Units.map (algebraMap ℤ_[p] A).toMonoidHom).comp (Local.cyc p)

def param (e : CharPnt A) (i : Fin (tau p)) : A :=
  (e (gen p i)).val - (cyclo A (gen p i)).val

variable {B : RingP p}

lemma cyc_art_neg : Local.cyc p (art p (-1)) = -1 := by
  rw [cyc_art]
  rw [← show unitIn p (-1) = -1 by simp [unitIn]]
  simp

lemma allowed_cyclo : Allowed (cyclo A) where
  cont := (Units.continuous_map (f := (algebraMap ℤ_[p] A).toMonoidHom)
    (CNL.continuous (algebraMap ℤ_[p] A))).comp (continuous_cyc _)
  red g := (primeRes_toZMod A _).symm
  dyadic _ := by
    simp [cyclo, cyc_Frob, cyc_art_neg]

lemma Allowed.param_mem (h : Allowed e) (i) : param e i ∈ maximalIdeal A := by
  rw [param, ← residue_eq_zero_iff, map_sub, h.red, allowed_cyclo.red, sub_self]

lemma Allowed.push (h : Allowed e) (f : A →+* B) : Allowed (Trial.pushChar f e) where
  cont := (Units.continuous_map (f := f.toMonoidHom) (CNL.continuous f)).comp h.cont
  red g := residue_map f (h.red g)
  dyadic hp := by
    simp [Trial.pushChar, (h.dyadic hp).1, (h.dyadic hp).2]

lemma param_push (f : A →+* B) (e : CharPnt A) (i) :
    param (Trial.pushChar f e) i = f (param e i) := by
  have hf : ∀ z, algebraMap ℤ_[p] B z = f (algebraMap ℤ_[p] A z) := by
    intro z
    exact PadicInt.denseRange_natCast.induction_on z
      (isClosed_eq (CNL.continuous _) ((CNL.continuous f).comp (CNL.continuous _)))
      (by simp)
  rw [param, param, map_sub]
  exact congrArg (_ - ·) (hf _)

lemma Allowed.unique [LocalKW] (h : Allowed e) {e' : CharPnt A} (h' : Allowed e')
    (he : ∀ i, param e i = param e' i) : e = e' := by
  let d := e / e'
  have com := Abelianization.commutator_subset_ker d
  have hc : IsClosed (d.ker : Set (G p)) := isClosed_eq (h.cont.div' h'.cont) continuous_const
  have ker g : g ∈ d.ker ↔ e g = e' g := div_eq_one
  have gen_mem (i) : gen p i ∈ d.ker :=
    (ker _).mpr (Units.ext (sub_left_inj.mp (he i)))
  suffices d.ker = ⊤ from MonoidHom.ext fun g => (ker g).mp (by rw [this]; trivial)
  refine AbGen.generate p d.ker hc com ?_ ?_ ?_
  · by_cases hp : p.val = 2
    · rw [ker, (h.dyadic hp).1, (h'.dyadic hp).1]
    · exact gen_mem ⟨1, by simp [tau,hp]⟩
  · exact gen_mem ⟨0, by unfold tau; split <;> omega⟩
  · by_cases hp : p.val = 2
    · rw [ker, AbGen.c_two p hp, (h.dyadic hp).2, (h'.dyadic hp).2]
    have h1 : d (AbGen.c p) ^ (p.val - 1) = 1 := by
      rw [← map_pow]
      apply Subgroup.topologicalClosure_minimal _ com hc
      simpa [AbGen.M,hp] using AbGen.c_pow_mem p
    apply no_divisible {d (AbGen.c p)} _ _ _ rfl
    · rintro _ rfl
      have hmul := congrArg (fun u : Aˣ => residue A u.val)
        (div_mul_cancel (e (AbGen.c p)) (e' (AbGen.c p)))
      apply mul_right_cancel₀ (((e' _).isUnit.map (residue A)).ne_zero)
      rw [← map_mul, one_mul]
      exact hmul.trans ((h.red _).trans (h'.red _).symm)
    · rintro _ rfl
      refine ⟨_, rfl, ?_⟩
      refine Eq.trans ?_ (congrArg (d (AbGen.c p) ^ ·) (Nat.sub_add_cancel p.2.pos))
      rw [pow_succ,h1,one_mul]

lemma tweak (u : Aˣ) (x : A) (hx : x ∈ maximalIdeal A) :
    ∃ f : Multiplicative ℤ_[p] →* Aˣ, Continuous f ∧
      (u * f (ofAdd 1)).val = u.val + x ∧
      ∀ z, residue A (f z).val = 1 := by
  let b := 1 + u⁻¹.val * x
  have hb : residue A b = 1 := by
    rw [← residue_eq_zero_iff] at hx
    simp [b,hx]
  have hu : IsUnit b := by rw [← isUnit_map_iff (residue A), hb]; exact isUnit_one
  obtain ⟨f,hf,he,hr⟩ := principal_exp hu.unit hb
  exact ⟨f,hf,by simp [he,b,mul_add,← mul_assoc],hr⟩

open AbGen in
lemma exists_allowed (x : Fin (tau p) → A) (hx : ∀ i, x i ∈ maximalIdeal A) :
    ∃ e : CharPnt A, Allowed e ∧ ∀ i, param e i = x i := by
  let y := if h : 1 < tau p then x ⟨1,h⟩ else 0
  obtain ⟨a,ac,av,ar⟩ := tweak (cyclo A (Frob p)) y
    (by unfold y; split; exact hx _; exact zero_mem _)
  obtain ⟨f,fc,fv,fr⟩ := tweak (cyclo A (b p)) _ (hx ⟨0, by unfold tau; split <;> omega⟩)
  let e := cyclo A * (a.comp (unram p) * f.comp (ram p))
  have ha : (e (Frob p)).val = (cyclo A (Frob p)).val + y := by
    simpa [e, unram_Frob, ram_Frob] using av
  refine ⟨e, ⟨allowed_cyclo.cont.mul ((ac.comp (continuous_unram p)).mul
    (fc.comp (continuous_ram p))), ?_, ?_⟩, ?_⟩
  · intro g
    simp [e, ar, fr, allowed_cyclo.red]
  · intro hp
    have hd := (allowed_cyclo (A := A)).dyadic hp
    refine ⟨Units.ext (by simp [ha, hd.1, y, tau, hp]), ?_⟩
    have hun : unram p (art p (-1)) = 1 := by
      have : absDegree p (art p (-1)) = 1 := by
        rw [← c_two p hp]
        exact congrArg Prod.fst (abCoord_c p)
      simp [AbGen.unram,this]
    simp [e, hd.2, hun, ram, cyc_art_neg, UnitParam.log_neg]
  · rintro ⟨i,hi⟩
    rw [param, sub_eq_iff_eq_add', gen]
    have : i = 0 ∨ i = 1 := by unfold tau at hi; split at hi <;> omega
    rcases this with rfl|rfl
    · simpa [e, unram_b, ram_b] using fv
    · simpa [y, hi] using ha

lemma det_allowed (u : GR (G p) A) (uc : Continuous u) (hr : ∀ g, Red (u g) (ρ g))
    (hd : ρ.det = cycRed p)
    (hu : p.val = 2 → u.det (Frob p) = 1 ∧ u.det (art p (-1)) = -1) :
    Allowed u.det :=
  ⟨GeneralLinearGroup.continuous_det.comp uc,
   fun g => by rw [← hd]; exact (hr g).det, hu⟩

end OAI.NumberTheory.Transcendence.Modularity.Def.Wild
