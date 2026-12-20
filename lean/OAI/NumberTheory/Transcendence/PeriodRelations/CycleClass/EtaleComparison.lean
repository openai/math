module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleNormalization
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.AdicPurity

/-!
# Identification of étale cycle classes

We compare the étale class of a prime defined via local symbols with
the one defined via Chern character (with rational coefficients).

* Point classes are constant on connected components (diagonal trick).
* By weak purity in its explicit form, the class defined via ch is a
  scalar multiple of the class defined via symbols.
* Comparison of cutting formulas (both classes times an appropriate
  power of a hyperplane reduce to point cycles) fixes the scalar, in
  particular using the case of the whole variety.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

variable {k : Type} [Field k] {ℓ : ℕ} [Fact ℓ.Prime] {X Y : SchFT k}
  {r b d : ℕ} {x : X.X}

local notation "E" => etaleQ k ℓ
local notation "Z" => etaleZ k ℓ

/-! ### Passing the finite-level formulas to the limit -/

namespace etaleZ

variable (ℓ)

lemma level_maps (a : ℕ) (X : SchFT k) :
    Coh.Maps (fun i => (level ℓ a X i).toAddMonoidHom) :=
  ⟨level_one ℓ a X, level_cup ℓ a⟩

lemma toQ_maps (X : SchFT k) :
    Coh.Maps (fun i => (toQ ℓ X i).toAddMonoidHom) :=
  ⟨toQ_one ℓ X, toQ_cup ℓ⟩

lemma level_pow (a : ℕ) {i j : ℤ} (u : (Z).g X i) (m : ℕ) (h : m*i = j) :
    level ℓ a X j ((Z).pow X u m h) =
      (etale k (ZMod (ℓ^a))).pow X (level ℓ a X i u) m h :=
  (level_maps ℓ a X).pow u m h

lemma toQ_pow {i j : ℤ} (u : (Z).g X i) (m : ℕ) (h : m*i = j) :
    toQ ℓ X j ((Z).pow X u m h) = (E).pow X (toQ ℓ X i u) m h :=
  (toQ_maps ℓ X).pow u m h

end etaleZ

namespace etaleQ

open etaleZ (toQ level_ext)

variable (z : EtBasis ℓ k)

def localPrime (X : SchFT k) (x : X.X) : (E).Total X :=
  (E).incl X _ (toQ ℓ X _ (etaleZ.cl z X _ (.prime x (coheight_eq X x))))

lemma localPrime_eq (hx : Order.coheight x = r) :
    localPrime z X x =
      (E).incl X _ (toQ ℓ X _ (etaleZ.cl z X r (.prime x hx))) := by
  obtain rfl : cod X x = r := by exact_mod_cast (coheight_eq X x).symm.trans hx
  rfl

variable [IsAlgClosed k] [LocalEtaleClass]

lemma local_cut {L : X.X.Line} (c : MultiCut x L b) [Fintype c.ptSet]
    (hd : SmoothOfRelativeDimension (r+b) X.π)
    (hx : Order.coheight x = r) (h : c.SymbolCut r) :
    localPrime z X x * (E).cTotal (c1 z) X L ^ b =
      ∑ y : c.ptSet, localPrime z X y.val := by
  have := SmoothOfRelativeDimension.smooth (r+b) X.π
  have hz : (Z).cup X (by omega) (etaleZ.cl z X r (.prime x hx))
      ((Z).pow X (etaleZ.c1 z X L) b (mul_comm _ _)) =
      ∑ y : c.ptSet, etaleZ.cl z X (r+b) (.prime y.val (c.pt_cod hd y)) := by
    apply level_ext
    intro a
    simp only [etaleZ.level_cup,etaleZ.level_pow,etaleZ.level_cl,etaleZ.level_c1,map_sum]
    exact c.etale_cut (z.atLevel a) hd hx h
  have eq := congrArg ((E).incl X _) (congrArg (toQ ℓ X _) hz)
  rw [etaleZ.toQ_cup,etaleZ.toQ_pow,etaleZ.toQ_c1,Coh.incl_cup,Coh.incl_pow,
    map_sum,map_sum] at eq
  rw [localPrime_eq z hx,Coh.cTotal,eq]
  exact Finset.sum_congr rfl fun y _ => (localPrime_eq z (c.pt_cod hd y)).symm

lemma local_unit [Smooth X.π] (g : GenPt x) :
    localPrime z X x = 1 := by
  have hz : etaleZ.cl z X 0 (.prime x g.coe_zero) = (Z).one X := by
    apply level_ext
    intro a
    rw [etaleZ.level_cl,etale.unit_prime _ g]
    exact (etaleZ.level_one ℓ a X).symm
  rw [localPrime_eq z g.coe_zero,hz]
  erw [etaleZ.toQ_one]
  exact Coh.incl_one ..

lemma local_pull [Smooth X.π] [Smooth Y.π] {y : Y.X}
    (f : X ⟶ Y) (hx : Order.coheight x = r) (hy : Order.coheight y = r)
    (h : ∀ a, (etale k (ZMod (ℓ^a))).pull f (2*r)
      (etale.cl (z.atLevel a) Y r (.prime y hy)) =
      etale.cl (z.atLevel a) X r (.prime x hx)) :
    (E).pullTotal f (localPrime z Y y) = localPrime z X x := by
  rw [localPrime_eq z hx,localPrime_eq z hy,Coh.pullTotal_incl,← etaleZ.toQ_pull]
  refine congrArg _ (congrArg _ (level_ext ℓ fun a => ?_))
  rw [etaleZ.level_pull,etaleZ.level_cl,etaleZ.level_cl,h]

lemma local_open [Smooth X.π] [Smooth Y.π] (f : X ⟶ Y) [IsOpenImmersion f.hom] (x : X.X) :
    (E).pullTotal f (localPrime z Y (f.hom x)) = localPrime z X x :=
  local_pull z f (coheight_eq X x)
    ((coheight_eq_of_isOpenImmersion f.hom).trans (coheight_eq X x))
    (fun _ => etale.prime_open ..)

/-! ### Up to scalar -/

variable [EtaleOrientation]

lemma propto [CycleIntersection] [ChernIdentities.{1}] (h : SP X) (x : X.X) :
    ∃ a : ℚ_[ℓ], a • localPrime z X x = (E).prime (c1 z) X x := by
  have := h.1
  obtain ⟨Y,j,hy,hj,hr⟩ := open_compl h.sqp (closure {x}) isClosed_closure
  have no : x ∉ Set.range j.hom := by
    rw [hr]
    exact fun hm => hm (subset_closure rfl)
  have hx := coheight_eq X x
  obtain ⟨a,ha⟩ := (kernel z x hx j hr ((E).ch (c1 z) X _ (K0.prime x))).mp (by
    apply (E).incl_injective
    rw [map_zero,← Coh.pullTotal_incl,← (E).prime_eq_ch (c1 z) _ _ hx]
    exact (EtaleOrientation.oriented z).splitting'.power.prime_zero le_rfl hy h.sqp j no)
  exact ⟨a,by rw [localPrime_eq z hx, ← map_smul, ha,
    ← (E).prime_eq_ch (c1 z) _ _ hx]⟩

/-! ### Point normalization -/

variable [EtaleBundleFormula] [EtHomotopy] [EtIntegralBC.{1}] [CycleThm.{1}]

lemma point_eq (p : PC X d) {x y : X.X} (hx : ClosedPt x) (hy : ClosedPt y) :
    localPrime z X x = localPrime z X y := by
  have := p.sp.1
  have := (p.sp.prod p.sp).1
  have := dbl_closed X
  obtain ⟨w,g⟩ := p.generic
  have hw := coheight_emb (dim_prod p.dim p.dim) p.dim (dbl X)
    (show IsMax w from fun t _ => g.le t)
  have hs (s : Sect X) (hc : ClosedPt (s.hom (basePt k))) :=
    local_pull z (slice X s) (closed_cod p.dim hc) hw
      (fun _ => etale.prime_slice _ p g s _ _)
  obtain ⟨s,rfl⟩ := exists_sect hx
  obtain ⟨t,rfl⟩ := exists_sect hy
  rw [← hs s hx, ← hs t hy, (strong z).weak.slice_eq p.sp p s t]

variable [Cutting] [CutThm.{1}]

local notation "tr" => trace z

lemma normalize (p : PC X d) (x y : X.X) (hy : ClosedPt y) (a : ℚ_[ℓ])
    (ha : a • localPrime z X x = (E).prime (c1 z) X x) :
    a * tr X (localPrime z X y) = 1 := by
  have := p.sp.2
  obtain ⟨L,hL⟩ := IsProjective.exists_isVeryAmple X.π
  obtain ⟨c,hc,h⟩ := MultiCut.symbolCut_exists p.sp x hL
  let := c.finite.fintype
  have hd : SmoothOfRelativeDimension (cod X x + dimZ X x) X.π :=
    (dimension_eq p.dim x) ▸ p.dim
  have eq := (strong z).cut.trace_multicut p.sp c
  rw [← ha,smul_mul_assoc,local_cut z c hd (coheight_eq X x) h,
    map_smul,map_sum,Finset.sum_congr rfl
      (fun t _ => congrArg (tr X) (point_eq z p (c.closed t.val t.property) hy)),
    Finset.sum_const,Finset.card_univ,c.symbol_card h,nsmul_eq_mul,
    smul_eq_mul,mul_left_comm] at eq
  exact mul_left_cancel₀ (show (c.degree : ℚ_[ℓ]) ≠ 0 by exact_mod_cast hc.ne') (eq.trans (mul_one _).symm)

lemma point_trace (p : PC X d) {y : X.X} (hy : ClosedPt y) :
    tr X (localPrime z X y) = 1 := by
  have := p.sp.1
  obtain ⟨x,g⟩ := p.generic
  rw [← one_mul (tr X _)]
  exact normalize z p x y hy 1 (by rw [one_smul,local_unit z g,(strong z).unit_prime p.sp _ g.le])

/-! ### Conclusion -/

variable [CycleIntersection] [ChernIdentities.{1}]

lemma eq_prime_conn (p : PC X d) (x : X.X) :
    localPrime z X x = (E).prime (c1 z) X x := by
  obtain ⟨a,ha⟩ := propto z p.sp x
  obtain ⟨y,hy⟩ := p.closed
  have := normalize z p x y hy a ha
  rw [point_trace z p hy,mul_one] at this
  rwa [this,one_smul] at ha

lemma eq_prime (h : SP X) (x : X.X) :
    localPrime z X x = (E).prime (c1 z) X x := by
  obtain ⟨a,ha⟩ := propto z h x
  obtain ⟨p⟩ := h.parts_nonempty
  obtain ⟨i,y,rfl⟩ := p.part.covers x
  have := h.1
  have := (p.good i).1
  have e := congrArg ((E).pullTotal (p.f i)) ha
  rw [map_smul,local_open,(strong z).prime_open (p.good i) h,
    eq_prime_conn z (p.pc i)] at e
  have a1 := smul_left_injective ℚ_[ℓ] ((strong z).prime_ne_zero (p.good i) y)
    (e.trans (one_smul _ _).symm)
  rwa [a1,one_smul] at ha

end etaleQ

theorem RationalEtaleClasses.of_hypotheses [LocalEtaleClass] [EtaleOrientation] [EtaleBundleFormula]
    [EtHomotopy] [EtIntegralBC.{1}] [CycleThm.{1}]
    [Cutting] [CutThm.{1}] [CycleIntersection] [ChernIdentities.{1}] : RationalEtaleClasses where
  toQ_cl {k} _ _ {ℓ} _ z X h r u := by
    induction u using cycle_induction with
    | zero => rw [map_zero,map_zero,map_zero]
    | add _ _ h₁ h₂ => rw [map_add,map_add,map_add,h₁,h₂]
    | neg _ ih => rw [map_neg,map_neg,map_neg,ih]
    | prime x hx =>
      apply (etaleQ k ℓ).incl_injective
      rw [Coh.incl_cycle_prime,← etaleQ.localPrime_eq z hx,etaleQ.eq_prime z h]

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
