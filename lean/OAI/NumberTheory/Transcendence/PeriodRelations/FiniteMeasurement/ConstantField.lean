module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.EtaleAlgebra
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Existence

/-!
# Colors and conjugacy

The colors argument applies also to cusp vectors. On an element of the
Radio cover algebra integral over the ground field, the branch series
is constant. That value colors precisely the component selected by the
cusp. Thus color matching transport implies cusp matching.

Then prove the pulse construction, i.e., the second main ingredient for
the detector in paper two. A 'Sight' specifies flags in the étale
realization 'Radar', and a pulse consists of finite étale covers
representing a quotient lattice mod m, with series markings. The flags
are specified by (i) monodromy and (ii) gauge criteria in given Betti
shapes; their stability for all étale paths is due to the generation
result in Spectrum. To realize the covers over an extended base when
the scenes extend, we use that our Radar representation already factors
through the étale site of that base; thus its ordinary-line cusp series
also work for covers over the extended base. The resulting data are
'Waves'. We descend invariant moments of sheet functions (as used for
averaging and other arithmetic estimates) via a frame cover; these
moments really live over that same extended base, as required.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement

open AlgebraicGeometry Site EtSite Premeasurement Betti Groups Curves
open LaurentSeries Matrix
open scoped LaurentSeries

variable {k : Type} [Field k] {n r : ℕ} {S : Scene n r k} {P : Shape}

lemma sum_constant (z : ℂ) (u : ℂ⸨X⸩) (hu : IsIntegral ℂ u) :
    HasSumAt u z (u.coeff 0) := by
  let A := integralClosure ℂ ℂ⸨X⸩
  obtain ⟨y,hy⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := ℂ)).2 (⟨u,hu⟩ : A)
  rw [← show algebraMap ℂ ℂ⸨X⸩ y = u from congrArg Subtype.val hy]
  simp only [HahnSeries.algebraMap_apply]
  simpa using HasSumAt.single (z := z) 0 y

section

variable [EtaleAnFacts] [StiffGeometry]
variable {m : ℕ} [NeZero m] {x y : Port S P}

namespace Radio

variable {D : Sweep S P} (U : Radio D m)

lemma constant_cusp (x : Port S P) (δ : ℝ)
    (hδ : ∀ t ∈ S.poles x.s, t ≠ 0 → δ ≤ ‖t‖)
    {v} (hv : Brought S x.s δ x.z v) (a : U.A) (ha : IsIntegral k a) :
    (U.val x (fun j => (x.seat.coords v j : ZMod m)) a : ℂ) =
      x.s ((U.series a).coeff 0) := by
  rw [← coeff_mapHom]
  refine (U.cusp x δ hδ hv a).unique (sum_constant _ _ ?_)
  apply ha.map_of_comp_eq x.s ((mapHom x.s).comp U.series.toRingHom)
  refine DFunLike.ext _ _ (fun b => ?_)
  simp only [RingHom.comp_apply]
  rw [IsScalarTower.algebraMap_apply k S.line.R U.A]
  change _ = mapHom x.s (U.series _)
  rw [U.series.commutes, Line.cusp_const, ← mapHom_algebraMap]
  simp [HahnSeries.algebraMap_apply,HahnSeries.C_apply]

variable [Flashes]

lemma constant {v : Bit P m} (hv : v ∈ x.cuspImage m) (a : U.A) (ha : IsIntegral k a) :
    (U.val x v a : ℂ) = x.s ((U.series a).coeff 0) := by
  obtain ⟨δ,d,hδ⟩ := exists_clear S x.s
  obtain ⟨ε,hε,h0,y,hy⟩ := Flashes.disk S x.s
  obtain ⟨z,hz,hz'⟩ := (band_of_poles S x.s δ hδ).exists_small d hε
  have hw := brought_eval hy hz' hz
  obtain ⟨c,hc,e⟩ := hv
  obtain ⟨p,hp⟩ := Flashes.orbit hc hw.fromCusp
  rw [← hp] at hw
  have col := rideWalk_color x p U.A (U.val x v) a ha
  rw [U.compat,Sweep.send,D.mod_ride,Units.val_one,one_mulVec] at col
  refine col.symm.trans ?_
  have h := U.constant_cusp (x.ride p) δ hδ hw a ha
  have ee : (fun j => ((x.ride p).seat.coords (S.tr x.s ℤ p c) j : ZMod m)) = v := by
    unfold Port.ride
    simpa only [Seat.coords_tr] using e
  rw [ee] at h
  exact h

lemma of_constant [Cover.Clopen] (inj : Function.Injective (U.val x))
    {v : Bit P m}
    (h : ∀ a : U.A, IsIntegral k a → (U.val x v a : ℂ) = x.s ((U.series a).coeff 0)) :
    v ∈ x.cuspImage m := by
  obtain ⟨c,hc⟩ := Flashes.exists_fromCusp S x.s x.z
  let u : Bit P m := fun j => (x.seat.coords c j : ZMod m)
  have hu : u ∈ x.cuspImage m := ⟨c,hc,rfl⟩
  obtain ⟨p,hp⟩ := colored_walk S x.s U.A (U.val x u) (U.val x v)
    (fun a ha => (U.constant hu a ha).trans (h a ha).symm)
  refine ⟨_, hc.tr p, ?_⟩
  beta_reduce
  rw [x.seat.coords_mon, ← inj ((U.compat (loopWalk x p) u).symm.trans hp),
    Sweep.send,D.mod_mon]
  exact funext <| (algebraMap ℤ (ZMod m)).map_mulVec (x.mon p).val (x.seat.coords c)

end Radio

variable [Cover.Clopen]

lemma Radar.cusp_maps [Flashes] (D : Radar S P)
    {p : Scan x y} {σ : GalC} (hσ : ∀ b, σ (x.s b) = y.s b) (hp : Color p σ)
    {v : Bit P m} (hv : v ∈ x.cuspImage m) :
    D.toSweep.send p v ∈ y.cuspImage m := by
  obtain ⟨U,hU⟩ := D.faithful m x
  refine U.of_constant (hU y).1 fun a ha => ?_
  rw [← U.compat, hp _ _ _ ha, U.constant hv a ha,hσ]

variable (m)

lemma Sweep.mon_color (D : Sweep S P) {p : Scan x x} (hp : Color p 1) :
    D.modMap m p ∈ x.monImage m := by
  obtain ⟨_,e,w,rfl⟩ := (mem_closure_iff.mp (closure_of_color hp)) _
    (D.local_mod m x {D.modMap m p}) rfl
  exact ⟨w,(D.mod_mon ..).symm.trans e⟩

lemma Sweep.conj_color (D : Sweep S P)
    {p : Scan x y} {σ : GalC} (hp : Color p σ) :
    Set.MapsTo (fun u => D.modMap m p * u * (D.modMap m p)⁻¹)
      (x.monImage m) (y.monImage m) := by
  rintro _ ⟨w,rfl⟩
  dsimp only
  rw [← D.mod_mon, ← D.mod_symm, ← D.mod_trans, ← D.mod_trans]
  apply D.mon_color m
  simpa using hp.symm.trans ((loopWalk_color x w).trans hp)

omit [StiffGeometry] in
theorem Conjugacy.of_hypotheses [Radars] [Flashes] : Conjugacy := by
  constructor
  intro _ k _ _ n r S P x y a hx hy σ hσ
  obtain ⟨D⟩ := Radars.exists_radar S P
  let p : Scan x y := (fieldEmb x y hx hy σ hσ).path
  have hp : Color p σ := fieldEmb_color hx hy σ hσ
  refine ⟨D.ρ x y p,D.twined x y hx hy σ hσ, ?_⟩
  intro m _ c
  constructor
  · refine Set.Subset.antisymm (D.toSweep.conj_color m hp).image_subset ?_
    intro u hu
    refine ⟨_, D.toSweep.conj_color m hp.symm hu, ?_⟩
    rw [D.toSweep.mod_symm]
    change c * (c⁻¹ * u * c⁻¹⁻¹) * c⁻¹ = _
    rw [inv_inv, ← mul_assoc _ _ c, mul_inv_cancel_left, mul_inv_cancel_right]
  · apply Set.Subset.antisymm
    · rintro _ ⟨v,hv,rfl⟩
      exact D.cusp_maps hσ hp hv
    · intro v hv
      exact ⟨_, D.cusp_maps (fun b => by rw [← hσ]; exact σ.symm_apply_apply _) hp.symm hv,
        (D.toSweep.perm p).apply_symm_apply v⟩

/-! ## Flag action -/

open MumfordTate.M

omit [EtaleAnFacts] [StiffGeometry] [Cover.Clopen] in
lemma wire_sep (x : ZHat) (h : ∀ p, wireEmb p x = 0) : x = 0 :=
  funext fun p => Arith.Local.stdEmbInt_injective _ ((h p).trans (map_zero _).symm)

omit [EtaleAnFacts] [StiffGeometry] [Cover.Clopen] in
lemma closed_flag {X : Type*} [TopologicalSpace X] {g : X → GL P.I ZHat}
    (hg : Continuous g) : IsClosed {x | IsFlag (g x).val} := by
  have h : Continuous (fun x => (g x).val) := Units.continuous_val.comp hg
  have : ∀ x, IsFlag (g x).val ↔
      (g x).val.toBlocks₂₁ = 0 ∧ (g x).val.toBlocks₂₂.toBlocks₁₂ = 0 :=
    fun _ => ⟨fun e => ⟨e.u,e.t⟩,fun e => ⟨e.1,e.2⟩⟩
  simp only [this,Set.ofPred_and]
  apply IsClosed.inter
  · exact isClosed_eq (h.matrix_submatrix ..) continuous_const
  · exact isClosed_eq (h.matrix_submatrix ..) continuous_const

namespace Radar

variable [CharZero k]
variable (D : Radar S P) (W : Sight S P)

lemma flag (hx : W.good x) (hy : W.good y) (p : Scan x y) :
    IsFlag (D.ρ x y p).val := by
  obtain ⟨σ,hσ⟩ := W.conn hx hy
  have hf {z} (hz : W.good z) (τ : GalC) (hτ : ∀ b, τ (x.s b) = z.s b) :
      IsFlag (D.ρ x z (fieldEmb x z (W.anchor hx) (W.anchor hz) τ hτ).path).val :=
    .of_maps wireEmb wire_sep fun _ =>
      W.flag hx hz τ hτ _ (D.twined _ _ _ _ τ hτ _)
  let q : Scan x y := (fieldEmb x y (W.anchor hx) (W.anchor hy) σ hσ).path
  rw [← p.trans_refl, ← q.symm_trans, ← FPath.trans_assoc, D.trans]
  refine (hf hy σ hσ).gl_mul (scan_induction x (W.anchor hx) _
    (closed_flag (D.cont x)) ?_ _)
  intro τ hτ w
  rw [D.trans,loopWalk,D.mon]
  exact ((W.mon hx w).gl_map _).gl_mul (hf hx τ hτ)

lemma modFlag (hx : W.good x) (hy : W.good y) (p : Scan x y) :
    IsFlag (D.toSweep.modMap m p).val :=
  (D.flag W hx hy p).gl_map _

def dial (hx : W.good x) (hy : W.good y) (p : Scan x y) :
    GL (P.F ⊕ P.T) (ZMod m) :=
  (D.modFlag m W hx hy p).quot

lemma dial_block (hx : W.good x) (hy : W.good y) (p : Scan x y) :
    (D.dial m W hx hy p).val.toBlocks₁₂ = 0 :=
  (D.modFlag m W hx hy p).t

def twist (hx : W.good x) (hy : W.good y) (p : Scan x y) :
    Equiv.Perm (Label P m) where
  toFun v := (D.dial m W hx hy p).val *ᵥ v
  invFun v := (D.dial m W hx hy p)⁻¹.val *ᵥ v
  left_inv _ := by beta_reduce; rw [mulVec_mulVec,Units.inv_mul,one_mulVec]
  right_inv _ := by beta_reduce; rw [mulVec_mulVec,Units.mul_inv,one_mulVec]

lemma twist_apply (hx : W.good x) (hy : W.good y) (p : Scan x y) (v : Label P m) :
    D.twist m W hx hy p v = (D.dial m W hx hy p).val *ᵥ v := rfl

omit [EtaleAnFacts] [Cover.Clopen] [StiffGeometry] [NeZero m] in
lemma read_surj : Function.Surjective (readVec : Bit P m → Label P m) :=
  fun v => ⟨Sum.elim 0 v,rfl⟩

lemma twist_read (hx : W.good x) (hy : W.good y) (p : Scan x y) (v : Bit P m) :
    D.twist m W hx hy p (readVec v) = readVec (D.toSweep.send p v) :=
  ((D.modFlag m W hx hy p).readVec_mulVec v).symm

def twistMon (hx : W.good x) : Scan x x →* Equiv.Perm (Label P m) where
  toFun := D.twist m W hx hx
  map_one' := Equiv.ext (by
    intro v
    obtain ⟨v,rfl⟩ := read_surj m v
    change D.twist m W hx hx (.refl _) _ = _
    rw [twist_read,Sweep.send_refl]
    rfl)
  map_mul' p q := Equiv.ext (by
    intro v
    obtain ⟨v,rfl⟩ := read_surj m v
    rw [twist_read,Equiv.Perm.mul_apply,twist_read,twist_read,← Sweep.send_trans]
    rfl)

lemma twistMon_mod (hx : W.good x) {p q : Scan x x}
    (h : D.toSweep.modMap m p = D.toSweep.modMap m q) :
    D.twistMon m W hx p = D.twistMon m W hx q := by
  refine Equiv.ext fun v => ?_
  change (D.toSweep.modMap m p).val.toBlocks₂₂ *ᵥ v =
    (D.toSweep.modMap m q).val.toBlocks₂₂ *ᵥ v
  rw [h]

lemma local_twistMon (hx : W.good x) : IsLocallyConstant (D.twistMon m W hx) :=
  (IsLocallyConstant.iff_exists_open _).mpr fun p =>
    ⟨_, D.toSweep.local_mod m x {D.toSweep.modMap m p}, rfl,
      fun _ h => D.twistMon_mod m W hx h⟩

end Radar

/-! ## Spreading covers -/

variable {R : Type} [CommRing R] [IsDomain R]

omit [Cover.Clopen] [StiffGeometry] [EtaleAnFacts] in
lemma ic_frac [IsIntegrallyClosed R] {B : Type} [CommRing B] [IsDomain B] [Algebra R B]
    (hi : Function.Injective (algebraMap R B))
    (hf : ∀ u, ∃ a b : R, b ≠ 0 ∧ u * algebraMap R B b = algebraMap R B a) :
    IsIntegrallyClosedIn R B := by
  refine isIntegrallyClosedIn_iff.mpr ⟨hi,fun {u} hu => ?_⟩
  obtain ⟨a,b,hb,e⟩ := hf u
  let f := IsScalarTower.toAlgHom R B (FractionRing B)
  have h : Function.Injective (algebraMap R (FractionRing B)) := by
    rw [IsScalarTower.algebraMap_eq R B (FractionRing B)]
    exact (IsFractionRing.injective B (FractionRing B)).comp hi
  let g : FractionRing R →ₐ[R] FractionRing B :=
    IsFractionRing.liftAlgHom (g := Algebra.ofId R (FractionRing B)) h
  let v := algebraMap R (FractionRing R) a / algebraMap R (FractionRing R) b
  have eq : g v = f u := by
    rw [show v = _ / _ from rfl,map_div₀,g.commutes,g.commutes,
      div_eq_iff ((map_ne_zero_iff _ h).mpr hb)]
    rw [← f.commutes, ← f.commutes, ← map_mul, e]
  have iv : IsIntegral R v := by
    rw [← isIntegral_algHom_iff g g.injective,eq]
    exact hu.map f
  obtain ⟨y,hy⟩ := (isIntegrallyClosed_iff _).mp inferInstance iv
  exact ⟨y, (IsFractionRing.injective B (FractionRing B)) (by
    change f _ = f _
    rw [f.commutes,← eq,← hy,g.commutes])⟩

omit [Cover.Clopen] [StiffGeometry] [EtaleAnFacts] in
lemma factor_finite {G H M : Type*} [Group G] [Group H] [Group M]
    [TopologicalSpace G] [TopologicalSpace H] [CompactSpace G] [T2Space H]
    (f : G →* H) (hs : Function.Surjective f) (hc : Continuous f)
    (g : G →* M) (hl : IsLocallyConstant g) (hk : f.ker ≤ g.ker) :
    ∃ q : H →* M, IsLocallyConstant q ∧ ∀ x, q (f x) = g x := by
  obtain ⟨q,hq⟩ := (f.liftOfSurjective hs).symm.surjective ⟨g,hk⟩
  have e : q ∘ f = g := congrArg DFunLike.coe (congrArg Subtype.val hq)
  refine ⟨q, fun s => ?_, congrFun e⟩
  rw [← (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage,
    ← Set.preimage_comp,e]
  exact hl s

variable [CharZero k]
variable (W : Sight S P) (ι : R →+* S.line.R)

structure Waves (D : Radar S P) (A : Type) [CommRing A] [Algebra R A]
    [Algebra.Etale R A] [Module.Finite R A] extends Labels A ι D.toSweep m where
  e {x : Port S P} : W.good x → Label P m ≃ Sol (x.over ι).rv A
  value {x : Port S P} (hx : W.good x) (v) : val x v = e hx (readVec v)

lemma Radar.waves (D : Radar S P)
    (hs : ∀ x : Port S P, Function.Surjective ((siteOver ι).sendLoop x.geo))
    [Algebra ℚ R] [IsNoetherianRing R]
    (hinj : Function.Injective ι)
    (hext : Extends ι) :
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra R A)
      (_ : Algebra.Etale R A) (_ : Module.Finite R A), Nonempty (Waves m W ι D A) := by
  obtain ⟨x,hx⟩ := W.nonempty
  have hk : ((siteOver ι).sendLoop x.geo).ker ≤ (D.twistMon m W hx).ker := by
    intro p hp
    rw [MonoidHom.mem_ker, ← map_one (D.twistMon m W hx)]
    apply D.twistMon_mod m W hx
    rw [show (1 : Scan x x) = .refl _ from rfl,Sweep.mod_refl,Sweep.modMap,
      D.extend ι hinj hext x p hp,map_one]
  obtain ⟨q,hq,e⟩ := factor_finite _ (hs x) (siteOver ι).continuous_sendPath
    _ (D.local_twistMon m W hx) hk
  obtain ⟨A,_,_,_,_,b,hb⟩ := realize q hq
  let f : Bit P m → Sol (x.over ι).rv A := b ∘ readVec
  have hf (p : Scan x x) (v) :
      ((siteOver ι).sendPath p).trSol (f v) = f (D.toSweep.send p v) := by
    refine (hb ((siteOver ι).sendLoop _ p) (readVec v)).trans ?_
    rw [e]
    exact congrArg b (D.twist_read m W hx hx p v)
  obtain ⟨l,hl⟩ := D.toSweep.labels ι x f hf
  let path (y : Port S P) : Scan x y := (path_nonempty x.geo y.geo).some
  let c {y} (hy : W.good y) := ((D.twist m W hx hy (path y)).symm.trans b).trans
    ((siteOver ι).sendPath (path y)).trSol
  refine ⟨A,_,_,_,_,⟨l,c,?_⟩⟩
  intro y hy v
  obtain ⟨v,rfl⟩ := (D.toSweep.send_bijective (path y)).2 v
  refine (l.compat (path y) v).symm.trans ?_
  simp only [hl,c,← D.twist_read m W hx hy,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

namespace Waves

variable {m W ι}
variable {D : Radar S P}
variable {A : Type} [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]
variable (U : Waves m W ι D A)

lemma tr (hx : W.good x) (hy : W.good y) (p : Scan x y) (v) :
    ((siteOver ι).sendPath p).trSol (U.e hx v) = U.e hy (D.twist m W hx hy p v) := by
  obtain ⟨v,rfl⟩ := Radar.read_surj m v
  rw [← U.value,D.twist_read m,← U.value]
  exact U.compat p v

def arc (hx : W.good x) {z : S.plane x.s} (p : πpath x.z z) :
    Label P m ≃ Sol ((x.ride p).over ι).rv A :=
  (U.e hx).trans ((siteOver ι).sendPath (rideWalk x p)).trSol

def sheet (hx : W.good x) {z : S.plane x.s} (p : πpath x.z z) :
    Label P m ≃ Sol ((coord S x.s z).comp ι) A :=
  (U.arc hx p).trans (solCast (((x.ride p).geo.rv_push ι).trans (by rw [Port.rv]; rfl)))

omit [Cover.Clopen] [CharZero k] in
lemma arc_value (hx : W.good x) {z} (p : πpath x.z z) (v : Bit P m) :
    U.arc hx p (readVec v) = U.val (x.ride p) v := by
  rw [arc,Equiv.trans_apply,← U.value]
  refine (U.compat (rideWalk x p) v).trans (congrArg _ ?_)
  change D.toSweep.send (rideWalk x p) v = v
  rw [Sweep.send,Sweep.mod_ride,Units.val_one,one_mulVec]

set_option backward.isDefEq.respectTransparency false in
lemma mon (hx : W.good x) {z} (p : πpath x.z x.z) (q : πpath x.z z)
    (v : Label P m) :
    U.sheet hx (p.trans q) v = U.sheet hx q
      ((x.mon p).val.toBlocks₂₂.map (algebraMap ℤ (ZMod m)) *ᵥ v) := by
  have eq : D.twist m W hx hx (loopWalk x p) v =
      (x.mon p).val.toBlocks₂₂.map (algebraMap ℤ (ZMod m)) *ᵥ v := by
    change (D.toSweep.modMap m _).val.toBlocks₂₂ *ᵥ v = _
    rw [Sweep.mod_mon]
    rfl
  rw [← eq, sheet, sheet, Equiv.trans_apply, Equiv.trans_apply]
  refine congrArg (solCast _) ?_
  rw [arc, arc, Equiv.trans_apply, Equiv.trans_apply, ← U.tr]
  change ((siteOver ι).sendPath (Arch.path _ _)).trSol _ = _
  rw [Arch.path_trans, Geom.sendPath_trans, FPath.trSol_trans]
  rfl

omit [Cover.Clopen] [CharZero k] in
lemma lift (hx : W.good x) {z w} (p : πpath x.z z) (q : Path z w)
    (v : Label P m) :
    ∃ u : ∀ t, Sol ((coord S x.s (q t)).comp ι) A,
      ∀ f : A, Continuous (fun t => u t f) ∧
        u 0 f = U.sheet hx p v f ∧
        u 1 f = U.sheet hx (p.trans (.mk q)) v f := by
  let g := pano S x.s
  have eq : ((siteOver ι).sendPath (Arch.path g (.mk q))).trSol (U.arc hx p v) =
      U.arc hx (p.trans (.mk q)) v := by
    rw [arc,arc,Equiv.trans_apply,Equiv.trans_apply]
    change _ = ((siteOver ι).sendPath (Arch.path g (p.trans (.mk q)))).trSol _
    rw [Arch.path_trans, Geom.sendPath_trans, FPath.trSol_trans]
    rfl
  rw [Arch.sendPath_path] at eq
  obtain ⟨u,hu⟩ := (track_iff ..).mpr eq
  have hr (t) : (siteOver ι (Arch.toGeomPt (g (q t)))).rv = (coord S x.s (q t)).comp ι :=
    ((Arch.toGeomPt (g (q t))).rv_push ι).trans (congrArg (fun u : _ →+* ℂ => u.comp ι) (Sp.pre_map (coord S x.s (q t))))
  exact ⟨fun t => solCast (hr t) (u t),hu⟩

end Waves
end

/-! ## Moment descent -/

open TensorProduct

variable {R : Type} [CommRing R]

section
variable {A : Type} [CommRing A] [Algebra R A]

lemma detect_geom [_root_.IsReduced A] (a b : A)
    (h : ∀ (y : (Sp R).GeomPt) (u : Sol y.rv A), u a = u b) :
    a = b := by
  have eq : PrimeSpectrum.zeroLocus {a - b} = Set.univ := by
    apply Set.eq_univ_of_forall
    intro P
    obtain ⟨x,rfl⟩ := OverPoint.ps_surjective P
    have e : x.rv a = x.rv b := h _ (OverPoint.liftSol _ (x.taut _))
    have e' := x.ps_mem_basicOpen (a - b)
    simpa [map_sub,e,PrimeSpectrum.mem_basicOpen,PrimeSpectrum.mem_zeroLocus] using e'
  have : a - b ∈ nilradical A := (PrimeSpectrum.zeroLocus_eq_univ_iff _).mp eq rfl
  exact sub_eq_zero.mp ((mem_nilradical.mp this).eq_zero)

variable [Algebra.Etale R A]

attribute [local instance] sp_etale

lemma ff_geom (h : ∀ y : (Sp R).GeomPt, Nonempty (Sol y.rv A)) :
    Module.FaithfullyFlat R A := by
  apply Module.FaithfullyFlat.of_comap_surjective
  intro P
  obtain ⟨x,rfl⟩ := OverPoint.ps_surjective P
  exact (x.nonempty_lift_iff (Sp.map (algebraMap R A))).mp ⟨x.liftSol.symm (h x).some⟩

lemma descend_geom [IsDomain R] (hne : ∀ y : (Sp R).GeomPt, Nonempty (Sol y.rv A))
    (a : A) (h : ∀ (y : (Sp R).GeomPt) (u v : Sol y.rv A), u a = v a) :
    ∃ c, algebraMap R A c = a := by
  have := ff_geom hne
  have : Algebra.Etale R (A ⊗[R] A) := .comp R A _
  have := reduced_etale (R := R) (A := A ⊗[R] A)
  have eq : (1 : A) ⊗ₜ[R] a = a ⊗ₜ[R] (1 : A) :=
    detect_geom _ _ fun y w =>
      h y (w.comp Algebra.TensorProduct.includeRight) (w.comp Algebra.TensorProduct.includeLeft)
  let Q := LinearMap.range (Algebra.linearMap R A)
  change a ∈ Q
  have one : (1 : A) ∈ Q := ⟨1,map_one (algebraMap R A)⟩
  apply (Submodule.Quotient.mk_eq_zero Q).mp
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := R) (B := A) _
  have e := congrArg (Q.mkQ.lTensor A) eq
  rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,
    show Q.mkQ 1 = 0 from (Submodule.Quotient.mk_eq_zero Q).mpr one,tmul_zero] at e
  rw [map_zero]
  exact e

end

variable [IsDomain R]
variable {A : Type} [CommRing A] [Algebra R A] [Algebra.Etale R A] [Module.Finite R A]

lemma frame (x : (Sp R).GeomPt) [Finite (Sol x.rv A)] :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B)
      (_ : Algebra.Etale R B) (_ : Module.Finite R B) (_ : Sol x.rv B)
      (sections : Sol x.rv A → A →ₐ[R] B),
      ∀ b : Sol x.rv B, ∃ p : EtPath x x, ∀ a : Sol x.rv A,
        b.comp (sections a) = p.trSol a := by
  let act : EtPath x x →* Equiv.Perm (Sol x.rv A) :=
    ⟨⟨fun p => p.trSol,FPath.trSol_refl⟩, fun p q => FPath.trSol_trans q p⟩
  let G := act.range
  let reg := (MulAction.toPermHom G G).comp act.rangeRestrict
  have hc : IsLocallyConstant reg := by
    refine IsLocallyConstant.comp (f := act.rangeRestrict) ?_ (MulAction.toPermHom G G)
    refine (IsLocallyConstant.iff_exists_open _).mpr fun p =>
      ⟨_, FPath.locallyConstant_trSol {act p}, rfl, fun _ h => Subtype.ext h⟩
  obtain ⟨B,_,_,_,_,e,he⟩ := realize reg hc
  have compat (a : Sol x.rv A) (p : EtPath x x) (b : Sol x.rv B) :
      p.trSol ((e.symm b).val a) = (e.symm (p.trSol b)).val a := by
    obtain ⟨g,rfl⟩ := e.surjective b
    rw [he,e.symm_apply_apply,e.symm_apply_apply]
    rfl
  choose s hs using (fun a => full _ (compat a))
  refine ⟨B,_,_,inferInstance,inferInstance,e 1,s,fun b => ?_⟩
  obtain ⟨p,hp⟩ := (e.symm b).prop
  exact ⟨p,fun a => (hs a b).trans (DFunLike.congr_fun hp.symm a)⟩

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def moment {C : Type*} [CommRing C] (g : I → J → C) (w : (J → I) → ℤ) : C :=
  ∑ v, (w v : C) * ∏ j, g (v j) j

lemma moment_inv {C : Type*} [CommRing C] (g h : I → J → C) (w : (J → I) → ℤ)
    (q : Equiv.Perm I) (hw : ∀ v, w (q ∘ v) = w v) (hg : ∀ i j, g i j = h (q i) j) :
    moment g w = moment h w := by
  refine Fintype.sum_equiv ((Equiv.refl J).arrowCongr q) _ _ fun v => ?_
  change _ = (w (q ∘ v) : C) * ∏ j, h (q (v j)) j
  simp only [hw,hg]

lemma descend_moment (x : (Sp R).GeomPt) (e : I ≃ Sol x.rv A) (f : J → A)
    (w : (J → I) → ℤ)
    (hw : ∀ p : EtPath x x, ∃ q : Equiv.Perm I,
      (∀ v, w (q ∘ v) = w v) ∧ ∀ i, p.trSol (e i) = e (q i)) :
    ∃ c : R, ∀ (y : (Sp R).GeomPt) (p : EtPath x y),
      moment (fun i j => p.trSol (e i) (f j)) w = y.rv c := by
  have := Finite.of_equiv _ e
  obtain ⟨B,_,_,_,_,b,s,hs⟩ := frame (A := A) x
  have hne (y : (Sp R).GeomPt) : Nonempty (Sol y.rv B) :=
    ⟨(path_nonempty x y).some.trSol b⟩
  let a := moment (fun i j => s (e i) (f j)) w
  have val (y : (Sp R).GeomPt) (p : EtPath x y) (u : Sol y.rv B) :
      u a = moment (fun i j => p.trSol (e i) (f j)) w := by
    obtain ⟨b',rfl⟩ := p.trSol.surjective u
    obtain ⟨t,ht⟩ := hs b'
    obtain ⟨q,hq,h⟩ := hw t
    simp only [a,moment,map_sum,map_mul,map_intCast,map_prod]
    refine moment_inv (fun i j => p.trSol b' (s (e i) (f j)))
      (fun i j => p.trSol (e i) (f j)) _ q hq fun i j => ?_
    rw [← h,← ht,FPath.trSol_comp]; rfl
  obtain ⟨c,hc⟩ := descend_geom hne a (by
    intro y u v
    obtain ⟨p⟩ := path_nonempty x y
    rw [val y p,val y p])
  refine ⟨c,fun y p => ?_⟩
  rw [← val y p (hne y).some,← hc,Sol.commutes]

variable [EtaleAnFacts] [Cover.Clopen]

section
variable [StiffGeometry] [CharZero k] {D : Radar S P} {m : ℕ} [NeZero m]
variable {W : Sight S P} {ι : R →+* S.line.R}

lemma Waves.moment_sheet (U : Waves m W ι D A)
    (hs : ∀ x : Port S P, Function.Surjective ((siteOver ι).sendLoop x.geo))
    (f : J → A)
    (w : (J → Label P m) → ℤ)
    (hw : ∀ g : GL (P.F ⊕ P.T) (ZMod m), g.val.toBlocks₁₂ = 0 →
      ∀ v : J → Label P m, w (fun j => g.val *ᵥ v j) = w v) :
    ∃ c : R, ∀ {x} (hx : W.good x) {z} (p : πpath x.z z),
      moment (fun i j => U.sheet hx p i (f j)) w = coord S x.s z (ι c) := by
  have h {x y} (hx : W.good x) (hy : W.good y) (p) (v : J → Label P m) :
      w (D.twist m W hx hy p ∘ v) = w v :=
    hw _ (D.dial_block m W hx hy p) v
  obtain ⟨x,hx⟩ := W.nonempty
  obtain ⟨c,hc⟩ := descend_moment _ (U.e hx) f w (by
    intro p
    obtain ⟨p,rfl⟩ := hs x p
    exact ⟨_,h hx hx p,U.tr hx hx p⟩)
  refine ⟨c,?_⟩
  intro y hy z p
  obtain ⟨q⟩ := path_nonempty x.geo y.geo
  specialize hc ((y.ride p).over ι) ((siteOver ι).sendPath (q.trans (rideWalk y p)))
  have rv : ((y.ride p).over ι).rv = (coord S y.s z).comp ι :=
    ((y.ride p).geo.rv_push ι).trans (by rw [Port.rv]; rfl)
  refine Eq.trans ?_ (hc.trans (DFunLike.congr_fun rv c))
  symm
  refine moment_inv _ _ _ _ (h hx hy q) (fun i j => ?_)
  rw [Geom.sendPath_trans,FPath.trSol_trans,Equiv.trans_apply,U.tr hx hy q]
  rfl

lemma Waves.pulse (U : Waves m W ι D A)
    (hs : ∀ x : Port S P, Function.Surjective ((siteOver ι).sendLoop x.geo)) :
    Nonempty (Pulse W ι A m) := by
  have : Nonempty (Port S P) := ⟨W.nonempty.choose⟩
  obtain ⟨s,t⟩ := D.tone ι U.toLabels
  refine ⟨⟨U.sheet,U.mon,U.lift,
    fun _ _ _ f w hw => U.moment_sheet hs f w hw,s,t.bounds,?_⟩⟩
  intro x hx z p δ hδ v hv f
  have e := t.cusp (x.ride p) δ hδ hv f
  rw [← U.arc_value hx p] at e
  exact e

end

theorem Receiver.of_hypotheses [Radars] : Receiver := by
  constructor
  intro _ k _ _ n r S P W R _ _ _ _ _ ι hi hf he m _
  let := ι.toAlgebra
  have := ic_frac (R := R) (B := S.line.R) hi hf
  have h (x : Port S P) : Function.Surjective ((siteOver ι).sendLoop x.geo) :=
    send_surjective R x.geo
  obtain ⟨D⟩ := Radars.exists_radar S P
  obtain ⟨A,_,_,_,_,⟨U⟩⟩ := D.waves m W ι h hi he
  exact ⟨A,_,_,inferInstance,inferInstance,U.pulse h⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
