module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.Segre
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing
public import OAI.NumberTheory.Transcendence.Geo.Proj.Ample
public import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

/-!
# Chart criterion

If the pitch has a point as above, build a chart at it.

First make an affine parameter space for Segre tuples. Then pass
to a neighborhood.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open CategoryTheory Limits AlgebraicGeometry

variable {k : Type} [Field k]

variable {T U : Base k} {X : SchFT k}

open Filter

/-- Chart for normalized families. We want *one* chart with a
k-point; others then follow by translation. -/
structure Chart (X : SchFT k) (z : Point X) where
  baseObj : Base k
  [lft : LocallyOfFiniteType baseObj.hom]
  line : (prod X baseObj).Line
  norm : Normalized z line
  mono {A : Type} [CommRing A] {a : Sp A ⟶ Sp k} (f g : base a ⟶ baseObj)
    (h : ((act X f).lineMap line).Isomorphic ((act X g).lineMap line)) : f = g
  around {T : Base k} [IsLocallyNoetherian T.left] (N : (prod X T).Line) (hn : Normalized z N)
    {K : Type} [Field K] {p : Sp K ⟶ Sp k} (t : base p ⟶ T) (s : base p ⟶ baseObj)
    (h : ((act X t).lineMap N).Isomorphic ((act X s).lineMap line)) :
    ∀ᶠ n : Nbd T (center t) in atTop,
      ∃ f : base n.p ⟶ baseObj, ((act X n.j).lineMap N).Isomorphic ((act X f).lineMap line)

attribute [instance] Chart.lft

namespace Pitch
variable (P : Pitch X)
variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D]
    {a : Sp A ⟶ Sp k} {b : Sp B ⟶ Sp k} {d : Sp D ⟶ Sp k}

theorem raw_coeff (f : base b ⟶ base a) (x : A) :
    Sp.raw (coeff f x) = f.left.rawMap (Sp.raw x) := by
  have e := Scheme.Hom.spCoord_comp_map (𝟙 (Sp B)) (coeff f) x
  rw [Category.id_comp,Sp.map_pre,Scheme.Hom.spCoord_def,Scheme.Hom.spCoord_def,
    Scheme.Hom.id_rawMap,RingHom.id_apply] at e
  exact e.symm

theorem coeff_ext {f g : base b ⟶ base a} (e : coeff f = coeff g) : f = g := by
  ext : 1
  rw [← Sp.map_pre f.left, ← Sp.map_pre g.left]
  exact congrArg Sp.map e

theorem coeff_comp (f : base d ⟶ base b) (g : base b ⟶ base a) :
    coeff (f ≫ g) = (coeff f).comp (coeff g) := by
  rw [← Sp.pre_map ((coeff f).comp (coeff g)), Sp.map_comp, Sp.map_pre, Sp.map_pre]
  rfl

/-- Schematic closure of a condition. -/
theorem closure (a : Sp A ⟶ Sp k)
    (Q : ∀ {D : Type} [CommRing D] {d : Sp D ⟶ Sp k}, (base d ⟶ base a) → Prop) :
    ∃ (B : Type) (_ : CommRing B) (b : Sp B ⟶ Sp k) (i : base b ⟶ base a),
      IsClosedImmersion i.left ∧
      (∀ {D : Type} [CommRing D] {d : Sp D ⟶ Sp k} (f : base d ⟶ base a),
        Q f → ∃ g, g ≫ i = f) ∧
      (∀ x y : B, (∀ {D : Type} [CommRing D] {d : Sp D ⟶ Sp k} (g : base d ⟶ base b),
        Q (g ≫ i) → coeff g x = coeff g y) → x = y) := by
  let J : Ideal A :=
    ⨅ (D : Type) (_ : CommRing D) (d : Sp D ⟶ Sp k) (f : base d ⟶ base a) (_ : Q f),
      RingHom.ker (coeff f)
  let b := Sp.map (Ideal.Quotient.mk J) ≫ a
  let i : base b ⟶ base a := Over.homMk _ (show Sp.map (Ideal.Quotient.mk J) ≫ _ = _ from rfl)
  have fac {D : Type} [CommRing D] {d : Sp D ⟶ Sp k} (f : base d ⟶ base a) (hf : Q f) :
      ∃ g, g ≫ i = f := by
    have e : J ≤ RingHom.ker (coeff f) :=
      iInf_le_of_le D (iInf_le_of_le _ (iInf_le_of_le d (iInf_le_of_le f (iInf_le _ hf))))
    let u := Ideal.Quotient.lift J (coeff f) e
    have w : Sp.map u ≫ i.left = f.left :=
      (Sp.map_comp u (Ideal.Quotient.mk J)).symm.trans (by
        rw [show u.comp _ = coeff f by rfl]
        exact Sp.map_pre _)
    refine ⟨Over.homMk (Sp.map u) (by rw [← Over.w i, ← Category.assoc, w, Over.w]), ?_⟩
    ext : 1
    exact w
  refine ⟨_, _, b, i, ?_, fac, ?_⟩
  · exact IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk J))
      Ideal.Quotient.mk_surjective
  · intro x y h
    have r : coeff i = Ideal.Quotient.mk J := Sp.pre_map _
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    simp only [J, Ideal.mem_iInf, RingHom.mem_ker, map_sub, sub_eq_zero]
    intro D _ d f hf
    obtain ⟨g,rfl⟩ := fac f hf
    rw [coeff_comp,r]
    exact h g hf

/-- Equations on regular raw functions in a test family. -/
theorem raw_detect (Q : ∀ {D : Type} [CommRing D] {d : Sp D ⟶ Sp k}, (base d ⟶ base a) → Prop)
    (det : ∀ x y : A, (∀ {D : Type} [CommRing D] {d : Sp D ⟶ Sp k} (g : base d ⟶ base a),
        Q g → coeff g x = coeff g y) → x = y)
    {x y : (Sp A).Raw} (hx : (1 : (Sp A).Line).Reg x) (hy : (1 : (Sp A).Line).Reg y)
    (h : ∀ {D : Type} [CommRing D] {d : Sp D ⟶ Sp k} (g : base d ⟶ base a),
        Q g → g.left.rawMap x = g.left.rawMap y) : x = y := by
  obtain ⟨x,rfl⟩ := Sp.exists_raw x (fun _ _ => (Scheme.regAt_𝒪 _).mp (hx _))
  obtain ⟨y,rfl⟩ := Sp.exists_raw y (fun _ _ => (Scheme.regAt_𝒪 _).mp (hy _))
  exact congrArg Sp.raw (det x y fun g hg =>
    Sp.raw_injective (by rw [raw_coeff, raw_coeff]; exact h g hg))

def Regular (v : P.Paper T) : Prop := ∀ i, (constant P.H T).Reg (v i)

variable {P}

theorem Regular.pull {v : P.Paper T} (h : P.Regular v) (f : U ⟶ T) :
    P.Regular (P.pull f v) := by
  intro i
  rw [← pull_constant f]
  exact (h i).pull _

theorem at_pull (z : Point X) (f : U ⟶ T) (v : P.Paper T) (i) :
    (sec z U).rawMap (P.pull f v i) = f.left.rawMap ((sec z T).rawMap (v i)) := by
  unfold pull; rw [← raw_comp, sec_act, raw_comp]

theorem at_reg (z : Point X) {N : (Fiber X).Line} {s : (prod X T).Raw}
    (h : (constant N T).Reg s) :
    (1 : T.left.Line).Reg ((sec z T).rawMap s) := by
  rw [← constant_sec N z]
  exact h.pull _

variable [QC.CohFinite.{0}] [IsAlgClosed k] [IsProjective X.π] [IsIntegral (Fiber X)]

/-- If a tuple is legal after pullback by a schematically dense family,
then pullbacks generating the line are legal. -/
theorem legal_detect {v : P.Paper (base a)} (hv : P.Regular v)
    (det : ∀ x y : A, (∀ {D : Type} [CommRing D] {d : Sp D ⟶ Sp k} (g : base d ⟶ base a),
        P.Legal (P.pull g v) → coeff g x = coeff g y) → x = y)
    (f : T ⟶ base a)
    (h : (constant P.H T).Generates (P.pull f v)) : P.Legal (P.pull f v) := by
  refine ⟨h, ?_, ?_, ?_⟩
  · intro i j k l
    obtain ⟨ι,_,y,hy⟩ := sample (P.H * P.H)
    have hy' := (Evaluates.of_bijective hy).constant (a:=a)
    have r (i j) : (constant (P.H * P.H) (base a)).Reg (v i * v j) := by
      rw [constant, map_mul]
      exact (hv i).mul (hv j)
    rw [pull, pull, pull, pull, ← map_mul, ← map_mul]
    apply congrArg (act X f).rawMap
    apply (hy' _ (fun _ => (r (i,l) (k,j)).pull _)).unique
    · refine ⟨r _ _, fun j' => raw_detect _ det (at_reg _ (r _ _)) (at_reg _ (r _ _)) ?_⟩
      intro D _ d g hg
      rw [map_mul, map_mul, map_mul, map_mul, ← at_pull, ← at_pull, ← at_pull,
        ← at_pull, ← map_mul, ← map_mul, hg.minors]
    · exact ⟨r _ _, fun _ => rfl⟩
  · intro p
    rw [at_pull]
    suffices (sec P.z (base a)).rawMap (v p) = 1 by rw [this,map_one]
    refine raw_detect _ det (at_reg _ (hv p)) (LineBundle.reg_one _) ?_
    intro D _ d g hg
    rw [← at_pull,hg.z,map_one]
  · intro i j k e
    rw [at_pull]
    suffices (sec (P.y k) (base a)).rawMap (v (i,j)) = 0 by rw [this,map_zero]
    refine raw_detect _ det (at_reg _ (hv _)) (LineBundle.reg_zero _) ?_
    intro D _ d g hg
    rw [← at_pull,hg.y _ _ _ e,map_zero]

variable (P)

/-- Parametrize all tuples by sample values. -/
theorem parameters :
    ∃ (A : Type) (_ : CommRing A) (a : Sp A ⟶ Sp k) (_ : LocallyOfFiniteType a)
      (v : P.Paper (base a)), P.Regular v ∧
      ∀ {B : Type} [CommRing B] {b : Sp B ⟶ Sp k} (w : P.Paper (base b)), P.Regular w →
        ∃! f : base b ⟶ base a, P.pull f v = w := by
  obtain ⟨ι,_,y,h⟩ := sample P.H
  have ev := Evaluates.of_bijective h
  let A := MvPolynomial ((P.I × P.I) × ι) k
  let X' := MvPolynomial.X (R:=k) (σ:= (P.I × P.I) × ι)
  let C : k →+* A := MvPolynomial.C
  let a := Sp.map C
  choose v hv using fun i =>
    (ev.constant (a:=a) (fun j => Sp.raw (X' (i,j)))
      (fun j => by rw [constant_sec]; exact sp_reg _)).exists
  have r : P.Regular v := fun i => (hv i).1
  refine ⟨_, _, a, ?_, v, r, ?_⟩
  · exact (HasRingHomProperty.Spec_iff (P:=@LocallyOfFiniteType)
      (φ:=CommRingCat.ofHom C)).mpr (show (algebraMap k A).FiniteType from RingHom.finiteType_algebraMap.mpr inferInstance)
  intro B _ b w hw
  have ex (p : (P.I × P.I) × ι) :
      ∃ x, Sp.raw x = (sec (y p.2) (base b)).rawMap (w p.1) :=
    Sp.exists_raw _ (fun x _ => (Scheme.regAt_𝒪 _).mp (at_reg _ (hw _) x))
  choose c hc using ex
  let g := MvPolynomial.eval₂Hom (Sp.pre b) c
  have w' : Sp.map g ≫ a = b := by
    rw [show a = Sp.map C by rfl, ← Sp.map_comp,
      show g.comp C = Sp.pre b from RingHom.ext fun _ => MvPolynomial.eval₂Hom_C _ _ _,
      Sp.map_pre]
  let f : base b ⟶ base a := Over.homMk _ w'
  have eq : coeff f = g := Sp.pre_map _
  refine ⟨f, funext fun i => ?_, ?_⟩
  · apply (ev.constant _ (fun _ => (hw i).pull _)).unique
    · refine ⟨r.pull f i, fun j => ?_⟩
      rw [at_pull, (hv i).2, ← raw_coeff,eq]
      rw [show g (X' (i,j)) = c (i,j) from MvPolynomial.eval₂Hom_X' ..]
      exact hc (i,j)
    · exact ⟨hw i, fun _ => rfl⟩
  · intro f' e
    apply coeff_ext
    rw [eq]
    refine MvPolynomial.ringHom_ext ?_ ?_
    · have ec : Sp.map ((coeff f').comp C) = b := by
        rw [Sp.map_comp,Sp.map_pre]
        exact Over.w f'
      have ec' : (coeff f').comp C = Sp.pre b :=
        (Sp.pre_map _).symm.trans (congrArg Sp.pre ec)
      exact fun x => (DFunLike.congr_fun ec' x).trans (MvPolynomial.eval₂Hom_C _ _ _).symm
    · rintro ⟨i,j⟩
      apply Sp.raw_injective
      rw [raw_coeff, show g (MvPolynomial.X _) = _ from MvPolynomial.eval₂Hom_X' ..]
      rw [hc]
      rw [← e, at_pull,(hv i).2]

theorem universal :
    ∃ (T : Base k) (_ : LocallyOfFiniteType T.hom) (v : P.Paper T), P.Legal v ∧
      ∀ {D : Type} [CommRing D] {d : Sp D ⟶ Sp k} (w : P.Paper (base d)), P.Legal w →
        ∃! f : base d ⟶ T, P.pull f v = w := by
  obtain ⟨A,_,a,ha,v,hv,test⟩ := parameters P
  obtain ⟨B,_,b,i,hi,fac,det⟩ := closure a (fun f => P.Legal (P.pull f v))
  have hr := hv.pull i
  obtain ⟨W,hW⟩ := generation_open hr
  let T := base (W.ι ≫ b)
  let j : T ⟶ base b := Over.homMk _ (show W.ι ≫ b = _ from rfl)
  have : IsOpenImmersion j.left := show IsOpenImmersion W.ι by infer_instance
  have range : Set.range j.left = W := Scheme.Opens.range_ι _
  refine ⟨T, ?_, P.pull j (P.pull i v), legal_detect hr ?_ j ?_, ?_⟩
  · rw [← Over.w (j ≫ i), Over.comp_left]
    change LocallyOfFiniteType (_ ≫ a)
    infer_instance
  · intro x y h
    exact det x y (fun g hg => h g (by rw [← pull_comp]; exact hg))
  · have := (hW j).mpr range.le
    rw [pull_constant] at this
    exact this
  intro D _ d w hw
  obtain ⟨f,e,u⟩ := test w hw.gen.reg
  change P.pull f v = w at e
  obtain ⟨g,rfl⟩ := fac f (by rw [e]; exact hw)
  have hg : Set.range g.left ⊆ W := by
    rw [← hW,pull_constant]
    change (constant _ _).Generates (P.pull g (P.pull i v))
    rw [← pull_comp,e]
    exact hw.gen
  obtain ⟨r,rfl⟩ := openLift j g (by rwa [range])
  refine ⟨r, by dsimp only; rw [← pull_comp, ← pull_comp,e], fun s hs => ?_⟩
  have : (s ≫ j) ≫ i = (r ≫ j) ≫ i := u _ (by dsimp only; rw [pull_comp,pull_comp]; exact hs)
  ext : 1
  apply (cancel_mono j.left).mp
  apply (cancel_mono i.left).mp
  exact congrArg Over.Hom.left this

end Pitch
namespace Pitch

variable {A B : Type} [CommRing A] [CommRing B]
    {a : Sp A ⟶ Sp k} {b : Sp B ⟶ Sp k}
    {P : Pitch X} {N M : (prod X T).Line}

def Good (P : Pitch X) (N : (prod X T).Line) : Prop :=
  P.Interp N ∧ P.Interp (P.other N)

theorem Good.iso (h : P.Good N) (e : N.Isomorphic M) : P.Good M :=
  ⟨h.1.iso e,h.2.iso (P.iso_other e)⟩

variable [Smooth X.π] [IsProjective X.π]

theorem Good.pull {N : (prod X (base a)).Line}
    (h : P.Good N) (f : base b ⟶ base a) : P.Good ((act X f).lineMap N) := by
  rw [Good, ← pull_other]
  exact ⟨fun i => (h.1 i).pull _ rfl, fun i => (h.2 i).pull _ rfl⟩

variable [QC.CohFinite.{0}]

theorem Good.shrink [IsLocallyNoetherian T.left]
    {K : Type} [Field K] {p : Sp K ⟶ Sp k} {t : base p ⟶ T}
    (h : P.Good ((act X t).lineMap N)) :
    ∀ᶠ n : Nbd T (center t) in atTop, P.Good ((act X n.j).lineMap N) := by
  simp only [Good, ← pull_other] at h ⊢
  exact h.1.shrink.and h.2.shrink

/-- Around a fiber where a family is represented, get a print. -/
theorem Prints.shrink [IsLocallyNoetherian T.left]
    {K : Type} [Field K] {p : Sp K ⟶ Sp k} {t : base p ⟶ T}
    {M : (prod X (base p)).Line} {v}
    (h : P.Prints M v) (g : P.Good M)
    (hn : Normalized P.z N)
    (e : ((act X t).lineMap N).Isomorphic M) :
    ∀ᶠ n : Nbd T (center t) in atTop, ∃ v', P.Prints ((act X n.j).lineMap N) v' := by
  have other : M.Isomorphic ((act X t).lineMap N) := e.symm
  have e' := P.iso_other other
  rw [← pull_other] at e'
  have hn' := P.other_normalized hn
  filter_upwards [
    Runs.shrink hn (h.runs.1.iso other (hn.pull _)) (g.1.iso other),
    Runs.shrink hn' (h.runs.2.iso e' (hn'.pull _)) (g.2.iso e')
    ] with n a b
  rw [pull_other] at b
  exact runs_prints a b

variable [IsAlgClosed k] [IsIntegral (Fiber X)]

theorem chart (M : (Fiber X).Line) (g : P.Good M)
    (runs : P.Runs M) (other : P.Runs (P.other M)) :
    ∃ C : Chart X P.z, Nonempty (star k ⟶ C.baseObj) := by
  obtain ⟨v₀,h₀⟩ := runs_prints runs other
  obtain ⟨T,_,v,hv,lift⟩ := universal P
  obtain ⟨N,r⟩ := hv.prints
  obtain ⟨t,e₀,-⟩ := lift v₀ h₀.legal
  have inj {A : Type} [CommRing A] {a : Sp A ⟶ Sp k} (f g : base a ⟶ T)
      (e : P.pull f v = P.pull g v) : f = g := (lift _ (hv.pull g)).unique e rfl
  change P.pull t v = v₀ at e₀
  rw [← e₀] at h₀
  have := LocallyOfFiniteType.isLocallyNoetherian T.hom
  obtain ⟨n,gn⟩ := (g.iso (h₀.isomorphic (r.pull t))).shrink.exists
  have rn := r.pull n.j
  refine ⟨{
    baseObj := base n.p, lft := ?_, line := _, norm := rn.normalized,
    mono := ?_, around := ?_ }, ⟨n.liftPt.choose⟩⟩
  · rw [← Over.w n.j]
    infer_instance
  · intro A _ a f h e
    have eq := (rn.pull h).uniq (rn.pull f) e (gn.pull h).1 (gn.pull h).2
    have : h ≫ n.j = f ≫ n.j := inj _ _ (by rw [pull_comp,pull_comp]; exact eq)
    ext : 1
    apply (cancel_mono n.j.left).mp
    exact congrArg Over.Hom.left this.symm
  intro U _ L hL K _ p t s e
  have rs := rn.pull s
  have gs := gn.pull s
  -- Represent near t in T, then shrink to land in the chosen chart.
  obtain ⟨m,w,rm⟩ := (rs.shrink gs hL e).exists
  obtain ⟨i,hi,-⟩ := lift w rm.legal
  change P.pull i v = w at hi
  subst w
  have iso := rm.isomorphic (r.pull i)
  obtain ⟨t',ht⟩ := m.liftPt
  have eq : s ≫ n.j = t' ≫ i := by
    apply inj; rw [pull_comp,pull_comp]
    exact rs.uniq (rm.pull t') (by rw [line_trans ht]; exact e) gs.1 gs.2
  let W := i.left ⁻¹ᵁ n.j.left.opensRange
  have hw : center t ∈ m.j.left '' W := by
    refine ⟨center t', ?_, by rw [← center_comp]; exact congrArg center ht⟩
    exact ⟨center s, by rw [← center_comp, ← center_comp, eq]⟩
  filter_upwards [Nbd.shrink m.j W W.isOpen hw] with k fit
  obtain ⟨g,eg,hg⟩ := fit
  obtain ⟨f,ef⟩ := openLift n.j (g ≫ i) (by
    rintro _ ⟨x,rfl⟩
    exact hg (Set.mem_range_self x))
  refine ⟨f, ?_⟩
  rw [line_trans ef, act_comp, line_comp, ← line_trans eg]
  exact iso.pull _

end Pitch

/-! ### Getting started -/

open Function

private theorem generating {M : (Fiber X).Line} (hg : M.GloballyGenerated)
    {ι : Type} [Fintype ι] (s : ι → Space M)
    (h : ∀ w, ∃ c : ι → k, w = ∑ i, c i • s i) : M.Generates (fun i => S.raw (s i)) := by
  refine ⟨fun _ => S.reg _, fun x => ?_⟩
  obtain ⟨v,hv,e⟩ := hg x
  obtain ⟨c,hc⟩ := h (S.mk v hv)
  have h := congrArg S.raw hc
  rw [map_sum,S.raw_mk] at h
  rw [h, Finset.sum_apply] at e
  by_contra! hn
  have m : ∀ i, S.raw (c i • s i) x ∈ IsLocalRing.maximalIdeal ((Fiber X).Os x) := by
    intro i
    rw [S.raw_smul]
    exact (IsLocalRing.maximalIdeal _).mul_mem_left _ (hn i)
  exact (show _ ∈ IsLocalRing.maximalIdeal ((Fiber X).Os x) from
    Submodule.sum_mem _ (fun i _ => m i)) e

theorem exists_ample [IsProjective X.π] :
    ∃ M : (Fiber X).Line, M.GloballyGenerated ∧ Bound M 0 := by
  obtain ⟨ι,_,g,_⟩ := IsProjective.embedding (f:=snd X (star k))
  obtain ⟨n,hn⟩ := (Proper.Twists.vanishing_affine (snd X (star k)) g
    (LineBundle.fp 1)).exists
  rw [← LineBundle.toMod_mul,mul_one] at hn
  exact ⟨_,(PSpace.generates_pull_X g).globallyGenerated.pow n,hn⟩

instance fst_star_isIso (X : SchFT k) : IsIso (fst X (star k)) :=
  show IsIso (pullback.fst X.π (𝟙 _)) by infer_instance

theorem fiber_integral [Smooth X.π] [ConnectedSpace X.X] : IsIntegral (Fiber X) :=
  have : ConnectedSpace (Fiber X) := (fst X (star k)).homeomorph.symm.surjective.connectedSpace (by fun_prop)
  Scheme.Hom.isIntegral_of_smooth (snd X (star k))

private theorem corner [IsIntegral (Fiber X)] [IsAlgClosed k] (M : (Fiber X).Line)
    {ι : Type} [Finite ι] (s : ι → Space M) (hne : ∀ i, s i ≠ 0) :
    ∃ z, ∀ i, atPoint M z (s i) ≠ 0 := by
  let W (i) := (Fiber X).unitOpen (S.raw (s i))
  have nw (i) : (W i : Set (Fiber X)).Nonempty :=
    unit_nonempty (s i).reg (fun he => hne i (S.ext (by rw [he,map_zero])))
  have gw (i) : genericPoint (Fiber X) ∈ W i :=
    ((genericPoint_spec _).mem_open_set_iff (W i).isOpen).mpr
      (by rw [Set.univ_inter]; exact nw i)
  obtain ⟨z,hz⟩ := sec_hits (isOpen_iInter_of_finite fun i => (W i).isOpen)
    ⟨_, Set.mem_iInter.mpr gw⟩
  refine ⟨z, fun i h => ?_⟩
  have := ((sec z _).isUnit_rawMap _ _).mpr
    ((s i).reg.mem_unitOpen.mp (Set.mem_iInter.mp hz i))
  rw [← raw_atPoint, h, map_zero] at this
  exact this.ne_zero rfl

/-- Take any sufficiently ample line and interpolate.
Use an evaluation basis and a final point at which all members are
nonvanishing; this allows replacing any one evaluation in the basis
by the one at the final point. -/
theorem seed [QC.CohFinite.{0}] [IsAlgClosed k]
    [Smooth X.π] [IsProjective X.π] [ConnectedSpace X.X] :
    ∃ (z : Point X) (C : Chart X z), Nonempty (star k ⟶ C.baseObj) := by
  classical
  have : IsIntegral (Fiber X) := fiber_integral
  obtain ⟨M,hg,hb⟩ := exists_ample (X:=X)
  obtain ⟨ι,_,y,hy⟩ := sample M
  let := Fintype.ofFinite ι
  let f := atPoint M ∘ y
  choose s hs using fun i : ι => hy.2 (fun j => if i = j then 1 else 0)
  have hs' (i j) : f j (s i) = if i = j then 1 else 0 := congrFun (hs i) j
  obtain ⟨z,hz⟩ := corner M s (fun i h => by simpa [h] using hs' i i)
  let c i := atPoint M z (s i)
  let t (i) := (c i)⁻¹ • s i
  have tz (i) : atPoint M z (t i) = 1 := by
    rw [show t i = (c i)⁻¹ • s i from rfl, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ (hz i)
  have ty (i j) (h : i ≠ j) : f j (t i) = 0 := by dsimp [t]; rw [map_smul, hs', ite_eq_right h, smul_zero]
  have span (w : Space M) : w = ∑ i, f i w • s i := by
    apply hy.1
    funext j
    change f j w = f j _
    simp [hs']
  have gen := generating hg t fun w => by
    use fun i => f i w * c i
    refine (span w).trans (Finset.sum_congr rfl (fun i _ => ?_))
    dsimp [t]
    rw [mul_smul, smul_smul (c i), mul_inv_cancel₀ (show c i ≠ 0 from hz i), one_smul]
  have : Nonempty ι :=
    ⟨(gen.exists_isUnit (genericPoint (Fiber X))).choose⟩
  let P : Pitch X := { I := ι, z := z, y := y, H := M * M }
  have ro : P.other M = M := by
    rw [Pitch.other, constant_star]
    exact mul_div_cancel_right _ _
  have runs : P.Runs M := by
    refine ⟨_, ⟨gen.reg, fun i => ?_, fun i j h => ?_⟩, gen⟩
    · rw [← raw_atPoint, show P.z = z by rfl, tz, map_one]
    · rw [← raw_atPoint, show atPoint M (P.y j) (t i) = 0 from ty i j h, map_zero]
  suffices hi : P.Interp M from ⟨_, Pitch.chart M ⟨hi,by rwa [ro]⟩ runs (by rwa [ro])⟩
  intro i
  refine ⟨hb, Evaluates.of_bijective ?_⟩
  have hd := (LinearEquiv.ofBijective _ hy).finrank_eq
  have hinj : Injective (LinearMap.pi (atPoint M ∘ P.tuple i)) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro w hw
    have wz : atPoint M z w = 0 := by
      simpa [Pitch.tuple, show P.z = z by rfl] using congrFun hw i
    have eq : w = f i w • s i := by
      refine (span w).trans (Fintype.sum_eq_single i ?_)
      intro j e
      have hj := congrFun hw j
      rw [LinearMap.pi_apply, comp_apply, Pitch.tuple, ite_eq_right (Ne.symm e)] at hj
      rw [show f j w = 0 from hj, zero_smul]
    rw [eq, map_smul, smul_eq_mul] at wz
    rw [eq,(mul_eq_zero.mp wz).resolve_right (hz i),zero_smul]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
