module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.MeromorphicDescent
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.NegativeSection
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.Card
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoverEnds
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.ShoreProof


noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open SurfaceMetric SurfaceEnergy JetCost Manifest TopologicalSpace Matrix Filter _root_.Topology
open Real (exp)
open scoped Matrix.Norms.L2Operator

variable {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {p : S → Ω} {r : Roof p}

namespace Clearing

/-! Compactified cover, and lifted action. -/

structure Fleet (r : Roof p) where
  act : deck r.b →* (r.cap.X ≃ₜ r.cap.X)
  bar (γ t) : act γ (r.cap.ι t) = r.cap.ι (γ.val t)
  globe (t) : r.globe (r.cap.ι t) = (r.b t : ℂ)
  good (a : Ω) : (a.val : OnePoint ℂ) ∉ branchValues r.globe
  finite : FiniteHol r.globe
  degree : fiberDegree r.globe = Nat.card (deck r.b)

lemma fleet (r : Roof p) (h : (Ω : Set ℂ)ᶜ.Finite) : Nonempty (Fleet r) := by
  have := r.b_reg.connected
  have := r.b_reg.surj.connectedSpace r.b_hol.continuous
  have fb : FiniteHol r.b :=
    ⟨r.b_hol, DeckQuotients.proper r.b_reg.cover r.b_finite, r.b_finite⟩
  let k := Sail.cap Ω h
  obtain ⟨f, hf, -⟩ := CoverCompactification.prolong r.b_hol fb.proper r.cap k
  have ex : ∃ g : r.cap.X → OnePoint ℂ, ∀ h', Prolong r.cap (Sail.cap Ω h') r.b g :=
    ⟨f, fun _ => hf⟩
  have pro : Prolong r.cap k r.b r.globe := Classical.epsilon_spec ex h
  obtain ⟨act, _, bar⟩ := CoverEndExtension.bar r
  refine ⟨act, bar, pro.comm, fun a => pro.regular ?_, pro.finiteHol fb,
    (pro.degree fb).trans (QuotientCharts.card_deck r.b_reg).symm⟩
  rintro ⟨t, nt, _⟩
  obtain ⟨u, hu, m, i⟩ := r.b_reg.cover.isLocalHomeomorph.isLocallyInjective t
  exact nt ⟨u, hu.mem_nhds m, i⟩

namespace Fleet
variable (b : Fleet r) {x y : r.cap.X}

include b

lemma open_good (t : r.T) : r.globe (r.cap.ι t) ∉ branchValues r.globe := by
  rw [b.globe]
  exact b.good _

lemma fixed (γ : deck r.b) : r.globe ∘ b.act γ = r.globe := by
  have c := b.finite.hol.continuous
  refine r.cap.dense.equalizer (c.comp (b.act γ).continuous) c ?_
  ext t
  simp [b.bar, b.globe, deck_act]

lemma contact (h : above r x y) (γ : deck r.b) (e : b.act γ x = y) :
    ∀ᶠ p in 𝓝 (x, y), r.globe p.1 = r.globe p.2 → b.act γ p.1 = p.2 := by
  obtain ⟨s, m, i⟩ : ∃ s ∈ 𝓝 y, Set.InjOn r.globe s :=
    by_contra fun n => h.2 ⟨y, n, h.1.symm⟩
  filter_upwards [((b.act γ).continuous.continuousAt.comp continuousAt_fst)
      (show s ∈ 𝓝 (b.act γ x) by rwa [e]), continuousAt_snd m] with p hp hq eq
  exact i hp hq ((congrFun (b.fixed γ) _).trans eq)

lemma free (hx : r.globe x ∉ branchValues r.globe) :
    Function.Injective (fun γ => b.act γ x) := by
  intro γ δ eq
  have hf t : r.globe t = r.globe (b.act δ t) := (congrFun (b.fixed δ) t).symm
  have ev := (continuousAt_id.prodMk (b.act δ).continuous.continuousAt).eventually
    (b.contact ⟨hf x, hx⟩ γ eq)
  obtain ⟨_, ⟨t, rfl⟩, e⟩ :=
    ((mem_closure_iff_frequently.mp (r.cap.dense x)).and_eventually ev).exists
  exact r.b_reg.deck_ext (r.cap.embed.injective ((b.bar γ t).symm.trans
    ((e (hf _)).trans (b.bar δ t))))

lemma transitive (h : above r x y) : ∃ γ, b.act γ x = y := by
  let F := r.globe ⁻¹' {r.globe x}
  let f (γ) : F := ⟨_, congrFun (b.fixed γ) x⟩
  have i : Function.Injective f := fun _ _ e => b.free h.2 (congrArg Subtype.val e)
  have : Finite F := (b.finite.finite _).to_subtype
  obtain ⟨e⟩ : Nonempty (deck r.b ≃ F) := by
    rw [← Finite.card_eq, Nat.card_coe_set_eq, b.finite.ncard h.2, b.degree]
  obtain ⟨γ, eq⟩ := (Finite.injective_iff_surjective_of_equiv e).mp i ⟨y, h.1.symm⟩
  exact ⟨γ, congrArg Subtype.val eq⟩

lemma mates (t : r.T) (γ : deck r.b) : above r (r.cap.ι t) (r.cap.ι (γ.val t)) :=
  ⟨by simp [b.globe, deck_act], b.open_good t⟩

/-- The descent local system: choose the deck turn at the pair. -/
lemma descend {U : Type} [Fintype U] [DecidableEq U] {ρ : deck r.b → Matrix U U ℂ}
    (unit : ∀ γ, ρ γ * (ρ γ)ᴴ = 1)
    (one : ρ 1 = 1)
    (mul : ∀ γ δ, ρ (γ * δ) = ρ γ * ρ δ) :
    ∃ A : Descent (above r) U,
      ∀ t (γ : deck r.b), A.change (r.cap.ι t) (r.cap.ι (γ.val t)) = ρ γ := by
  choose! who where_eq using (fun x y => fun h : above r x y => b.transitive h)
  have eq {x y} (h : above r x y) {γ} (e : b.act γ x = y) : who x y = γ :=
    b.free h.2 ((where_eq x y h).trans e.symm)
  refine ⟨⟨fun x y => ρ (who x y), fun _ => unit _, ?_, ?_, ?_⟩, ?_⟩
  · intro x h
    rwa [eq h (γ := 1) (by simp)]
  · intro x y z h g
    rw [← mul]
    exact congrArg _ (eq ⟨h.1.trans g.1, h.2⟩
      (by rw [map_mul, Homeomorph.mul_apply, where_eq x y h, where_eq y z g]))
  · intro x y h
    filter_upwards [b.contact h _ (where_eq x y h)] with p hp g
    exact congrArg _ (eq g (hp g.1))
  · exact fun t γ => congrArg _ (eq (b.mates t γ) (b.bar γ t))

variable {U : Type} [Fintype U] [DecidableEq U] {ρ : deck r.b → Matrix U U ℂ}
  {A : Descent (above r) U}
  (law : ∀ t (γ : deck r.b), A.change (r.cap.ι t) (r.cap.ι (γ.val t)) = ρ γ)

lemma partner {t : r.T} (h : above r (r.cap.ι t) y) :
    ∃ γ : deck r.b, r.cap.ι (γ.val t) = y := by
  obtain ⟨γ, e⟩ := b.transitive h
  exact ⟨γ, (b.bar γ t).symm.trans e⟩

include law
lemma obeys (f : r.cap.X → U → ℂ)
    (eq : ∀ t (γ : deck r.b), f (r.cap.ι (γ.val t)) = ρ γ *ᵥ f (r.cap.ι t))
    (off : ∀ x, x ∉ Set.range r.cap.ι → f x = 0) :
    Obeys A f := by
  refine fun _ _ _ => Eventually.of_forall ?_
  rintro ⟨x,y⟩ h
  change A.change x y *ᵥ f x = f y
  by_cases hx : x ∈ Set.range r.cap.ι
  · obtain ⟨t, rfl⟩ := hx
    obtain ⟨γ, rfl⟩ := b.partner h
    rw [law, eq]
  · rw [off x hx, mulVec_zero, off y]
    rintro ⟨t, rfl⟩
    obtain ⟨γ, e⟩ := b.partner ⟨h.1.symm, b.open_good t⟩
    exact hx ⟨_, e⟩

lemma frame [Portage] (u : r.T) (l : ℝ)
    (room : Metric.closedBall (r.b u : ℂ) (exp l) ⊆ (Ω : Set ℂ))
    (unit : ∀ γ, ρ γ * (ρ γ)ᴴ = 1) :
    Framed A (fun γ : deck r.b => r.bin (γ.val u) l) ρ := by
  refine ⟨unit, fun i j z hz => ?_⟩
  have C := Portage.clean r
  have m : (exp l : ℂ) * z ∈ (window r.b u).source := by
    apply C.clear.ball u room
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos l)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hz
  let w := window r.b u (exp l * z)
  have place (γ : deck r.b) : SurfaceEnergy.MeromorphicJets.place (r.bin (γ.val u) l) z = r.cap.ι (γ.val w) := by
    rw [show SurfaceEnergy.MeromorphicJets.place _ _ = r.win _ (exp l * z) from rfl, C.apply, C.clear.deck_eq _ _ m]
  rw [place, place, ← law w, ← law w j]
  have hi := b.mates w i
  exact (A.cocycle hi ⟨hi.1.symm.trans (b.mates w j).1, b.open_good _⟩).symm

end Fleet

/-! Input/output local equations for the section in this system. -/

open SurfaceEnergy.MeromorphicJets

open Classical in
def divisor (r : Roof p) (P : ℕ) (z : r.cap.X) : ℕ :=
  if z ∈ Set.range r.cap.ι then 0 else P

lemma away [Portage] (x y : r.T) (l : ℝ) (P : ℕ) :
    Away (r.duo x y l) (divisor r P) := by
  have h : Function.support (divisor r P) ⊆ (Set.range r.cap.ι)ᶜ :=
    fun _ hz hi => hz (by simp [divisor, hi])
  exact ⟨r.cap.finite.subset h, fun i =>
    Set.disjoint_left.mpr fun _ hz hz' => h hz' ((Portage.clean r).duo_disk i hz)⟩

variable {U V : Type} {F : r.T → Matrix U V ℂ} {P : ℕ}

lemma divisor_bound (mast : Mast r P F) (c : Tile r.cap.X) {z} (hz : z ∈ c.source) (i j) :
    ((-(divisor r P (c z) : ℤ) : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (onTile r c F i j) z := by
  obtain ⟨me,lo⟩ := mast.poles i j c hz
  unfold divisor
  split
  next h =>
    norm_num
    refine (tendsto_nhds_iff_meromorphicOrderAt_nonneg me).mp
      ⟨_, ((?_ : ContinuousAt _ _).comp (c.continuousAt hz)).continuousWithinAt⟩
    obtain ⟨w, hw⟩ := h
    rw [← hw, ← r.cap.embed.continuousAt_iff]
    simpa only [Function.comp_def, r.cap.embed.injective.extend_apply] using
      (mast.hol i j).continuous.continuousAt (x := w)
  exact lo

/-- The lifted shift formula on ports (used as a germ equality). -/
def Shift (r : Roof p) (x u : r.T) (l : ℝ) (δ : ℂ) : Prop :=
  ∀ γ : deck r.b, ∀ᶠ z : ℂ in 𝓝 0,
    place (r.bin (γ.val x) l) (δ+z) =
      r.cap.ι (window r.b (γ.val u) (exp l * z))

variable [Portage]

lemma ready (x : r.T) (l : ℝ) :
    ∀ᶠ u in 𝓝 x, Shift r x u l (slip r x u / exp l) := by
  refine eventually_all.mpr fun γ => ?_
  have recenter := (isClear r).recenter (γ.val x)
  filter_upwards [γ.val.continuous.continuousAt.eventually recenter] with u hu
  simp only [deck_act] at hu
  have tg : Tendsto (fun z : ℂ => exp l * z) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℂ))).const_mul (exp l : ℂ)
  filter_upwards [tg.eventually ((isClear r).shift_ev _ hu.1)] with z hz
  change r.win _ ((exp l:ℂ) * _) = _
  rw [(Portage.clean r).apply, mul_add, mul_div_cancel₀ _ (by simp), slip, ← hz, hu.2]

omit [Portage] in
lemma offset (x : r.T) (l : ℝ) :
    Tendsto (fun u => slip r x u / exp l) (𝓝 x) (𝓝 0) := by
  simpa [slip] using
    (((continuous_subtype_val.comp r.b_hol.continuous).continuousAt (x := x)).sub_const
      (r.b x).val).div_const (exp l : ℂ)

variable [Fintype U] [DecidableEq U]

def columnOfCoefficients {d : ℕ} (v : U × Fin d → ℂ) : Matrix (U × Fin d) Unit ℂ :=
  Matrix.of fun i _ => v i

omit [Portage] in
lemma package {d : ℕ} (v : U × Fin d → ℂ) (i : U) {z : ℂ} (hz : z ≠ 0) :
    (z^d)⁻¹ * (hor U d z * columnOfCoefficients v) i () = ∑ k, v (i,k) * z ^ ((k.val : ℤ) - d) := by
  rw [mul_apply, Fintype.sum_prod_type_right]
  simp [hor, columnOfCoefficients, Matrix.one_apply, zpow_sub₀ hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma issue [Penumbra] [Fintype V] [DecidableEq V] (b : Fleet r)
    (cof : (Ω : Set ℂ)ᶜ.Finite) {x y u w : r.T} {δ η : ℂ} {l : ℝ}
    (tw : Twins Ω (r.b x) (r.b y) l)
    (left : Shift r x u l δ) (right : Shift r y w l η)
    (ne : slip r u w ≠ 0)
    {ρ : deck r.b → Matrix U U ℂ} {G} (unit : ∀ γ, ρ γ * (ρ γ)ᴴ = 1)
    (rig : Rig r ρ P F G) (d : ℕ) :
    ∃ E : Issued (above r) (r.duo x y l) (divisor r P) δ η ρ ρ d,
      (∀ (t : r.T) (γ : deck r.b),
        E.system.change (r.cap.ι t) (r.cap.ι (γ.val t)) = ρ γ) ∧
      (∀ t v, E.f v (r.cap.ι t) = umbra r u (exp l) d F G t *ᵥ v) ∧
      ∀ m v i (k : Fin m),
        (passageJet r u w d m F G l *ᵥ v) (i,k) =
        PowerSeries.coeff k.val (taylorSeries 0 (E.h v i)) := by
  let s : ℂ := exp l
  let N := umbra r u s d F G
  let f v t := N t * columnOfCoefficients v
  have sh v : Shadow r u s d ρ F G (columnOfCoefficients v) (f v) :=
    Penumbra.sectionLaw cof rig u (show s ≠ 0 by simp [s]) d _
  have mul (γ σ : deck r.b) : ρ (γ * σ) = ρ γ * ρ σ := by
    have e : ρ (γ * σ) * F u = (ρ γ * ρ σ) * F u := by
      rw [Matrix.mul_assoc, ← rig.equivF, ← rig.equivF, ← rig.equivF]
      rfl
    simpa only [Matrix.mul_assoc, rig.rightInv, Matrix.mul_one] using
      congrArg (· * G u) e
  obtain ⟨A, law⟩ := b.descend unit (sh 0).identity mul
  let lift v a i :=
    Function.extend r.cap.ι (fun t => f v t i ()) (fun _ => 0) a
  have interior v t i : lift v (r.cap.ι t) i = f v t i () :=
    r.cap.embed.injective.extend_apply _ _ _
  have mode t v : lift v (r.cap.ι t) = N t *ᵥ v := funext (interior v t)
  have off v a (ha : a ∉ Set.range r.cap.ι) : lift v a = 0 :=
    funext fun _ => Function.extend_apply' _ _ _ ha
  let W c v i z := spool r c s (f v) z i ()
  choose g ag pp using fun v i => (sh v).principal 1 i ()
  have reading {portal c θ} (shift : Shift r portal c l θ) v i (γ : deck r.b) :
      ∀ᶠ z in 𝓝 0,
        lift v (place (r.bin (γ.val portal) l) (θ+z)) i = ∑ j, ρ γ i j * W c v j z := by
    filter_upwards [shift γ, spool_mem r c (exp l)] with z e hz
    rw [e, interior, (isClear r).deck_eq _ _ hz, (sh v).deck_eq]
    rfl
  refine ⟨⟨A, b.frame law _ _ tw.left unit, b.frame law _ _ tw.right unit,
    lift, ?_, ?_, ?_, ?_, g, W w, ?_, fun _ _ _ => reading right _ _ _, ag, ?_, ?_, ?_⟩,
    law, mode, ?_⟩
  · intro v
    refine b.obeys law _ ?_ (off v)
    intro t γ
    funext i
    rw [interior, mode, (sh v).deck_eq]
    rfl
  · intro v v' _
    filter_upwards with a
    rw [Pi.add_apply]
    by_cases ha : a ∈ Set.range r.cap.ι
    · obtain ⟨t, rfl⟩ := ha
      rw [mode, mode, mode, mulVec_add]
    · rw [off _ _ ha, off _ _ ha, off _ _ ha, add_zero]
  · intro c v _
    filter_upwards with a
    rw [Pi.smul_apply]
    by_cases ha : a ∈ Set.range r.cap.ι
    · obtain ⟨t, rfl⟩ := ha
      rw [mode, mode, mulVec_smul]
    · rw [off _ _ ha, off _ _ ha, smul_zero]
  · rintro v i _ away c z hz rfl
    refine ⟨(sh v).meromorphic c hz i (), (sh v).order c hz ?_ i () _
      (divisor_bound rig.mastF c hz i)⟩
    intro γ
    have e := (left γ).self_of_nhds
    rw [add_zero, mul_zero, (isClear r).center] at e
    rw [← e]
    exact away γ
  · intro v γ i
    filter_upwards [(reading left v i γ).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
      eventually_all.mpr (pp v)] with z e hz ppz
    refine e.trans (Finset.sum_congr rfl fun j _ => ?_)
    have h := ppz j
    rw [(sh v).identity, Matrix.one_mul, package _ _ hz] at h
    rw [← h]
    rfl
  · exact fun v i => OAI.NumberTheory.Transcendence.Schanuel.Leakage.analyticAt_l2.mp ((sh v).analytic ne s) i ()
  · exact fun v v' i => Eventually.of_forall fun z =>
      congrFun (mulVec_add (N (window r.b w (s*z))) v v') i
  · exact fun c v i => Eventually.of_forall fun z =>
      congrFun (mulVec_smul (N (window r.b w (s*z))) c v) i
  · intro m v i k
    change _ = peel m (spool r w s (f v)) (i,k) ()
    rw [(sh v).reads ne]
    rfl

end Clearing

open Clearing in
public theorem Customs.of_prerequisites [Portage] [Penumbra] : Customs := by
  refine ⟨fun h => Mast.jet_scale h, ?_⟩
  intro Ω S _ _ p r x y l cof tw
  obtain ⟨b⟩ := fleet r cof
  refine ⟨b.finite, b.degree, b.good, fun a => offset a l,
    fun P => ⟨_, away x y l P, fun t => by simp [divisor], ?_⟩⟩
  have ct : Continuous (fun z : r.T × r.T => slip r z.1 z.2) :=
    let c := continuous_subtype_val.comp r.b_hol.continuous
    (c.comp continuous_snd).sub (c.comp continuous_fst)
  have ne : slip r x y ≠ 0 := sub_ne_zero.mpr (dist_pos.mp
    (lt_trans (by positivity) tw.sep)).symm
  filter_upwards [continuousAt_fst.eventually (ready x l), continuousAt_snd.eventually (ready y l),
    ct.continuousAt.eventually_ne ne] with z left right apart
  intros _ _ _ _ _ _ _ _ _
  exact issue b cof tw left right apart

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
