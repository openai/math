module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FiniteCoordinates
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Atlas.AtlasBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FiniteBase

/-!
# Putting the finite symmetries in phase coordinates (U6)

The phase-preserving symmetries commute with the lift rotations, which
are transitive on a phase fiber. Thus there is no nontrivial small
normal subgroup of the symmetry group (for this we use Lie theory only on a
single fiber and propagate triviality using normality). Quotienting also
by a central period, this permits lifting phase translations to a central
one-parameter subgroup ("SplittingResult"). Thus the action is free:
an element fixing one point then fixes a whole fiber and hence every fiber.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Filter Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {Y : Type} [TopologicalSpace Y] {A : Arrays ℝ Y}
variable {R : Rotations D Y} {I J : Type}

namespace Atlas.Action

variable {M : Atlas A} (P : M.Action) (L : M.Lifts R)

lemma surj_act (g) : Function.Surjective (P.act g) :=
  fun y => ⟨P.act g⁻¹ y, by rw [← act_mul,mul_inv_cancel,act_one]⟩

lemma inj_act (g) : Function.Injective (P.act g) :=
  Function.LeftInverse.injective (g := P.act g⁻¹)
    (fun y => by rw [← act_mul, inv_mul_cancel, act_one])

lemma continuous_act (x) : Continuous (fun g => P.act g x) :=
  P.continuous.comp (continuous_id.prodMk continuous_const)

lemma t_one : P.t 1 = 0 := by simpa using (P.t_mul 1 1).symm

lemma t_inv (g) : P.t g⁻¹ = -P.t g :=
  eq_neg_of_add_eq_zero_left (by rw [← t_mul, inv_mul_cancel, t_one])

lemma commutes (x a g) : P.act g (L.r x a) = L.r (P.act g x) a := by
  apply M.sep
  · rw [P.phase,L.phase,L.phase,P.phase, add_sub_assoc]
  intro y
  obtain ⟨y,rfl⟩ := P.surj_act g y
  have h (x y) : M.k (L.r x a) y = R.rot a 1 (M.k x y) := by
    simpa only [L.one] using L.edge x y a 1
  rw [P.edge, h, h, P.edge]

include L in
lemma central_period (a : D) (ha : a ∈ Subgroup.center D) :
    ∃ g ∈ Subgroup.center P.G, P.t g = -time a := by
  obtain ⟨g,hg,hg'⟩ := P.recovery (I := M.X × ℕ) Prod.fst (fun i => L.r i.1 a) (-time a)
    (by
      intro z s
      obtain ⟨n,hn⟩ := (s.finite_toSet.image Prod.snd).exists_notMem
      exact ⟨(z,n),fun h => hn ⟨_,h,rfl⟩, rfl⟩)
    (fun i => by rw [L.phase, sub_eq_add_neg, add_comm])
    (fun i j _ => (L.edge ..).trans (R.central a ha _))
  have h (x) : P.act g x = L.r x a := (hg' (x,0)).symm
  exact ⟨g, Subgroup.mem_center_iff.mpr fun b => P.faithful (funext fun x => by
    rw [act_mul, act_mul, h, h, commutes]), hg⟩

/-- Lift rotations that match some element of N at x. -/
def partners (x : M.X) (N : Subgroup P.G) : Subgroup (kerTime D) where
  carrier := {l | ∃ g ∈ N, P.act g x = L.r x l}
  one_mem' := ⟨1, N.one_mem, (P.act_one x).trans (L.one x).symm⟩
  mul_mem' := by
    rintro l m ⟨g,hg,hg'⟩ ⟨b,hb,hb'⟩
    exact ⟨g*b,N.mul_mem hg hb,by rw [act_mul,hb',commutes,hg',L.mul]; rfl⟩
  inv_mem' := by
    rintro l ⟨g,hg,hg'⟩
    exact ⟨g⁻¹,N.inv_mem hg,P.inj_act g (by
      rw [← act_mul,mul_inv_cancel,act_one,commutes,hg',L.mul,
        Subgroup.coe_inv,mul_inv_cancel,L.one])⟩

lemma partners_bot (x : M.X) (l : kerTime D) :
    l ∈ P.partners L x ⊥ ↔ x = L.r x l := by
  change (∃ g ∈ (⊥ : Subgroup P.G), _) ↔ _
  simp [P.act_one]

include L in
lemma detects [AtPrime D] (S : SplittingResult) (x : M.X) : DetectsNormals P.t := by
  let H := P.partners L x ⊥
  have hc : IsClosed (H : Set (kerTime D)) := by
    have : (H : Set (kerTime D)) = {l : kerTime D | x = L.r x l} := Set.ext (P.partners_bot L x)
    exact this.symm ▸ isClosed_eq continuous_const (L.continuous x)
  have : H.Normal := by
    constructor
    intro l hl m
    have h (y) : L.r y l = y := by
      obtain ⟨g,rfl⟩ := P.trans x y
      rw [← P.commutes, ← (P.partners_bot L x l).mp hl]
    apply (P.partners_bot L x _).mpr
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [← L.mul, ← L.mul, h, L.mul, mul_inv_cancel, L.one]
  have := (finiteHyp D).compactLie
  have := S.quotient H hc
  let q := QuotientGroup.mk' H
  have q_cont : Continuous q := QuotientGroup.continuous_mk
  have q_eq (l) : q l = 1 ↔ x = L.r x l :=
    (QuotientGroup.eq_one_iff _).trans (P.partners_bot L x l)
  obtain ⟨U,hU,hU'⟩ := IsLie.nss (G := kerTime D ⧸ H)
  let B := (fun l : kerTime D => L.r x l) '' (q ⁻¹' (interior U)ᶜ)
  have cb : IsCompact B :=
    (isOpen_interior.isClosed_compl.preimage q_cont).isCompact.image (L.continuous x)
  let C := (fun g => P.act g x) ⁻¹' B
  have c0 : C ⊆ P.t ⁻¹' {0} := by
    rintro g ⟨l,-,he⟩
    have h := P.phase g x
    change L.r x l = P.act g x at he
    rw [← he,L.phase,time_ker,sub_zero] at h
    exact (add_right_cancel (h.symm.trans (zero_add _).symm))
  refine ⟨C, (P.proper.isCompact_preimage isCompact_singleton).of_isClosed_subset
    (cb.isClosed.preimage (P.continuous_act x)) c0, ?_, fun g hg => c0 hg, ?_⟩
  · rintro ⟨l,hl,h⟩
    have : q l = 1 := (q_eq l).mpr ((h.trans (P.act_one x)).symm)
    exact hl (show q l ∈ interior U from this.symm ▸ mem_interior_iff_mem_nhds.mpr hU)
  intro N hN hn hmiss
  have he : (P.partners L x N).map q = ⊥ := hU' _ (by
    rintro _ ⟨l,⟨g,hg,e⟩,rfl⟩
    apply interior_subset
    by_contra h
    exact hmiss g hg ⟨l,h,e.symm⟩)
  have fix (g) (hg : g ∈ N) : P.act g x = x := by
    obtain ⟨l,hl⟩ := L.trans (x := x) (y := P.act g x)
      (by rw [P.phase, hn g hg, zero_add])
    have : q l ∈ (P.partners L x N).map q := ⟨l,⟨g,hg,hl.symm⟩,rfl⟩
    rw [he, Subgroup.mem_bot] at this
    exact ((q_eq l).mp this).trans hl |>.symm
  apply N.eq_bot_iff_forall.mpr
  intro g hg
  apply P.faithful
  funext y
  obtain ⟨b,rfl⟩ := P.trans x y
  apply P.inj_act b⁻¹
  rw [act_one, ← act_mul, ← act_mul, fix _ (by simpa only [inv_inv] using hN.conj_mem g hg b⁻¹),
    ← act_mul, inv_mul_cancel, act_one]

def ker : Subgroup P.G where
  carrier := {a | P.t a = 0}
  one_mem' := P.t_one
  mul_mem' := by simp +contextual [P.t_mul]
  inv_mem' := by simp [P.t_inv]

instance : CompactSpace P.ker := isCompact_iff_compactSpace.mp
  (P.proper.isCompact_preimage isCompact_singleton)

structure Chart (P : M.Action) (L : M.Lifts R) extends PhaseLine P.t where
  x : M.X
  s_x : M.s x = 0

lemma chart [AtPrime D] (S : SplittingResult) (h : A.Good) :
    Nonempty (Chart P L) := by
  obtain ⟨x,hx⟩ := M.surj h 0
  have ht (t) : ∃ g, P.t g = t := by
    obtain ⟨y,hy⟩ := M.surj h t
    obtain ⟨g,hg⟩ := P.trans x y
    exact ⟨g, by rw [← hy, ← hg, P.phase, hx, add_zero]⟩
  obtain ⟨a,ha,ha'⟩ := (finiteHyp D).central
  obtain ⟨g,hg,hg'⟩ := P.central_period L a⁻¹ ((Subgroup.center D).inv_mem ha)
  obtain ⟨c⟩ := S.split P.t P.t_mul P.proper ht
    ⟨g,hg,by rwa [hg',time_inv,neg_neg]⟩ (P.detects L S x)
  exact ⟨⟨c,x,hx⟩⟩

namespace Chart

variable {P L} (F : Chart P L)

def vertex (s : ℝ) (g : P.ker) := P.act (F.c s) (P.act g F.x)

lemma c_zero : F.c 0 = 1 := by simpa using (F.add 0 0).symm

lemma vertex_phase (s g) : M.s (F.vertex s g) = s := by
  have hg : P.t g = 0 := g.property
  rw [vertex,P.phase,P.phase,F.phase,hg,F.s_x,add_zero,add_zero]

lemma chart_surj (s) (y) (hy : M.s y = s) : ∃ g, F.vertex s g = y := by
  obtain ⟨w,hw⟩ := P.surj_act (F.c s) y
  obtain ⟨g,rfl⟩ := P.trans F.x w
  rw [← hw,P.phase,P.phase,F.phase,F.s_x,add_zero] at hy
  exact ⟨⟨g,show P.t g = 0 by simpa using hy⟩,hw⟩

lemma free (a b) (h : P.act a F.x = P.act b F.x) : a = b := by
  apply P.faithful
  funext y
  let s := M.s y
  obtain ⟨z,hz⟩ := P.surj_act (F.c s) y
  have hs : M.s z = 0 := by
    have m := P.phase (F.c s) z
    rw [hz,F.phase] at m
    exact add_left_cancel (m.symm.trans (add_zero s).symm)
  obtain ⟨l,rfl⟩ := L.trans (F.s_x.trans hs.symm)
  rw [← hz, ← P.act_mul, Subgroup.mem_center_iff.mp (F.central s) a, P.act_mul,
    P.commutes L F.x l a, h,
    ← P.act_mul b, Subgroup.mem_center_iff.mp (F.central s) b, P.act_mul, P.commutes L F.x l b]

lemma chart_inj (s) : Function.Injective (F.vertex s) :=
  fun _ _ h => Subtype.ext (F.free _ _ (P.inj_act _ h))

lemma shift (u s g) : F.vertex (u+s) g = P.act (F.c u) (F.vertex s g) := by
  rw [vertex,F.add,P.act_mul]; rfl

lemma gauge (s g h) : F.vertex s (g*h) = P.act g (F.vertex s h) := by
  rw [vertex, vertex, Subgroup.coe_mul, P.act_mul, ← P.act_mul (g : P.G) (F.c s),
    Subgroup.mem_center_iff.mp (F.central s) g, P.act_mul]

lemma continuous : Continuous (Function.uncurry F.vertex) :=
  P.continuous.comp ((F.cont.comp continuous_fst).prodMk
    ((P.continuous_act F.x).comp (continuous_subtype_val.comp continuous_snd)))

lemma lift_exists (a : D) : ∃ h, ∀ s g, F.vertex (s-time a) (g*h) = L.r (F.vertex s g) a := by
  obtain ⟨h,hh⟩ := F.chart_surj (-time a) (L.r F.x a) (by rw [L.phase,F.s_x,zero_sub])
  refine ⟨h, fun s g => ?_⟩
  rw [sub_eq_add_neg,F.shift,F.gauge,hh,P.commutes,P.commutes]
  rfl

def lift (a : D) := (F.lift_exists a).choose

lemma lift_rot (s g a) : F.vertex (s-time a) (g*F.lift a) = L.r (F.vertex s g) a :=
  (F.lift_exists a).choose_spec s g

lemma lift_mul (a b : D) : F.lift (a*b) = F.lift a * F.lift b := by
  have h := F.lift_rot 0 1 (a*b)
  rw [time_mul, ← sub_sub, ← L.mul, ← F.lift_rot, ← F.lift_rot] at h
  simpa only [one_mul] using F.chart_inj _ h

lemma lift_zero (l : kerTime D) : F.vertex 0 (F.lift l) = L.r (F.vertex 0 1) l := by
  simpa only [one_mul,time_ker,sub_zero] using F.lift_rot 0 1 l

def liftHom : D →* P.ker := MonoidHom.mk' F.lift F.lift_mul

lemma continuous_lift [AtPrime D] : Continuous F.liftHom := by
  have ce : Continuous (F.vertex 0) := F.continuous.comp (continuous_const.prodMk continuous_id)
  have c : Continuous (fun l : kerTime D => F.lift l) := by
    rw [(ce.isClosedEmbedding (F.chart_inj 0)).isEmbedding.continuous_iff]
    simp only [Function.comp_def, lift_zero]
    exact L.continuous _
  apply continuous_of_continuousAt_one
  exact (continuousOn_iff_continuous_domRestrict.mpr c).continuousAt
    (isOpen_kerTime.mem_nhds (kerTime D).one_mem)

def coordinates [AtPrime D] : Coordinates A R where
  G := P.ker
  k s t x y := M.k (F.vertex s x) (F.vertex t y)
  q := ⟨F.liftHom, F.continuous_lift⟩
  onto x := by
    obtain ⟨l,hl⟩ := L.trans ((F.vertex_phase 0 1).trans (F.vertex_phase 0 x).symm)
    exact ⟨l, F.chart_inj 0 ((F.lift_zero _).trans hl)⟩
  continuous := M.continuous.comp
    ((F.continuous.comp (continuous_fst.fst.prodMk continuous_snd.fst)).prodMk
      (F.continuous.comp (continuous_fst.snd.prodMk continuous_snd.snd)))
  rotate s t x y a b := by
    change M.k (F.vertex _ (x * F.lift a)) (F.vertex _ (y * F.lift b)) = _
    rw [F.lift_rot,F.lift_rot,L.edge]
  gauge s t x y g := by rw [F.gauge,F.gauge,P.edge]
  translate u s t x y := by rw [F.shift,F.shift,P.edge]
  sep s x y h := by
    apply F.chart_inj s
    apply M.sep ((F.vertex_phase _ _).trans (F.vertex_phase _ _).symm)
    intro z
    obtain ⟨u,hu⟩ := F.chart_surj _ z rfl
    rw [← hu]
    exact h _ _
  recovery s x y hfull he := by
    obtain ⟨g,hg,h⟩ := P.recovery (fun i => F.vertex (s i) (x i)) (fun i => F.vertex (s i) (y i))
      0 (by
        intro z c
        obtain ⟨u,hu⟩ := F.chart_surj _ z rfl
        obtain ⟨i,hi,hs,hx⟩ := hfull (M.s z) u c
        exact ⟨i,hi,by rw [hs,hx,hu]⟩)
      (fun i => by rw [zero_add,F.vertex_phase,F.vertex_phase]) he
    exact ⟨⟨g,hg⟩, fun i => F.chart_inj (s i) ((h i).trans (F.gauge _ ⟨g,hg⟩ _).symm)⟩
  possible s x :=
    (M.possible ..).mpr ⟨_, fun i => F.vertex_phase (s i) (x i), fun _ _ _ => rfl⟩

end Chart
end Atlas.Action

public theorem coordinates_of (S : SplittingResult)
    (h₁ : RotatingAtlasResult) (h₂ : ActionResult) : CoordinatesResult := by
  intro D _ _ _ _ Y _ _ _ A R hd hf hc
  have : AtPrime D := ⟨hd⟩
  obtain ⟨M,⟨L⟩⟩ := h₁ hf hc
  obtain ⟨P⟩ := h₂ hf.good M
  obtain ⟨F⟩ := P.chart L S hf.good
  exact ⟨F.coordinates⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
