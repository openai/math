module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CPoints
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CHol
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveDisks
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import OAI.NumberTheory.Transcendence.Modularity.LLC.TBridge
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.Scheme.FlatRank

/-!
# Uniformization at the cusps

Cusps, connectedness of volume fibers, q charts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization

open CategoryTheory AlgebraicGeometry Analytic

private abbrev fieldPt := Sp.pt (RingHom.id ℂ)

lemma dim (m : Lvl) : PureDim ((X m).pt ℂ) 1 := by
  intro x
  let e := Fiber.ptHomeo (X m) fieldPt
  have he : HolIsoAt e x := by
    apply HolIsoAt.ofHomeomorph
    · apply regAt_subtype.mpr
      apply (Fiber.isPullback ..).regAt_pt_iff.mpr
      constructor
      · exact regAt_id.congr (.of_forall fun z => (e.symm_apply_apply z).symm)
      · exact regAt_const.congr (.of_forall fun z => (e z).property.symm)
    · exact ((Fiber.fst _ _).regAt_pt _).comp regAt_subtype_val
  rw [he.hasDim_iff]
  simpa [rdim_X] using (Fiber.snd _ _).hasDim_an (e x)

instance (m) : CompactSpace ((X m).pt ℂ) :=
  (Fiber.ptHomeo (X m) fieldPt).symm.compactSpace

instance (m) : CManifold ((X m).pt ℂ) := (dim m).cManifold

lemma betti [Betti.AnRegular] (m) :
    Betti.BettiRegular ((X m).pt ℂ) ∧ Betti.MVFinite ((X m).pt ℂ) := by
  have : IsSFT (Fiber.snd (X m) ℂ) := .mk
  let C : SchFT ℂ := ⟨_,Fiber.snd (X m) ℂ⟩
  let e := (Fiber.ptHomeo (X m) fieldPt).symm
  exact ⟨(C.bettiRegular fieldPt).homeomorph e,(C.mvFinite fieldPt).homeomorph e⟩

lemma boundary_finite (m) : {x : (X m).pt ℂ | x.support ∉ Y m}.Finite := by
  have : Set.Finite {x : (X m).pt ℂ | (jm m).pt x = POne.inv 0} :=
    Set.finite_coe_iff.mp ((jm m).finite_pointsFiber _)
  exact this.subset (fun x hx => (POne.support_not_mem _).mp hx)

lemma dense_interior (m) : Dense {x : (X m).pt ℂ | x.support ∈ Y m} := by
  have d := (Fiber.snd (X m) ℂ).dense_anSupport_open fieldPt
    ((Y m).isOpen.preimage (Fiber.fst _ _).continuous) (dense_Y_base ℂ m)
  let e := Fiber.ptHomeo (X m) fieldPt
  refine (d.preimage e.isOpenMap).mono (fun x hx => ?_)
  show x.support ∈ Y m
  rw [← e.symm_apply_apply x]
  exact hx

open UpperHalfPlane CongruenceSubgroup MixedTate.Elliptic MCurve Filter Topology
open scoped MatrixGroups
variable {m : Lvl} {a : GLQr} {g h : GLAd}

lemma small (m : Lvl) : IsNeat (Gamma m.val) := by
  apply IsNeat.gamma _ le_rfl
  rcases m.neat with h|h <;> have := Nat.le_of_dvd m.pos h <;> omega

lemma sl_le (m : Lvl) (a : GLQr) (g : GLAd.K) :
    g.val⁻¹ * GLQr.ad a * g.val ∈ K m ↔ ∃ b ∈ Gamma m.val, GLQr.sl b = a := by
  rw [← GLQr.ad_mem_Kp]
  exact (Subgroup.mem_normalizer_iff''.mp (GLAd.Kp_normal _ g.property) _).symm

lemma neat {τ : ℍ} (e : GLQr.real a • τ = τ)
    (r : g⁻¹ * GLQr.ad a * g ∈ K m) : a = 1 := by
  obtain ⟨c,k,rfl⟩ := ad_decomp g
  obtain ⟨b,hb,he⟩ := (sl_le m (c⁻¹ * a * c) k).mp (by simpa [mul_assoc] using r)
  have eb := (small m).free (z := (GLQr.real c)⁻¹ • τ) hb (by
    rw [← real_sl,he]
    simp [mul_smul,e])
  calc
    _ = c * GLQr.sl b * c⁻¹ := by simp [he,mul_assoc]
    _ = 1 := by simp [eb]

lemma real_high (ha : a.val ∈ G2.B ℚ) :
    Tendsto (fun τ => GLQr.real a • τ) atImInfty atImInfty :=
  tendsto_smul_atImInfty (by rw [GLQr.real_entry, (G2.mem_B ..).mp ha, Rat.cast_zero])

lemma upper_decomp (g : GLAd) :
    ∃ a : GLQr, a.val ∈ G2.B ℚ ∧ ∃ k : GLAd.K, g = GLQr.ad a * k.val := by
  obtain ⟨a,ha,r⟩ := GLAd.exists_upper g
  exact ⟨a⁻¹,inv_mem ((G2.mem_B ..).mpr ha),⟨_,r⟩,by simp⟩

lemma chart_smul (a : GLQr) (τ : ℍ) : ChartAt (fun z => GLQr.real a • z) τ :=
  .of_inverse (fun z => GLQr.real (a⁻¹) • z)
    (regAt_smul_GL (GLQr.real_pos _) _) (regAt_smul_GL (GLQr.real_pos _) _)
    (.of_forall fun z => by simp) (.of_forall fun z => by simp)

/-! ## Components and charts -/

instance (m) : LocallyPathConnectedSpace ((X m).pt ℂ) := CManifold.lpc _

variable [Model]

lemma phase_clopen (m) (u) : IsClopen {x | phase m x = u} :=
  (isClopen_discrete {u}).preimage (continuous_phase m)

lemma closure_point (m g) :
    closure (Set.range (point m g)) = {x | phase m x = angle m g} := by
  have h := phase_clopen m (angle m g)
  refine le_antisymm (closure_minimal (Set.range_subset_iff.mpr (phase_point m g)) h.isClosed) ?_
  intro x hx
  have e := h.isOpen.inter_closure ⟨hx,dense_interior m x⟩
  exact closure_mono (fun y h => (range_point g y).mpr ⟨h.2,h.1⟩) e

lemma phase_fiber (m u) : IsPathConnected {x | phase m x = u} := by
  apply (phase_clopen ..).isOpen.isConnected_iff_isPathConnected.mp
  obtain ⟨g,rfl⟩ := angle_surjective m u
  rw [← closure_point]
  exact (isConnected_range (continuous_point ..)).closure

lemma connected (m : Lvl) (e : (Sp (Cyclo m)).pt ℂ) :
    ConnectedSpace (Limits.pullback (volume m) e.hom : Scheme) := by
  apply ((volume m).connected_an_fiber e).mp
  change ConnectedSpace {x | (volume m).pt x = e}
  have eq : {x | (volume m).pt x = e} = {x | phase m x = phaseIndex m (Vol.ofPt e)} :=
    Set.ext fun _ => ((phaseIndex m).injective.comp Vol.ofPt_injective).eq_iff.symm
  rw [eq, ← isConnected_iff_connectedSpace]
  exact (phase_fiber ..).isConnected

lemma boundary {x} (hx : x ∈ closure (Set.range (point m g)))
    (he : x ∉ Set.range (point m g)) : x.support ∉ Y m := by
  rw [closure_point] at hx
  exact fun h => he ((range_point ..).mpr ⟨h,hx⟩)

lemma fibers (m : Lvl) (g : GLAd.K) : Fibers (Gamma m.val) (point m g.val) :=
  fun _ _ => point_eq.trans (Rel.int_self g)

lemma uniform (m : Lvl) (g : GLAd.K) : Uniform (Gamma m.val) (point m g.val) where
  small := small m
  dim := dim m
  fibers := fibers m g
  chart z := (fibers m g).chart (small m) z (hol_point ..) (dim m _)
  finite := (boundary_finite m).subset (fun _ h => boundary h.1 h.2)

lemma chart (m g τ) : HolIsoAt (point m g) τ := by
  obtain ⟨a,k,rfl⟩ := ad_decomp g
  have h : ChartAt (point m (GLQr.ad a * k.val)) τ :=
    (((uniform m k).chart _).comp (chart_smul a⁻¹ τ)).congr
      (.of_forall fun z => (point_reduce ..).symm)
  obtain ⟨e,he,r⟩ := h
  rw [← r]
  exact e.holIsoAt he

/-! ## Cusps -/

lemma exists_limit (m g) : ∃ x : (X m).pt ℂ, x.support ∉ Y m ∧
    Tendsto (point m g) atImInfty (𝓝 x) := by
  obtain ⟨a,ha,k,rfl⟩ := upper_decomp g
  obtain ⟨x,hx,h⟩ := (uniform m k).limit 1
  simp only [one_smul] at h
  have hc : x ∈ closure (Set.range (point m k.val)) :=
    isClosed_closure.mem_of_tendsto h (.of_forall fun z => subset_closure (Set.mem_range_self z))
  exact ⟨x,boundary hc hx,(h.comp (real_high (a := a⁻¹) (inv_mem ha))).congr
    (fun z => (point_reduce ..).symm)⟩

def cusp (m : Lvl) (g : GLAd) : (X m).pt ℂ := (exists_limit m g).choose

lemma outside (m g) : (cusp m g).support ∉ Y m :=
  (exists_limit ..).choose_spec.1

lemma limit (m g) : Tendsto (point m g) atImInfty (𝓝 (cusp m g)) :=
  (exists_limit ..).choose_spec.2

lemma point_ne_cusp (m g τ h) : point m g τ ≠ cusp m h :=
  fun e => outside m h (e ▸ point_interior m g τ)

lemma cusp_ad (m g) (ha : a.val ∈ G2.B ℚ) :
    cusp m (GLQr.ad a * g) = cusp m g :=
  tendsto_nhds_unique ((limit m _).comp (real_high ha))
    ((limit m g).congr fun _ => (point_ad ..).symm)

lemma cusp_right (g) {k} (hk : k ∈ K m) : cusp m (g*k) = cusp m g :=
  tendsto_nhds_unique (limit ..) ((limit ..).congr fun _ => (point_right _ _ hk).symm)

lemma cusp_sl (m : Lvl) (g : GLAd.K) (a : SL(2,ℤ)) :
    cusp m ((GLQr.adSl a)⁻¹ * g).val = (uniform m g).disk a 0 :=
  tendsto_nhds_unique (limit ..) (((uniform m g).tendsto_disk_zero a).congr fun _ => by
    rw [← real_sl, Subgroup.coe_mul,Subgroup.coe_inv,GLQr.val_adSl,
      ← map_inv, point_reduce, inv_inv])

def disk (m : Lvl) (g : GLAd.K) : ℂ → (X m).pt ℂ :=
  (uniform m g).disk 1

lemma disk_zero (m g) : disk m g 0 = cusp m g.val := by
  simpa [disk] using (cusp_sl m g 1).symm

lemma disk_q (m g τ) : disk m g (q m τ) = point m g.val τ := by
  simpa [width_Gamma,disk] using (uniform m g).disk_q 1 τ

lemma disk_chart (m g) : HolIsoAt (disk m g) 0 := by
  obtain ⟨e,he,h⟩ := (uniform m g).chart_disk 1
  rw [disk, ← h]
  exact e.holIsoAt he

lemma cusp_surj {x : (X m).pt ℂ} (hx : x.support ∉ Y m) :
    ∃ g : GLAd.K, cusp m g.val = x := by
  obtain ⟨k,hk⟩ := angle_surjective_K m (phase m x)
  have h : x ∈ closure (Set.range (point m k.val)) \ Set.range (point m k.val) :=
    ⟨by rw [closure_point]; exact hk.symm,
     fun e => hx ((range_point ..).mp e).1⟩
  rw [(uniform m k).cusps] at h
  obtain ⟨a,rfl⟩ := h
  exact ⟨_, cusp_sl ..⟩

omit [Model] in
lemma high : ∀ᶠ τ : ℍ in atImInfty, 1 < τ.im :=
  (atImInfty_mem _).mpr ⟨2,fun _ h => lt_of_lt_of_le (by norm_num) h⟩

lemma cusp_nhds (m) (g : GLAd.K) :
    ∀ᶠ x in 𝓝 (cusp m g.val), x = cusp m g.val ∨ ∃ τ : ℍ, 1 < τ.im ∧ point m g.val τ = x := by
  rw [← disk_zero, ← (disk_chart ..).map_nhds_eq, eventually_map]
  have h : ∀ᶠ z in 𝓝[≠] 0, ∃ τ : ℍ, 1 < τ.im ∧ point m g.val τ = disk m g z := by
    rw [← map_q (n := m.val),eventually_map]
    exact high.mono fun τ hτ => ⟨τ,hτ,(disk_q ..).symm⟩
  filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz
  obtain rfl|e := eq_or_ne z 0
  · exact .inl rfl
  · exact .inr (hz e)

lemma of_cusp_eq_int (g h : GLAd.K) (e : cusp m g.val = cusp m h.val) :
    ∃ a : GLQr, a.val ∈ G2.B ℚ ∧ ∃ k ∈ K m, h.val = GLQr.ad a * g.val * k := by
  obtain ⟨τ,hτ,r⟩ := (high.and ((e ▸ limit m g.val).eventually (cusp_nhds m h))).exists
  obtain ⟨σ,hσ,f⟩ := r.resolve_left (point_ne_cusp _ _ _ _)
  obtain ⟨a,rfl,s⟩ := point_eq.mp f.symm
  obtain ⟨b,rfl⟩ := Rel.toSl g h s
  rw [real_sl] at hσ
  refine ⟨_,(G2.mem_B ..).mpr ?_, s⟩
  rw [GLQr.sl_entry, Int.cast_eq_zero]
  exact not_ne_iff.mp fun ne => hσ.not_ge
    ((im_le_inv τ b ne).trans (div_le_one_of_le₀ hτ.le τ.im_pos.le))

lemma cusp_eq :
    cusp m g = cusp m h ↔
      ∃ a : GLQr, a.val 1 0 = 0 ∧ ∃ k ∈ K m, h = GLQr.ad a * g * k := by
  constructor
  · obtain ⟨a,ha,g,rfl⟩ := upper_decomp g
    obtain ⟨b,hb,h,rfl⟩ := upper_decomp h
    rw [cusp_ad m _ ha,cusp_ad m _ hb]
    intro e
    obtain ⟨c,hc,k,hk,f⟩ := of_cusp_eq_int g h e
    exact ⟨b*c*a⁻¹,(G2.mem_B ..).mp (mul_mem (mul_mem hb hc) (inv_mem ha)),
      k,hk, by simp [f,mul_assoc]⟩
  · rintro ⟨a,ha,k,hk,rfl⟩
    rw [cusp_right _ hk,cusp_ad _ _ ((G2.mem_B ..).mpr ha)]

def bare [Betti.AnRegular] : BareHol where
  X m := (X m).pt ℂ
  dim := dim
  regular m := (betti m).1
  finite m := (betti m).2
  point := point
  cusp := cusp
  vol := phase
  point_eq := point_eq
  cusp_eq := cusp_eq
  point_ne_cusp := point_ne_cusp
  cover {m} x := by
    by_cases h : x.support ∈ Y m
    · obtain ⟨g,z,e⟩ := point_surj h
      exact .inl ⟨_,z,e⟩
    · obtain ⟨g,e⟩ := cusp_surj h
      exact .inr ⟨_,e⟩
  neat := neat
  chart := chart
  finite_cusp m := (boundary_finite m).subset (Set.range_subset_iff.mpr (outside m))
  limit := limit
  continuous_vol := continuous_phase
  vol_point := phase_point
  fiber := phase_fiber

end OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization
