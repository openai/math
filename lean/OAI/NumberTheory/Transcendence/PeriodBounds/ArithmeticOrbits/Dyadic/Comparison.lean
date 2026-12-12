module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.MarkedComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.TwoOrbits
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Separation
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.PacketComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.PositiveFormulas
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.ActionPullback
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.TableCertificate
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.UltraproductFlags
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Comparison back from packets on a sheet

For §§6–7 of *Arithmetic estimates*. In particular one can specify
an origin *in one packet*. The jumps for comparison then actually
move the marked finite datum from the corresponding reference.
Compare also the origin-over-the-inclusion variant Ticket, Dispatch.

Credits as project, including adaptations.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
open MarkedSystems ReturnBounds Filter SchwarzBounds HodgeBounds Matrix _root_.Topology OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
attribute [local instance] binary

namespace InsertionMatch

variable {H : Hall}

section Packets
variable {s : Slip H} {M : Dart s.Z} {C : EtaleActionCover M} {c : Catch s.Z C.T}
  {J ι : Type} {tag : J → M.I}
  (p : Packets s C c tag)

-- Marks over the component
def berth (j : J) (w : p.P j) : s.Z.Mark := s.port.mark (p.z j w)

-- Coordinates of the marked return
def route (j : J) (w : p.P j) : c.D →+* ℂ :=
  w.val.comp (IntermediateField.inclusion p.le).toRingHom

theorem lands (j : J) (w : p.P j) :
    (route p j w).comp c.point = (C.fiber (berth p j w) (tag j)).toRingHom :=
  p.arrives j w

theorem coordinates (j : J) (w : p.P j) (a : s.Z.A) :
    s.Z.loc (berth p j w) a = route p j w (c.point (algebraMap s.Z.A C.T a)) := by
  rw [← RingHom.comp_apply, lands]; exact (Sol.commutes ..).symm

theorem select (d : Dispatch) [Finite J]
    (base : J) (pick : ι → J) :
    ∃ b : MarkedOrbitBranch s.Z ι,
      (∀ k, pick k = base → b.HomeAt k) ∧
      (∃ i, b.leaf.δ = p.mass i) ∧
      (∀ {τ : Type} [Fintype τ] (g : τ → s.Z.A),
        Arith.affineHeight (b.pt ∘ g) = c.ht g) ∧
      ∀ (i : ι) (u : Pick b.leaf i),
        (∃ w, b.plays u = berth p (pick i) w) ∧
        M.act (b.jump u) (tag base) = tag (pick i) := by
  have : Nonempty J := ⟨base⟩
  obtain ⟨i, hi⟩ := Finite.exists_min p.mass
  let t : p.P base := (p.nonempty base).to_subtype.some
  let f := t.val.toRatAlgHom
  let F := f.fieldRange
  let e : p.E ≃ₐ[ℚ] F := f.equivFieldRange
  have ht (a : c.D) : route p base t a = (e (IntermediateField.inclusion p.le a) : ℂ) :=
    rfl
  let origin := berth p base t
  have rf : ∀ a, s.Z.loc origin a ∈ F := by
    intro a; rw [coordinates, ht]; exact Subtype.property _
  let : FiniteDimensional ℚ F :=
    FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  let loc (σ : F →+* ℂ) := σ.comp e.toAlgHom.toRingHom
  have hloc : Function.Bijective loc := by
    apply Function.bijective_iff_has_inverse.mpr
    refine ⟨fun u => u.comp e.symm.toAlgHom.toRingHom, ?_, ?_⟩
    · exact fun _ => RingHom.ext fun x => congrArg _ (e.apply_symm_apply x)
    · exact fun _ => RingHom.ext fun x => congrArg _ (e.symm_apply_apply x)
  let L : Leaf ι := {
    D := F
    P := fun j => loc ⁻¹' p.P (pick j)
    δ := p.mass i
    pos := by
      unfold Packets.mass embMass
      -- as HodgeBounds.Patch
      have : Finite (p.E →+* ℂ) :=
        Finite.of_injective RingHom.toRatAlgHom fun _ _ h => congrArg AlgHom.toRingHom h
      have rank : 0 < Module.finrank ℚ p.E := Module.finrank_pos
      have := (p.nonempty i).ncard_pos
      positivity
    mass j := by
      refine (hi (pick j)).trans_eq ?_
      rw [Packets.mass, embMass,
        Set.ncard_preimage_of_injective_subset_range hloc.injective
          (fun a _ => hloc.surjective a), e.toLinearEquiv.finrank_eq]
  }
  let w (i : ι) (j : L.P i) : p.P (pick i) := ⟨loc j.val, j.property⟩
  let y (i : ι) (j : L.P i) : s.Z.Mark := berth p (pick i) (w i j)
  have moves (i : ι) (u : Pick L i) :
      ∃ h : ∀ a, u.aut (s.Z.loc origin a) = s.Z.loc (y i u.site) a,
        M.act (s.Z.moor origin _ (s.Z.via u.aut.toRingHom h)) (tag base) = tag (pick i) := by
    refine d.specified C c (route p base t) (route p _ (w i u.site)) _ _ _ _
      (lands ..) (lands ..) u.aut.toRingHom ?_
    ext a
    rw [RingHom.comp_apply, ht]
    rfl
  have constAt (v : s.Z.Mark) (a : s.Z.E) :
      s.Z.loc v (algebraMap s.Z.E s.Z.A a) = a := (s.Z.loc v).commutes _
  let b : MarkedOrbitBranch s.Z ι := {
    leaf := L
    pt := s.Z.loc origin
    le := fun a ha => by simpa [constAt] using rf (algebraMap s.Z.E s.Z.A ⟨a,ha⟩)
    mem := rf
    fixes i σ h a := by
      obtain ⟨h',-⟩ := moves i ⟨σ,h⟩
      simpa only [constAt] using h' (algebraMap s.Z.E s.Z.A a)
    x := origin
    y := y
    loc_x := rfl
    loc_y i u := Sol.ext fun a => by
      obtain ⟨h,-⟩ := moves i u
      exact (h a).symm
  }
  refine ⟨b, ?_, ⟨i,rfl⟩, ?_, ?_⟩
  · intro k eq
    subst base
    exact ⟨⟨RingEquiv.refl ℂ,t.property⟩,rfl,rfl⟩
  · intro τ _ g
    let x := fun i => c.point (algebraMap s.Z.A C.T (g i))
    have : b.pt ∘ g = route p base t ∘ x := funext fun _ => coordinates ..
    rw [this, Function.comp_def, Arith.affineHeight_map]
    exact (Arith.affineHeight_map c.D.val x).symm
  · intro i u
    exact ⟨⟨_,show _ = berth p _ (w i u.site) from rfl⟩,(moves i u).choose_spec⟩

end Packets

theorem roped (d : Dispatch) : Roped where
  twig {J K _ H s M C c tag} p j₀ a := by
    obtain ⟨b, home, mass, height, action⟩ := select p d j₀ a
    have atHome k (h : a k = j₀) : (b.pass s.pass).HomeAt k := by
      obtain ⟨p,e,f⟩ := home _ h
      exact ⟨p,e,congrArg s.pass.lift f⟩
    refine ⟨b.pass s.pass, atHome, mass, fun g => height (s.pass.ψ ∘ g), fun k u => ?_⟩
    obtain ⟨⟨w,e⟩,h⟩ := action k u
    refine ⟨w, b.jump u, congrArg s.pass.lift e, h, ?_⟩
    change (b.pass s.pass).jump u = pullAnchor s.pass (b.jump u)
    rw [MarkedOrbitBranch.jump, MarkedOrbitBranch.jump, pullAnchor_moor, Pass.sendLift]
    erw [s.pass.send_via]
    rfl

section Ink

variable {Z : Hall} {I : Type} [Fintype I] [DecidableEq I]

-- A finite datum: cf. Dart.orbit and Badge on one hand, here the
-- colors already form one orbit; we push the action to the colors.

theorem exists_colorAction (φ : Z.Anchor →* GL I ℤ_[2]) (hc : Continuous φ)
    (x : Ink φ.range) :
    ∃ (M : Dart Z) (tag : φ.range → M.I),
      Nat.card M.I = x.count ∧
      ∀ a p, M.act p (tag 1) = tag a → x.has a (φ p) := by
  let T := Set.range x.color
  have : Finite T := x.finite.to_subtype
  let paint : φ.range → T := Set.rangeFactorization _
  have sur : Function.Surjective paint := Set.rangeFactorization_surjective
  choose r hr using (show Function.Surjective paint from sur)
  let : SMul φ.range T := ⟨fun a y => paint (a * r y)⟩
  have sp (a b : φ.range) : paint (a • b) = a • paint b :=
    Subtype.ext (x.shift b (r (paint b)) a (congrArg Subtype.val (hr (paint b)).symm))
  let : MulAction φ.range T := sur.mulAction paint sp
  let act := (MulAction.toPermHom φ.range T).comp φ.rangeRestrict
  have step p a : act p (paint a) = paint (φ.rangeRestrict p * a) := (sp _ _).symm
  refine ⟨{
    I := T
    nonempty := ⟨paint 1⟩
    act := act
    local_act := ?_
    transitive := ?_
  }, paint, rfl, ?_⟩
  · -- cf local_family in Badge
    rw [IsLocallyConstant.iff_eventually_eq]
    have each (i : T) : IsLocallyConstant fun p => (act p i).val := by
      obtain ⟨a,rfl⟩ := sur i
      simp_rw [step]
      refine x.locallyConstant.comp_continuous (f := fun p => φ.rangeRestrict p * a) ?_
      exact (hc.subtype_mk _).mul continuous_const
    intro p
    filter_upwards [eventually_all.mpr fun i =>
      (IsLocallyConstant.iff_eventually_eq _).mp (each i) p] with q e
    exact Equiv.ext fun i => Subtype.ext (e i)
  · intro i j
    obtain ⟨a,rfl⟩ := sur i
    obtain ⟨b,rfl⟩ := sur j
    obtain ⟨p,e⟩ := φ.rangeRestrict_surjective (b / a)
    exact ⟨p, by rw [step, e, div_mul_cancel]⟩
  · intro a p h
    change act p (paint 1) = paint a at h
    rw [step,mul_one] at h
    exact ⟨(φ.rangeRestrict p).property, congrArg Subtype.val h⟩

end Ink

section Cost

variable {p : ℕ}

theorem logs_aux {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℝ in atTop, ‖Real.log r‖ ≤ r ^ ε := by
  filter_upwards [(isLittleO_log_rpow_atTop hε).bound one_pos, eventually_gt_atTop 0]
    with r hr hr'
  simpa [abs_of_pos (Real.rpow_pos_of_pos hr' ε)] using hr

theorem exists_growing_majorant (p : ℕ) {k : ℕ → ℝ} [Grows atTop k] {L : ℕ → ℝ} (q : Quiet atTop k L) :
    ∃ F, Tendsto F atTop atTop ∧ Quiet atTop k F ∧ ∀ n, (2 * L n)^p ≤ F n := by
  have l : Quiet atTop k (Real.log ∘ k) := by
    intro ε hε
    exact Grows.grows.eventually (logs_aux hε)
  have s := ((Quiet.const (2:ℝ)).mul q).pow p
  exact ⟨_, tendsto_atTop_mono (fun n => le_max_left ..)
    (Real.tendsto_log_atTop.comp Grows.grows), l.max s, fun _ => le_max_right ..⟩

theorem root (hp : 0 < p) {x r : ℝ} (hr : 0 ≤ r) (hx : x ^ p ≤ r) :
    x ≤ r ^ (p : ℝ)⁻¹ := by
  refine le_of_pow_le_pow_left₀ (n := p) (by positivity) (by positivity) ?_
  rwa [←Real.rpow_mul_natCast hr, inv_mul_cancel₀ (by positivity), Real.rpow_one]

-- ε=1/p for each of height, degree and the loss in coarse mass.
-- A fourth ε will cover the overhead.
theorem cost_of_power_bounds {r L h δ : ℝ} {d : ℕ} (coarse : CoarseCost L d h δ)
    (hδ : 0 < δ) (hp : 0 < p) (hr : 0 < r)
    (hl : (2 * L)^p ≤ r) (hd : (d:ℝ)^p ≤ r)
    (hg : Real.log r ≤ r ^ (p : ℝ)⁻¹) :
    1 + h + Real.log r ≤ δ * r ^ (3 * (p : ℝ)⁻¹) := by
  have el := root hp hr.le hl
  set ε := (p : ℝ)⁻¹
  have ha : 1 + h + Real.log r ≤ 2 * r ^ ε := by
    linarith [coarse.1, Real.rpow_pos_of_pos hr ε]
  rw [← div_le_iff₀' hδ]
  calc
    _ ≤ 2 * r ^ ε * (1 / δ) := by rw [← mul_div_assoc,mul_one]; gcongr
    _ ≤ 2 * r ^ ε * (d * L) := by gcongr; exact coarse.2
    _ = r ^ ε * (d * (2 * L)) := by ring
    _ ≤ r ^ ε * (r ^ ε * r ^ ε) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (mul_le_mul_of_nonneg_left el (by positivity)).trans
        (mul_le_mul_of_nonneg_right (root hp hr.le hd) (by positivity))
    _ = _ := by rw [← Real.rpow_add hr, ← Real.rpow_add hr]; ring_nf

lemma overhead {α : ℝ} (hp : 0 < p) (ok : 4 * (p : ℝ)⁻¹ ≤ α) (D : ℝ) (one : 1 ≤ D) :
    ∀ᶠ r : ℝ in atTop, Real.log r ≤ r ^ (p : ℝ)⁻¹ ∧
      ∀ δ x : ℝ, 0 < δ → x ≤ δ * r ^ (3 * (p : ℝ)⁻¹) →
        x ≤ δ * r ^ α ∧ D * x ≤ δ * r ^ α := by
  have h : 0 < (p : ℝ)⁻¹ := by positivity
  filter_upwards [logs_aux h, (tendsto_rpow_atTop h).eventually (eventually_ge_atTop D),
    eventually_ge_atTop 1] with r hr hd r1
  have r0 : 0 < r := zero_lt_one.trans_le r1
  refine ⟨(le_abs_self _).trans hr, fun δ x hδ hx => ⟨hx.trans ?_,?_⟩⟩
  · gcongr
    linarith
  · calc
      D * x ≤ D * (δ * r ^ (3 * (p : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left hx (zero_le_one.trans one)
      _ ≤ r ^ (p : ℝ)⁻¹ * (δ * r ^ (3 * (p : ℝ)⁻¹)) := by gcongr
      _ ≤ _ := by
        rw [mul_left_comm, ← Real.rpow_add r0]
        gcongr
        linarith

end Cost

section Draw
open LimitStates

variable {I τ : Type} [DecidableEq I] [Fintype I] [Fintype τ]
variable (Y : Screen H I)

abbrev arch (s : Slip H) := (pullbackRepHom s.pass Y.ρ).range

lemma fieldImage_eq_arithmetic (s : Slip H) : onField (arch Y s) = arithmetic Y.ρ s.pass := by
  rw [arithmetic_eq, reachHom, MonoidHom.range_comp]; rfl

structure Loaded (ε : ℝ) (s : Slip H) (v : τ → H.A) (r : ℝ)
    (x : Ink (arch Y s)) (want : Bool → arch Y s) (b : MarkedOrbitBranch H Bool) : Prop where
  home : b.HomeAt false
  lands : ∀ i (p : Pick b.leaf i), b.plays p ∈ s.mark '' s.port.disk
  mark : ∀ i (p : Pick b.leaf i), x.has (want i) (Y.ρ (b.jump p))
  price : 1 + Arith.affineHeight (fun j => b.pt (v j)) + Real.log r ≤
    b.leaf.δ * r ^ (3 * ε)

variable (d : Dispatch) (supply : PacketSupply) (back : Roped)
include d supply back

lemma exists_colorPacket (cont : Continuous Y.ρ)
    (s : Slip H) (v : τ → H.A) (x : Ink (arch Y s))
    (want : Bool → arch Y s) {p : ℕ} (hp : 0 < p) (init : want false = 1)
    {r L : ℝ} (hr : 0 < r) (hl : (2 * L)^p ≤ r)
    (hg : Real.log r ≤ r ^ (p : ℝ)⁻¹)
    (few : (x.count : ℝ)^p ≤ r)
    (offer : s.port.Offers s.pass v (CoarseCost L)) :
    ∃ b, Loaded Y (p : ℝ)⁻¹ s v r x want b := by
  obtain ⟨M,tag,card,action⟩ :=
    exists_colorAction (pullbackRepHom s.pass Y.ρ) (cont.comp (continuous_pullAnchor s.pass)) x
  obtain ⟨C⟩ := d.exists_etaleActionCover M
  have := (d.slopes C).domain
  obtain ⟨c,ret,cheap⟩ := offer C.T
  rw [(d.slopes C).degree, card] at cheap
  obtain ⟨mass,nets⟩ := supply.all s C c (tag ∘ want) ret
  obtain ⟨w,-,full⟩ := nets _ le_rfl
  obtain ⟨b,home,⟨i,δ⟩,ht,jump⟩ := back.twig w false id
  refine ⟨b, home _ rfl, ?_, ?_, ?_⟩
  · intro j p
    obtain ⟨u,t,e,-⟩ := jump j p
    exact e.symm ▸ ⟨_, Subtype.property (w.z _ u), rfl⟩
  · intro j p
    obtain ⟨u,t,-,a,e⟩ := jump j p
    rw [e]; exact action _ t (by rwa [←init])
  · rw [δ,ht]
    exact (cost_of_power_bounds cheap c.pos hp hr hl few hg).trans
      (mul_le_mul_of_nonneg_right (mass w full i) (by positivity))

open FlagInterpolation

lemma exists_dyadicLadder (s : ℕ → Slip H) (close : Closing s) (v : τ → H.A)
    (generate : Algebra.adjoin H.E (Set.range v) = ⊤)
    (L : ℕ → ℝ)
    (offer : ∀ᶠ n in atTop, (s n).port.Offers (s n).pass v (CoarseCost (L n)))
    {outer : ℕ → ℝ} [Grows atTop outer] (quiet : Quiet atTop outer L)
    [Arena.Facts] (h : TwoSidedComparisonData Y) :
    ∃ F, Tendsto F atTop atTop ∧ Quiet atTop outer F ∧
      ∃ p N, Ladder p (fun n => arch Y (s n)) F N := by
  have wt : ∀ᶠ N in atTop, InScale N Y.wt :=
    eventually_all.mpr fun i => (eventually_ge_atTop (Y.wt i).natAbs).mono fun _ _ => by omega
  obtain ⟨N,⟨α,lo,hi,win,η,c⟩,fits,w⟩ := (h.compares.and_eventually (h.fits.and wt)).exists
  obtain ⟨p,bigp⟩ := exists_nat_gt (4 / α)
  have hp : 0 < p := by exact_mod_cast (div_pos (by norm_num) win.pos).trans bigp
  have ok : 4 * (p : ℝ)⁻¹ ≤ α := by
    rw [← div_eq_mul_inv,div_le_iff₀' (by positivity), ← div_le_iff₀ win.pos]
    exact bigp.le
  obtain ⟨F,grow,slow,large⟩ := exists_growing_majorant p quiet
  obtain ⟨U,hU,r,D,hD,u,hu,compared⟩ := c v generate
  obtain ⟨R,big⟩ := eventually_atTop.mp ((overhead hp ok D hD).and (eventually_gt_atTop r))
  -- Promise data for every subsequence still sufficiently far out.
  refine ⟨F,grow,slow,p,N,u,hu,_,
    (close U hU).and (offer.and (grow.eventually (eventually_ge_atTop R))),
    fun j hj runs => ?_⟩
  constructor
  rintro S k hd ⟨mono,eq⟩ two high x target few q pan fin hq
  let want n (i : Bool) := if i then target n else 1
  have reach n := big _ ((runs n).2.2.trans (high n))
  choose b good using fun n =>
    exists_colorPacket Y d supply back h.continuous (s (j n)) v (x n) (want n) hp rfl
      (lt_of_lt_of_le (by norm_num) (two n)) ((large (j n)).trans (high n))
      (reach n).1.1 (few n) (runs n).2.1
  have cluster : MarkedOrbitBranch.Clusters atTop b := fun V hV =>
    (hj.tendsto_atTop.eventually (close V hV)).mono fun n t _ p =>
      Set.mapsTo_iff_image_subset.mp t ((good n).lands _ p)
  have paid n := (reach n).1.2 _ _ (b n).leaf.pos (good n).price
  have sch : Scheduled (u k.height) v α U r S k b :=
    ⟨eq,hd,mono,(fun n => (reach n).2),cluster,
      (fun n _ p => Set.mapsTo_iff_image_subset.mp (runs n).1 ((good n).lands _ p)),
      (fun n => ⟨_, (good n).home⟩),fun n => (paid n).1⟩
  obtain ⟨a,z⟩ := compared sch (fun n => (paid n).2) (fun _ : Unit => q) pan fin (fun _ => hq)
  let score (i : Bool) := Y.score S b (a.pick i)
  have claim (i : Bool) : Shade N _ x (fun n => want n i) (score i) := by
    let loc n := (b n).plays (a.pick i n)
    have ht : Tendsto loc S.U (𝓝 H.zero) := fun V hV =>
      ((cluster V hV).filter_mono (by rw [eq]; exact hu _)).mono fun n t => t (a.pick i n)
    have eff := ht.eventually h.effective
    exact {
      wt := w
      fits := fuse_fits ((ht.eventually fits).mono fun _ t => t.1)
      pure := fuse_congr (eff.mono fun _ t => t.2)
      effective := by
        change fuse S.U (Y.F ∘ loc) 0 = _
        rw [fuse, ← fuseSpace_top, fuseSpace_eq]
        exact eff.mono fun _ t => t.1
      ink := .of_forall fun n => (good n).mark i (a.pick i n)
    }
  exact ⟨a.tint false,a.tint true,score false,score true,
    claim false,claim true,z.agree () false true⟩

end Draw
end InsertionMatch

open InsertionMatch

public theorem Roped.of_prerequisites : Dispatch → Roped := roped
public theorem PacketReindexing.of_prerequisites : Dispatch → PacketReindexing :=
  fun d => ⟨fun p j a => by
    obtain ⟨b,-,h⟩ := (roped d).twig p j a
    exact ⟨b,h⟩⟩

public theorem TwoSidedOrbitBound.of_prerequisites :
    Dispatch → PacketSupply → Roped → ThinDyadicGapBound → TwoSidedOrbitBound := by
  intro d supply back task _ H I _ _ Y h s k drift
  obtain ⟨τ,_,v,gen,L,q,offer⟩ := drift.coarse
  have : Grows atTop k := ⟨drift.growth⟩
  obtain ⟨F,grow,quiet,p,N,track⟩ := exists_dyadicLadder Y d supply back s drift.closing v gen L offer q h
  have htable := task.comb _ k drift.growth F grow quiet p N track
  simp_rw [fieldImage_eq_arithmetic] at htable
  exact {
    integral := fun _ => integral_arithmetic _ _
    cert := htable.cert drift.growth (.of_forall fun _ => integral_arithmetic _ _)
    linked := fun _ int link =>
      (htable.linked drift.growth link).cert drift.growth (.of_forall int)
  }

public theorem FullOrbitBound.of_prerequisites :
    Dispatch → PacketSupply → Roped → ThinDyadicGapBound → FullOrbitBound := by
  intro d supply back task _ _ _ _ _ Y h
  exact TwoSidedOrbitBound.of_prerequisites d supply back task Y (h.toTwoSidedComparison DoubleTestCriterion.of_prerequisites)

public theorem WeakOrbitBound.of_prerequisites : LevelReduction → FullOrbitBound → WeakOrbitBound := by
  intro m applyFull _ _ _ _ _ Y h
  exact applyFull Y (h.toFullComparison m)

public theorem Orbit.of_prerequisites : WeakOrbitBound → Orbit := by
  intro applyLow _ _ _ _ _ Y h
  obtain ⟨η,comp⟩ := h.compares
  exact applyLow Y {
    continuous := h.continuous
    fits := h.fits
    effective := h.effective
    compares := ⟨_,Nat.hyperfilter_le_atTop,η,Compares.weak comp _ _⟩
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits
