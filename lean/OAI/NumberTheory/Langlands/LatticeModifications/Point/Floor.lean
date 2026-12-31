module

public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Glide
public import OAI.NumberTheory.Langlands.LatticeModifications.Agency
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.NegativeAPI
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoBasic
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.DayRadio
import OAI.NumberTheory.Langlands.LatticeModifications.RatesSnow

/-!
# The rink

Far layer construction before seeing actual centers or years.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open MGL Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}


open Real in
lemma rawCap_top : Tendsto Rates.rawCap (comap Micro.M atTop) atTop :=
  tendsto_exp_atTop.comp (tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_comap))

namespace Antenna

open FieldSetup
open scoped Pointwise

variable [GenericKit.{0}] [VelocityKit.{0}]
    (a : Antenna S B b f t)
    (A : a.Airspace)

abbrev mask := (a.s.blot.mask : Set (Offset S.n F))

structure Shelter (K : Set (Offset S.n F)) : Prop where
  compact_closure : IsCompact (closure K)
  roomy : ∃ V ∈ 𝓝 (1 : Offset S.n F), V * a.mask * V ⊆ K

def lossFloor := max 4 (8*(a.s.u+1)/(A.θ/Real.exp 1))

lemma glide_often [HaveTrajectory] [FeedbackKit] [AgencyAPI]
    (ha : a.Backed) {K} (hK : a.Shelter K) (h : a.s.Wears D) (n₀ : ℕ) :
    ∃ n ≥ n₀, ∀ᶠ i in a.s.U.f, ∀ c, a.On i c →
      ∀ {client} {s : Skater S f D (a.s.m D i)} {L},
      s.Sound client t K L →
      s.proj.hire.RawFits s.proj.g → a.lossFloor A ≤ s.rink.loss → 0 < s.rink.r →
      a.Glide h c client s A K n L := by
  obtain ⟨n,reach⟩ := a.reach hK.compact_closure
  refine ⟨max n n₀,le_max_right _ _,?_⟩
  obtain ⟨V,hV,room⟩ := hK.roomy
  have waves := a.sound_cond ha h (max n n₀)
  obtain ⟨F,e,hf,has⟩ := ha
  have cap := rawCap_top.comp (a.late h)
  have inv : Tendsto (fun i => (a.drift i)⁻¹) a.s.U.f (𝓝 1) := by simpa using a.still.inv
  filter_upwards [reach h,a.small_offsets h hV,waves,A.often,inv hV,
    (a.late h).eventually (hf.priceLaw.raw S.chassis),
    cap.eventually (eventually_ge_atTop 1), cap.eventually (eventually_ge_atTop a.s.u),
    cap.eventually (eventually_ge_atTop (1/a.s.u))]
    with i r offsets waves col drift week large hi lo c on client s L sound fits loss pos
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp loss
  refine ⟨?_,sound,col b a.hub,?_,l₁,?_,pos⟩
  · refine ⟨?_,on,fun x hx => (waves x hx).2,(hf.consistent (has i)).choir,
      ⟨F,has i,?_⟩,large,hi,(one_div_le (one_pos.trans_le large) a.s.pos).mpr lo⟩
    · exact ⟨fun d hd x hx => (r.crowd d hd x hx).mono (le_max_left _ _),
        fun c hc g hg => (r.lamp c hc g (subset_closure hg)).mono (le_max_left _ _)⟩
    · have hlisten : (s.raw F.tuner).Listens F (a.s.m D i) s.cap _ s.proj.g := week.listens fits
      rw [e] at hlisten
      exact @hlisten
  · intro d x g hx
    have hbadge : client.badge ∈ D.hull := Finset.mem_union_right _ client.pin.property
    rw [residual,← mul_assoc]
    exact room (Set.mul_mem_mul (Set.mul_mem_mul drift hx.mem)
      (offsets (r.crowd d hx.pos _ hx.crowd) _ hbadge))
  · exact (div_le_iff₀' (div_pos A.pos (Real.exp_pos _))).mp l₂

omit [VelocityKit]

omit [GenericKit] in
private lemma tube {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {T Y V : Set H} (hc : IsCompact T) (hop : IsOpen Y) (sub : T ⊆ Y) (hV : V ∈ 𝓝 1) :
    ∃ U ∈ 𝓝 (1:H), ∀ x ∈ T, ∀ l ∈ U, ∀ r ∈ U, l*x*r ∈ Y ∧
      ∀ d ∈ U, x⁻¹ * (d * (l*x*r)) ∈ V := by
  let N : Set (H × H × H × H) := { q | q.2.1*q.1*q.2.2.1 ∈ Y ∧
      q.1⁻¹ * (q.2.2.2 * (q.2.1*q.1*q.2.2.1)) ∈ interior V }
  have h : IsOpen N :=
    IsOpen.inter (hop.preimage (by fun_prop)) (isOpen_interior.preimage (by fun_prop))
  have h1 : T ×ˢ {(1,1,1)} ⊆ N := by
    rintro ⟨x,p⟩ ⟨hx,rfl : p = _⟩
    simp [N,sub hx,mem_interior_iff_mem_nhds,hV]
  obtain ⟨_,B,_,hB,ha,hb,s⟩ := generalized_tube_lemma hc isCompact_singleton h h1
  obtain ⟨u,hu,v,hv,m⟩ := mem_nhds_prod_iff.mp (hB.mem_nhds (hb rfl))
  obtain ⟨y,hy,z,hz,n⟩ := mem_nhds_prod_iff.mp hv
  refine ⟨_,inter_mem hu (inter_mem hy hz),fun x hx l hl r hr => ?_⟩
  have aux (d) (hd : d ∈ z) : (x,l,r,d) ∈ N :=
    s ⟨ha hx,m ⟨hl.1,n ⟨hr.2.1,hd⟩⟩⟩
  exact ⟨(aux _ hr.2.2).1,fun d hd => interior_subset (aux d hd.2.2).2⟩

def Tight (K V : Set (Offset S.n F)) : Prop :=
  ∀ᶠ i in a.s.U.f, ∀ g ∈ K, ∃ x ∈ a.mask, x⁻¹ * (a.drift i * g) ∈ V

private lemma find_shelter {P : a.l.geometry.Foot} (hop : IsOpen (P.mask : Set (Offset S.n F)))
    (sub : closure a.mask ⊆ P.mask) {V} (hV : V ∈ 𝓝 (1 : Offset S.n F)) :
    ∃ K, a.Shelter K ∧ K ⊆ closure (P.mask : Set (Offset S.n F)) ∧ a.Tight K V := by
  obtain ⟨U,hU,h⟩ := tube a.s.blot.mask.property.compact hop sub hV
  let K := U*a.mask*U
  have s : closure K ⊆ closure (P.mask : Set (Offset S.n F)) := by
    apply closure_mono
    rintro _ ⟨_,⟨l,hl,x,hx,rfl⟩,r,hr,rfl⟩
    exact (h x (subset_closure hx) l hl r hr).1
  refine ⟨K, ⟨P.mask.property.compact.of_isClosed_subset isClosed_closure s,
               U,hU,subset_rfl⟩, subset_trans subset_closure s, ?_⟩
  filter_upwards [a.still hU] with i hi
  rintro _ ⟨_,⟨l,hl,x,hx,rfl⟩,r,hr,rfl⟩
  exact ⟨x,hx,(h x (subset_closure hx) l hl r hr).2 _ hi⟩

lemma Shelter.matched {a a' : Antenna S B b f t} {K} (h : a.Shelter K)
    (m : a.Matched a') : a'.Shelter K := by
  refine ⟨h.compact_closure,?_⟩
  rw [show a'.mask = a.mask by unfold mask; rw [m.mask]]
  exact h.roomy

/-- A rink as a function of microscope. -/
structure Arena (client : Client b D) (H : ℝ) where
  K : Set (Offset S.n F)
  shelter : a.Shelter K
  N : ℕ
  r : ∀ m, Rink S D m
  works : ∀ᶠ m in comap Micro.M atTop,
    (r m).Sound client t K ∧ (r m).N = N ∧ H ≤ (r m).loss ∧
    (r m).r ∈ Set.Ioc 0 m.coldSide

lemma build_arena [NegativeAPI] [HaveLocale]
    (H : ℝ) (e : ℕ) :
    ∃ W₀ : ℝ, ∀ {D}, a.s.Wears D → W₀ ≤ (D.W:ℝ) → ∀ (client : Client b D),
      ∀ {X}, IsCompact X → ∀ {V}, V ∈ 𝓝 (1 : Offset S.n F) →
      ∃ z : a.Arena client H, a.Tight z.K V ∧
        ∀ᶠ i in a.s.U.f, ∀ c : a.Center i, ((a.focus c).string false).Bounded e →
          a.Glazed c A (z.r (a.s.m D i)) e X := by
  have co := a.l.dayK_isCO a.s.root
  obtain ⟨j,hj,r,hr,N,hN,get⟩ := (NegativeAPI.getGuard S t).frost a.l a.s.shape false
    A.colors A.compact A.ordered e 0 _ co.1 co.2
  let := a.l.action
  obtain ⟨mask,op,sub,reads⟩ := a.l.geometry_OK.widen_reads co
    (a := a.s.blot.foot a.l) a.s.light.reads
  let P : a.l.geometry.Foot := ⟨(a.s.blot.foot a.l).base,mask⟩
  refine ⟨H/j,fun {D} h hW client {X} hX {V} hV => ?_⟩
  obtain ⟨K,hK,subK,tight⟩ := a.find_shelter (P := P) op sub hV
  obtain ⟨U,hU,late⟩ := get client.chip X hX P reads

  have annual : ∀ᶠ m in comap Micro.M atTop, ∃ z : Rink S D m,
      (z.Sound client t K ∧ z.N = N ∧ H ≤ z.loss ∧ z.r ∈ Set.Ioc 0 m.coldSide) ∧
      ∀ y {R} (h : Hire (D.shelf m) R) (g : R.Groups) (k),
        z.tray.Layout h g k → ∀ d ∈ U,
          FrostSparse a.s.shape false A.colors e X P h g k t z.loss (z.layer y) d := by
    filter_upwards [late,Micro.scale_cold r hr] with m ok sm
    obtain ⟨T,seat,fits,mass,rings,layers⟩ := ok m.trunc_pos (D.shelf m)
      (client.leaf ⟨0,m.trunc_pos⟩) (fun _ => rfl) (fun _ => rfl)
    obtain ⟨Z,cover,hZ⟩ := layers K subK
    rw [client.width] at mass
    refine ⟨⟨N,T,Z,j*client.chip.width,r*m.rowScale true⟩,
      ⟨⟨?_,fun z => (seat z).2.2, fits,mass,cover,fun y => (hZ y).1,
          fun y => (hZ y).2.1,rings⟩,
      rfl,?_,mul_pos hr (m.rowScale_pos true),sm⟩,
      fun y => (hZ y).2.2⟩
    · intro z
      obtain ⟨v,hv⟩ := (seat z).1
      change client.Hires 0 (T.leaf z)
      rw [← hv]
      exact ⟨rfl,rfl⟩
    · exact (div_le_iff₀' hj).mp (client.width.symm ▸ hW)
  obtain ⟨S₀,h₀,get⟩ := eventually_iff_exists_mem.mp annual
  let : ∀ m, Nonempty (Rink S D m) := fun _ => ⟨⟨0,0,fun _ => ∅,0,0⟩⟩
  choose! z hz using get
  refine ⟨⟨K,hK,N,z,(eventually_mem_set.mpr h₀).mono fun m hm => (hz m hm).1⟩,tight,?_⟩
  filter_upwards [a.late h h₀,a.still hU] with i hm hu c bound
  exact ⟨bound,fun y _ h g k lay => (hz (a.s.m D i) hm).2 y h g k lay _ hu⟩

end Antenna
end OAI.NumberTheory.Langlands.LatticeModifications.Point
