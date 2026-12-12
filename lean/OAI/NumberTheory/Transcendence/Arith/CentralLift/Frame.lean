module

public import OAI.NumberTheory.Transcendence.Arith.CentralLift.Patch
public import OAI.NumberTheory.Transcendence.Arith.CFT.HasseSpec
import OAI.NumberTheory.Transcendence.Arith.CentralLift.Transfer
import OAI.NumberTheory.Transcendence.Arith.CentralLift.Absolute
import OAI.NumberTheory.Transcendence.Arith.Local.Degree
import OAI.NumberTheory.Transcendence.Arith.Local.Place
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Central lift via characters
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CentralLift

open Local Filter Topology Subgroup

variable {K L : IntermediateField ℚ ℂ} {N : ℕ}
variable {E : Type} [Group E] [TopologicalSpace E]

/-- Frame: the pullback extension over GK K, with prescribed local lifts. -/
structure Frame (N : ℕ) (π : E →* GK K) (s : Report K E) : Prop where
  cont : Continuous π
  surj : Function.Surjective π
  finite : Finite π.ker
  central : π.ker ≤ center E
  exponent : ∀ x ∈ π.ker, x ^ N = 1
  continuous {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) : Continuous (s ι)
  projects {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (g : localInertia K ι) :
    π (s ι g) = resK K ι ⟨g, g.prop.2⟩
  equivariant {p : ℕ} [Fact p.Prime] {ι ι' : qbar →+* Qpbar p}
      (h : GQp p) (x : E) (g : localInertia K ι) (g' : localInertia K ι') :
    (∀ y, h (ι y) = ι' ((π x : GQ) y)) →
    h * (g : GQp p) * h⁻¹ = g' →
    x * s ι g * x⁻¹ = s ι' g'
  blind {u : Set E} (hu : u ∈ 𝓝 1) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) g, s ι g ∈ u

variable [IsTopologicalGroup E] [CompactSpace E] [TotallyDisconnectedSpace E]
  [NumberField K]
variable {π : E →* GK K} {s : Report K E}

namespace Frame

private lemma full (f : Frame N π s) {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :
    ∃ t : localGal K ι →* E, Continuous t ∧
      (∀ g, π (t g) = resK K ι g) ∧
      (∀ g : localInertia K ι, t ⟨g,g.prop.2⟩ = s ι g) := by
  obtain ⟨v,hv⟩ := exists_geoFrobAt K ι
  let a := (⟨v,hv.1⟩ : localGal K ι)⁻¹
  obtain ⟨b,hb⟩ := f.surj (resK K ι a)
  let d := localDegree K ι
  let z := (ZHat.powHom a).comp d
  let y := (ZHat.powHom b).comp d
  have zc : Continuous z :=
    (ZHat.continuous_powHom a).comp (continuous_localDegree K ι)
  have yc : Continuous y :=
    (ZHat.continuous_powHom b).comp (continuous_localDegree K ι)
  have dz g : d (z g) = d g :=
    IsGeoFrob.localDegree_pow (g := ⟨v,hv.1⟩) hv.2 (d g).toAdd
  have py g : π (y g) = resK K ι (z g) := by
    change π (ZHat.pow b _) = resK K ι (ZHat.pow a _)
    rw [ZHat.map_pow π f.cont,ZHat.map_pow _ (continuous_resK K ι),hb]
  let w (g : localGal K ι) := g * (z g)⁻¹
  have wm g : (w g : GQp p) ∈ localInertia K ι :=
    ⟨(localDegree_eq_one ..).mp (by
      change d (_ * _) = 1
      rw [map_mul,map_inv,dz,mul_inv_cancel]), (w g).prop⟩
  let r (g) : localInertia K ι := ⟨_,wm g⟩
  have rc : Continuous r :=
    (continuous_subtype_val.comp (continuous_id'.mul zc.inv)).subtype_mk wm
  have eqv g h : y g * s ι (r h) * (y g)⁻¹ = s ι ((r g)⁻¹ * r (g*h)) :=
    f.equivariant (z g) _ _ _ (fun t => by rw [py]; exact (resQ_apply ..).symm) (by
      have h : z g * w h * (z g)⁻¹ = (w g)⁻¹ * w (g*h) := by
        unfold w; rw [map_mul]; group
      exact congrArg Subtype.val h)
  let t : localGal K ι →* E := {
    toFun := fun g => s ι (r g) * y g
    map_one' := by
      rw [map_one,mul_one,show r 1 = 1 from Subtype.ext (by simp [r,w]),map_one]
    map_mul' g h := by
      have e := eqv g h
      rw [map_mul,map_inv,eq_inv_mul_iff_mul_eq] at e
      rw [←e,map_mul]
      group }
  refine ⟨t, ((f.continuous ι).comp rc).mul yc, fun g => ?_, fun g => ?_⟩
  · change π (_ * _) = _
    rw [map_mul,py,f.projects,←map_mul]
    change resK K ι (w g * z g) = _
    simp [w]
  · let h : localGal K ι := ⟨g,g.prop.2⟩
    have d1 : d h = 1 := (localDegree_eq_one ..).mpr g.prop.1
    have y1 : y h = 1 := by simp [y,d1]
    have z1 : z h = 1 := by simp [z,d1]
    have w1 : w h = h := by simp [w,z1]
    change s ι (r h) * y h = _
    rw [y1,mul_one,show r h = g from Subtype.ext (congrArg (localGal K ι).subtype w1)]

private lemma bare (f : Frame N π s) (hass : CFT.HasseNorm) (rd : Ready K N)
    {m p : ℕ} (hp : p.Prime) (hm : ∃ n : ℕ, m = p^n) (hd : m ∣ N)
    (χ : π.ker →* rootsOfUnity m qbar) :
    ∃ α : E →* rootsOfUnity m qbar, (∀ᶠ g in 𝓝 (1 : E), α g = 1) ∧
      ∀ k : π.ker, α k = χ k := by
  let P := (GK K).subtype.comp π
  have pc : Continuous P := continuous_subtype_val.comp f.cont
  have ran : P.range = GK K := by
    ext x
    exact ⟨by rintro ⟨y,rfl⟩; exact (π y).prop,fun hx => by
      obtain ⟨y,hy⟩ := f.surj ⟨x,hx⟩
      exact ⟨y,congrArg Subtype.val hy⟩⟩
  have ker : P.ker = π.ker := by
    ext x
    exact (show π x = 1 ↔ _ from Subtype.ext_iff).symm
  have cen : P.ker ≤ center E := ker.le.trans f.central
  have : Finite P.ker := by rw [ker]; exact f.finite
  let X := χ.comp (inclusion ker.le)
  have fixed (z : rootsOfUnity m qbar) : Fixes P ⊤ z := by
    have h : z.val.val ^ N = 1 :=
      congrArg Units.val (show z.val ^ N = 1 from orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_iff_pow_eq_one.mpr z.prop).trans hd))
    have zk := rd.2 z.val.val (show _ from congrArg Subtype.val h)
    exact fun x _ => Units.ext ((mem_GK _).mp (π x).prop _ zk)
  have loc D (hD : Decomp P D) : IsClosed (D : Set E) ∧ Extends P X D := by
    obtain ⟨ℓ,_,ι,rfl⟩ := hD
    obtain ⟨t,c,e,_⟩ := f.full ι
    have cl : IsClosed (t.range : Set E) := (isCompact_range c).isClosed
    have pt g : P (t g) = resQ ι g := congrArg Subtype.val (e g)
    have hs : decomp P ι ≤ P.ker ⊔ t.range := by
      rintro x ⟨g,hg⟩
      let h : localGal K ι := ⟨g,show resQ ι g ∈ GK K by rw [hg]; exact (π x).prop⟩
      refine mem_sup_of_normal_left.mpr ⟨x / t h,?_,t h,⟨_,rfl⟩,div_mul_cancel ..⟩
      rw [MonoidHom.mem_ker,map_div,pt,div_eq_one]; exact hg.symm
    have dis : Disjoint P.ker t.range := disjoint_def.mpr (by
      rintro _ hx ⟨g,rfl⟩
      have ge : g = 1 := Subtype.ext (resQ_injective ι (by
        rw [←pt,Subgroup.coe_one,map_one]; exact hx))
      rw [ge,map_one])
    refine ⟨(isCompact_range (continuous_resQ ι)).isClosed.preimage pc,
      extends_of_complement X cen dis hs ?_⟩
    have h : ∀ᶠ y in 𝓝 (1 : E), ∀ k : P.ker, (k : E)⁻¹ * y ∈ t.range → (k : E) = 1 := by
      refine eventually_all.mpr fun k => ?_
      by_cases hk : (k : E) = 1
      · exact Eventually.of_forall fun _ _ => hk
      have ht : (k : E)⁻¹ * 1 ∉ t.range := by
        rw [mul_one,inv_mem_iff]; exact fun h => hk (disjoint_def.mp dis k.prop h)
      filter_upwards [(cl.preimage (continuous_id'.const_mul (k : E)⁻¹)).isOpen_compl.mem_nhds ht]
        with y hy h using (hy h).elim
    filter_upwards [h] with y hy hy'
    obtain ⟨k,hk,z,hz,rfl⟩ := mem_sup_of_normal_left.mp (hs hy')
    rwa [show k = 1 from hy ⟨k,hk⟩ (by simpa using hz),one_mul]
  obtain ⟨α,n,e⟩ := extend_char_primary X pc cen hp hm fixed
    (normLaw P pc ran rd.1 hp hass) loc
  exact ⟨α,n,fun k => e ⟨_,ker.ge k.prop⟩⟩

private lemma character (f : Frame N π s) (hass : CFT.HasseNorm) (rd : Ready K N)
    (patch : Patch K L N)
    {m p : ℕ} (hp : p.Prime) (hm : ∃ n : ℕ, m = p^n) (hd : m ∣ N)
    (χ : π.ker →* rootsOfUnity m qbar) :
    ∃ α : E →* rootsOfUnity m qbar, (∀ᶠ g in 𝓝 (1 : E), α g = 1) ∧
      (∀ k : π.ker, α k = χ k) ∧
      ∀ {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (g : localInertia K ι),
        (g : GQp p) ∈ localGal L ι → α (s ι g) = 1 := by
  obtain ⟨α,n,e⟩ := f.bare hass rd hp hm hd χ
  obtain ⟨β,bn,bv⟩ := patch m hd (fun ι => α.comp (s ι)) (by
    refine ⟨?_,?_,f.blind n⟩
    · intro p _ ι
      obtain ⟨t,tc,_,te⟩ := f.full ι
      refine ⟨α.comp t,?_,fun g => congrArg α (te g)⟩
      have tn := tc.tendsto 1; rw [map_one] at tn
      exact tn.eventually n
    · intro p _ ι ι' h σ g g' e e'
      obtain ⟨x,rfl⟩ := f.surj σ
      change α (s ι g) = α (s ι' g')
      rw [←f.equivariant h x g g' e e',map_mul,map_mul,map_inv,mul_comm (α x),mul_inv_cancel_right])
  refine ⟨α / β.comp π,?_,?_,?_⟩
  · have pc := f.cont.tendsto 1; rw [map_one] at pc
    filter_upwards [n,pc.eventually bn] with g ag bg
    exact div_eq_one.mpr (ag.trans bg.symm)
  · intro k
    change α k / β (π k) = _
    rw [e,show π k = 1 from k.prop,map_one,div_one]
  · intro p _ ι g h
    change α _ / β (π (s ι g)) = 1
    rw [f.projects,div_eq_one]
    exact (bv ι g h).symm

private lemma primary {A : Type} [CommGroup A] [Finite A]
    (exp : ∀ a : A, a ^ N = 1) :
    ∃ (I : Type) (_ : Fintype I) (p m : I → ℕ),
      (∀ i, (p i).Prime) ∧ (∀ i, ∃ n : ℕ, m i = p i ^ n) ∧
      (∀ i, m i ∣ N) ∧ Nonempty (A ≃* ((i : I) → rootsOfUnity (m i) qbar)) := by
  classical
  obtain ⟨I,_,p,hp,n,⟨ea⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite (Additive A)
  let m i := p i ^ n i
  have nz (i) : NeZero (m i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let e : A ≃* ((i : I) → Multiplicative (ZMod (m i))) :=
    MulEquiv.toAdditive.symm (ea.trans
      ((DirectSum.addEquivProd _).trans (MulEquiv.piMultiplicative _).toAdditiveRight))
  have card i : Nat.card (rootsOfUnity (m i) qbar) = m i :=
    HasEnoughRootsOfUnity.natCard_rootsOfUnity ..
  have conv i : Nonempty (Multiplicative (ZMod (m i)) ≃* rootsOfUnity (m i) qbar) := by
    have h := zmodCyclicMulEquiv (G := rootsOfUnity (m i) qbar) inferInstance
    rw [card] at h; exact ⟨h⟩
  let e' := e.trans (MulEquiv.piCongrRight fun i => (conv i).some)
  refine ⟨I, inferInstance, p, m, hp, fun i => ⟨_,rfl⟩, fun i => ?_, ⟨e'⟩⟩
  rw [←card i,←IsCyclic.exponent_eq_card]
  refine Monoid.exponent_dvd_of_forall_pow_eq_one fun x => ?_
  obtain ⟨a,ha⟩ := e'.surjective (Pi.mulSingle i x)
  have ae := congrArg e' (exp a)
  rw [map_pow,ha,map_one] at ae
  simpa using congrFun ae i

lemma lift (f : Frame N π s) (hass : CFT.HasseNorm) (rd : Ready K N) (patch : Patch K L N) :
    ∃ t : GK K →* E, Continuous t ∧ (∀ g, π (t g) = g) ∧
      ∀ {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (g : localInertia K ι),
        (g : GQp p) ∈ localGal L ι → t (resK K ι ⟨g,g.prop.2⟩) = s ι g := by
  have := f.finite
  let : CommGroup π.ker := { (inferInstance : Group π.ker) with
    mul_comm a b := Subtype.ext (mem_center_iff.mp (f.central b.prop) a) }
  obtain ⟨I,_,p,m,hp,hm,hd,⟨e⟩⟩ := primary (N := N) fun x : π.ker =>
    Subtype.ext (f.exponent _ x.prop)
  let χ i := (Pi.evalMonoidHom (fun i => rootsOfUnity (m i) qbar) i).comp e.toMonoidHom
  choose α n v u using fun i => f.character hass rd patch (hp i) (hm i) (hd i) (χ i)
  let r := MonoidHom.pi α
  have re (x : π.ker) : r x = e x := funext fun i => v i x
  have rn : IsOpen (r.ker : Set E) := by
    apply r.ker.isOpen_of_mem_nhds (g := 1)
    filter_upwards [eventually_all.mpr n] with x hx using (show r x = 1 from funext hx)
  have := isCompact_iff_compactSpace.mp (r.ker.isClosed_of_isOpen rn).isCompact
  have bij : Function.Bijective (π.comp r.ker.subtype) := by
    constructor
    · rw [injective_iff_map_eq_one]
      intro x hx
      apply Subtype.ext
      have : (⟨x,hx⟩ : π.ker) = 1 := e.injective (by rw [←re,map_one]; exact x.prop)
      exact congrArg π.ker.subtype this
    · intro g
      obtain ⟨x,rfl⟩ := f.surj g
      obtain ⟨k,hk⟩ := e.surjective (r x)
      rw [←re] at hk
      refine ⟨⟨x / k, ?_⟩, ?_⟩
      · rw [MonoidHom.mem_ker,map_div,hk,div_eq_one]
      · change π (_ / _) = _
        rw [map_div,show π k = 1 from k.prop,div_one]
  let q := MulEquiv.ofBijective _ bij
  have qc : Continuous q.toEquiv := f.cont.comp continuous_subtype_val
  refine ⟨r.ker.subtype.comp q.symm.toMonoidHom, continuous_subtype_val.comp
    qc.homeoOfEquivCompactToT2.symm.continuous, q.apply_symm_apply, ?_⟩
  intro ℓ _ ι g h
  let x : r.ker := ⟨s ι g,show r _ = 1 from funext fun i => u i ι g h⟩
  rw [←f.projects]
  exact congrArg Subtype.val (q.symm_apply_apply x)

end Frame

open scoped Pointwise

private lemma compact {A B : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [SigmaCompactSpace A] [T2Space A]
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B]
    [TotallyDisconnectedSpace B]
    (π : A →* B) (pc : Continuous π) (ps : Function.Surjective π) (fin : Finite π.ker) :
    CompactSpace A ∧ TotallyDisconnectedSpace A := by
  have fk : (π.ker : Set A).Finite := Set.finite_coe_iff.mp fin
  constructor
  · obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed
      (fun i => ((isCompact_compactCovering A i).image pc).isClosed)
      (by rw [←Set.image_iUnion,iUnion_compactCovering,Set.image_univ,Set.range_eq_univ.mpr ps])
    let S := compactCovering A i
    choose a ha using fun y => ps (y * x⁻¹)
    let T (y : B) := ((a y * ·) '' S) * (π.ker : Set A)
    let U (y : B) := {z | (π (a y))⁻¹ * z ∈ π '' S}
    have hu y : U y ∈ 𝓝 y := (continuous_id'.const_mul _).tendsto y
      (by rw [ha]; simpa using mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨t,_,h⟩ := isCompact_univ.elim_nhds_subcover U (fun y _ => hu y)
    have eq : (⋃ y ∈ t, T y) = Set.univ := Set.eq_univ_iff_forall.mpr (by
      intro z
      obtain ⟨y,hy,b,hb,e⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ (π z)))
      refine Set.mem_iUnion₂.mpr ⟨y,hy,a y * b,⟨b,hb,rfl⟩,
        (a y * b)⁻¹ * z,?_,mul_inv_cancel_left ..⟩
      change π _ = 1
      rw [map_mul,map_inv,map_mul,e,mul_inv_cancel_left,inv_mul_cancel])
    exact ⟨eq ▸ t.finite_toSet.isCompact_biUnion (fun y _ =>
      ((isCompact_compactCovering A i).image (continuous_id'.const_mul _)).mul fk.isCompact)⟩
  · refine ⟨?_⟩
    intro s _ hs x hx y hy
    have fs : s.Finite := (fk.image (x * ·)).subset fun z hz =>
      ⟨x⁻¹ * z, by
        change π _ = 1
        have e : π x = π z :=
          (hs.image π pc.continuousOn).subsingleton ⟨_,hx,rfl⟩ ⟨_,hz,rfl⟩
        rw [map_mul,map_inv,e,inv_mul_cancel], mul_inv_cancel_left ..⟩
    have := Set.finite_coe_iff.mpr fs
    have := isPreconnected_iff_preconnectedSpace.mp hs
    exact congrArg Subtype.val (isPreconnected_univ.subsingleton
      (Set.mem_univ (⟨x,hx⟩ : s)) (Set.mem_univ (⟨y,hy⟩ : s)))

lemma Patch.works (patch : Patch K L N) (rd : Ready K N) (hass : CFT.HasseNorm) :
    Works K L N := by
  intro G H _ _ _ _ _ _ _ _ q ρ qc ρc fin cen exp pt s cp
  let P := (q.comp (MonoidHom.fst G (GK K))).eqLocus (ρ.comp (MonoidHom.snd ..))
  let π := (MonoidHom.snd ..).comp P.subtype
  let a := (MonoidHom.fst ..).comp P.subtype
  have pc : Continuous π := continuous_snd.comp continuous_subtype_val
  have ac : Continuous a := continuous_fst.comp continuous_subtype_val
  have cl : IsClosed (P : Set (G × GK K)) := isClosed_eq (qc.comp continuous_fst) (ρc.comp continuous_snd)
  have := cl.sigmaCompactSpace
  have eq (x : P) : q (a x) = ρ (π x) := x.prop
  have ku {x} (hx : x ∈ π.ker) : a x ∈ q.ker := by
    rw [MonoidHom.mem_ker,eq,show π x = 1 from hx,map_one]
  have pair {x y : P} (h : a x = a y) (k : π x = π y) : x = y := Subtype.ext (Prod.ext h k)
  let b : Report K (GK K) := fun ι =>
    (resK K ι).comp (inclusion fun _ h => h.2)
  let t : Report K P := fun ι => ((s ι).prod (b ι)).codRestrict P (cp.projects ι)
  have f : Frame N π t := by
    refine ⟨pc,?_,?_,?_,?_,?_,fun _ _ => rfl,?_,?_⟩
    · intro σ
      obtain ⟨x,h⟩ := pt (show ρ σ ∈ ρ.range from ⟨_,rfl⟩)
      exact ⟨⟨(x,σ),h⟩,rfl⟩
    · exact Finite.of_injective (fun x : π.ker => (⟨_,ku x.prop⟩ : q.ker))
        (fun x y h => Subtype.ext (pair (congrArg q.ker.subtype h)
          ((show π x = 1 from x.prop).trans (show π y = 1 from y.prop).symm)))
    · intro x hx
      refine mem_center_iff.mpr fun y => pair (by
        rw [map_mul,map_mul]; exact mem_center_iff.mp (cen (ku hx)) _) ?_
      rw [map_mul,map_mul,show π x = 1 from hx,mul_one,one_mul]
    · intro x hx
      apply pair
      · rw [map_pow,map_one]; exact exp _ (ku hx)
      · rw [map_pow,map_one,show π x = 1 from hx,one_pow]
    · intro p _ ι
      have bc : Continuous (b ι) :=
        (continuous_resK K ι).comp (continuous_subtype_val.subtype_mk _)
      exact ((cp.continuous ι).prodMk bc).subtype_mk _
    · intro p _ ι ι' h x g g' he hg
      apply pair
      · rw [map_mul,map_mul,map_inv]
        exact cp.equivariant h (π x) (a x) g g' he (eq x) hg
      · rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul]
        apply Subtype.ext
        change (π x : GQ) * resQ ι g = resQ ι' g' * (π x : GQ)
        apply AlgEquiv.ext
        intro y
        apply ι'.injective
        rw [AlgEquiv.mul_apply,←he,resQ_apply,AlgEquiv.mul_apply,resQ_apply,←he,
          ←AlgEquiv.mul_apply,←AlgEquiv.mul_apply,mul_inv_eq_iff_eq_mul.mp hg]
    · intro u hu
      rw [nhds_subtype] at hu
      obtain ⟨v,hv,vu⟩ := hu
      obtain ⟨c,hc,d,hd,h⟩ := (mem_nhds_prod_iff (x := 1) (y := 1)).mp hv
      have lim : Tendsto (fun p : Nat.Primes => p.val) cofinite atTop := by
        rw [←Nat.cofinite_eq_atTop]; exact Subtype.val_injective.tendsto_cofinite
      filter_upwards [lim.eventually cp.almost, eventually_resK_mem K hd] with p pp pq ι g
      exact vu (h (show (s ι g,b ι g) ∈ c ×ˢ d from
        ⟨by rw [pp ι g]; exact mem_of_mem_nhds hc, pq ι _ g.prop.1⟩))
  obtain ⟨_,_⟩ := compact π pc f.surj f.finite
  obtain ⟨r,rc,rp,rv⟩ := f.lift hass rd patch
  refine ⟨a.comp r,ac.comp rc,fun σ => ?_,fun ι g h => congrArg a (rv ι g h)⟩
  rw [MonoidHom.comp_apply,eq,rp]

end OAI.NumberTheory.Transcendence.Arith.CentralLift
