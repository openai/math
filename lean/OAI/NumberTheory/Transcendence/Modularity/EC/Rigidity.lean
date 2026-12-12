module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Charts

/-! # The pole filtration and rigidity -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {E F G : EC R}

namespace Probe

open Chart

variable [IsLocalRing R] (a : E.Probe)

/-- Evaluation of a basis vector under the probe has a known pole and leading coefficient. -/
lemma leading_basis (i : Index) :
    a.j a.P.t ^ weight i * a.g (basis E i) = a.j a.P.u ^ (i.1 + i.2.1) := by
  symm
  rw [pow_add, ← a.atY.u_map]
  nth_rw 1 [← (a.atY.map _).t_pow_x a.aff]
  rw [← (a.atY.map _).t_pow_y a.aff, a.atY.t_map, basis_apply, map_mul, map_pow, map_pow,
    a.gx,a.gy]
  unfold weight
  ring



lemma leading_repr (w : A E) (i : Index)
    (h : ∀ k ∈ ((basis E).repr w).support, weight k ≤ weight i) :
    ∃ d, a.j a.P.t ^ weight i * a.g w = a.j d ∧ a.ε d = (basis E).repr w i := by
  let c := (basis E).repr w
  let v (k : Index) :=
    a.i (c k) * (a.P.t ^ (weight i - weight k) * a.P.u ^ (k.1+k.2.1))
  have hw : ∑ k ∈ c.support, c k • basis E k = w := (basis E).linearCombination_repr w
  refine ⟨∑ k ∈ c.support, v k, ?_, ?_⟩
  · rw [← hw,map_sum,Finset.mul_sum,map_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Algebra.smul_def, map_mul, show a.g (algebraMap _ _ (c k)) =
      a.j (a.i (c k)) from RingHom.congr_fun a.comp _]
    dsimp only [v]
    rw [map_mul,map_mul,map_pow,map_pow, ← leading_basis,
      ← mul_assoc (_ ^ (weight i - weight k)), ← pow_add,
      Nat.sub_add_cancel (h k hk), mul_left_comm]
  · rw [map_sum, Finset.sum_eq_single i]
    · simp [v,c]
    · intro k hk hki
      have hwk : weight i - weight k ≠ 0 :=
        Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (h k hk) (weight_injective.ne hki))
      simp [v,hwk]
    · intro hi
      have : c i = 0 := by simpa using hi
      simp [v,this]


lemma bound_repr (w : A E) (n : ℕ) (d : a.D)
    (hd : a.j a.P.t ^ n * a.g w = a.j d) :
    ∀ k ∈ ((basis E).repr w).support, weight k ≤ n := by
  intro k hk
  obtain ⟨i,hi,h⟩ := Finset.exists_max_image _ weight ⟨k,hk⟩
  apply (h k hk).trans
  by_contra! hn
  obtain ⟨d',hd',e⟩ := a.leading_repr w i h
  have : d' = a.P.t ^ (weight i - n) * d := by
    apply a.injective
    rw [map_mul,map_pow,← hd,← mul_assoc,← pow_add,Nat.sub_add_cancel hn.le,hd']
  rw [this,map_mul,map_pow,a.ε_t, zero_pow (Nat.sub_ne_zero_of_lt hn),zero_mul] at e
  exact Finsupp.mem_support_iff.mp hi e.symm

lemma coeff_repr (w : A E) (i : Index) (d : a.D)
    (hd : a.j a.P.t ^ weight i * a.g w = a.j d) :
    (basis E).repr w i = a.ε d := by
  obtain ⟨d',hd',e⟩ := a.leading_repr w i (a.bound_repr _ _ _ hd)
  rw [← a.injective (hd'.symm.trans hd), e]


lemma low_repr (w : A E) (n : ℕ) (d : a.D)
    (hd : a.j a.P.t ^ n * a.g w = a.j d) (hn : n ≤ 3) :
    w = inc E ((basis E).repr w (0,0)) +
      inc E ((basis E).repr w (1,0)) * x E +
      inc E ((basis E).repr w (0,1)) * y E := by
  let c := (basis E).repr w
  have eq : ∑ i ∈ c.support, c i • basis E i = w := (basis E).linearCombination_repr _
  let s : Finset Index := {(0,0),(1,0),(0,1)}
  have hs : c.support ⊆ s := by
    rintro ⟨k,i⟩ hi
    have := (a.bound_repr w n d hd _ hi).trans hn
    simp [weight] at this
    simp [s]
    omega
  rw [Finset.sum_subset hs (by intro i _ hi; simp at hi; rw [hi,zero_smul])] at eq
  simp [s,Algebra.smul_def] at eq
  rw [← add_assoc] at eq
  exact eq.symm

lemma coeff_zero (w : A E) (n : ℕ) (d : a.D)
    (hd : a.j a.P.t ^ n * a.g w = a.j d)
    {i : Index} (hi : n < weight i) :
    (basis E).repr w i = 0 :=
  not_ne_iff.mp (fun h => hi.not_ge (a.bound_repr _ _ _ hd i (Finsupp.mem_support_iff.mpr h)))


lemma constant (w : A E) (d : a.D) (hd : a.g w = a.j d) :
    w = inc E (a.ε d) := by
  have h : a.j a.P.t ^ 0 * a.g w = a.j d := by rwa [pow_zero, one_mul]
  have hx : (basis E).repr w (1,0) = 0 := a.coeff_zero _ _ _ h (by decide)
  have hy : (basis E).repr w (0,1) = 0 := a.coeff_zero _ _ _ h (by decide)
  simpa [hx,hy,a.coeff_repr w (0,0) d h] using a.low_repr _ _ _ h (by decide)

lemma g_injective : Function.Injective a.g := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  simpa using a.constant w 0 (by rwa [map_zero])

instance : IsSchemeTheoreticallyDominant (E.lift a.i a.P).hom := by
  have : IsSchemeTheoreticallyDominant (Sp.map a.g) := dense_specMap _ a.g_injective
  have : IsSchemeTheoreticallyDominant (Sp.map a.j ≫ (E.lift a.i a.P).hom) := by
    rw [← a.square]
    infer_instance
  exact IsSchemeTheoreticallyDominant.of_comp (Sp.map a.j) _

end Probe


/-! ## Rigidity over local rings -/

open Limits

lemma constant_into_sp [IsLocalRing R] (f : E.scheme.X ⟶ Sp S) :
    ∃ g, f = E.scheme.π ≫ g := by
  obtain ⟨a⟩ := E.exists_probe
  let p : (Sp S).pt (Chart.A E) := ⟨Chart.morph E ≫ f⟩
  let q := f.pt (E.lift _ a.P)
  have h : p.map a.g = q.map a.j :=
    Scheme.pt.ext ((Category.assoc ..).symm.trans (by rw [a.square,Category.assoc]; rfl))
  let g := a.ε.comp q.toRingHom
  have e : p.toRingHom = (Chart.inc E).comp g := by
    ext s
    apply a.constant
    replace h := congrArg Scheme.pt.toRingHom h
    rw [Sp.toRingHom_map,Sp.toRingHom_map] at h
    exact RingHom.congr_fun h s
  refine ⟨Sp.map g, ext_of_dense (terminal.from _) (by simp) (Chart.morph E) ?_⟩
  have m : Chart.morph E ≫ E.scheme.π = Sp.map (Chart.inc E) :=
    congrArg Scheme.pt.hom (E.π_lift _ (Chart.point E))
  rw [← Category.assoc (Chart.morph E) E.scheme.π,m,← Sp.map_comp,← e]
  exact congrArg Scheme.pt.hom (Sp.pt_toRingHom p).symm

lemma constant_into_affine [IsLocalRing R] {X : Scheme} [IsAffine X] (f : E.scheme.X ⟶ X) :
    ∃ g, f = E.scheme.π ≫ g := by
  obtain ⟨g,h⟩ := constant_into_sp (f ≫ X.isoSpec.hom)
  exact ⟨g ≫ X.isoSpec.inv, by rw [← Category.assoc,← h]; simp⟩


instance : IsProper E.scheme.π := IsProjective.isProper _

lemma residual_open [IsLocalRing R] (U : Set E.scheme.X) (hU : IsOpen U)
    (h : ∀ {K : Type} [Field K] (i : R →+* K) [IsLocalHom i] (P), (E.lift i P).support ∈ U)
    (x : E.scheme.X) : x ∈ U := by
  by_contra hn
  obtain ⟨y,hy,e⟩ := (IsLocalRing.specializes_closedPoint (E.scheme.π x)).mem_closed
    (E.scheme.π.isClosedMap _ hU.isClosed_compl) ⟨x,hn,rfl⟩
  obtain ⟨i,P,hP⟩ := E.exists_lift (E.scheme.X.ptRes y)
  have es : (Sp.pt i).support = IsLocalRing.closedPoint R := by
    rw [← π_lift E i P,hP,Scheme.pt.support_pt,Scheme.pt.support_ptRes]
    exact e
  have : IsLocalHom i := ((IsLocalRing.local_hom_TFAE i).out 1 5).mpr (by
    have q := Sp.support_asIdeal (Sp.pt i)
    rw [es,Sp.toRingHom_pt] at q
    exact q.symm)
  exact hy (by simpa [hP] using h i P)


lemma rigid [IsLocalRing R] (f : E.scheme ⟶ F.scheme)
    (h : ∀ {K : Type} [Field K] (i : R →+* K) [IsLocalHom i] (P), mapOn f i P = 0)
    (i : R →+* S) (P) : mapOn f i P = mapOn f i 0 := by
  have hr : Set.range f.hom ⊆ Set.range (High.morph F) := by
    rintro _ ⟨x,rfl⟩
    apply residual_open (f.hom ⁻¹' _)
      ((High.morph F).isOpenEmbedding.isOpen_range.preimage f.hom.continuous) _ x
    intro K _ j _ Q
    rw [Set.mem_preimage, ← Scheme.pt.support_pt, ← lift_mapOn, h]
    obtain ⟨y,hy⟩ := High.mem_of F j 0 Pt.atY_zero
    exact ⟨y.support, by rw [← Scheme.pt.support_pt, hy]⟩
  obtain ⟨g,hg⟩ := constant_into_affine (IsOpenImmersion.lift _ _ hr)
  have eq : f.hom = E.scheme.π ≫ g ≫ High.morph F := by
    rw [← Category.assoc, ← hg, IsOpenImmersion.lift_fac]
  apply F.lift_injective
  rw [lift_mapOn,lift_mapOn,eq,Scheme.pt.pt_comp,π_lift,Scheme.pt.pt_comp E.scheme.π,π_lift]


lemma field_kills [IsLocalRing R] {K : Type} [Field K] (i : R →+* K) [IsLocalHom i]
    (r : R) (h : ¬ IsUnit r) : i r = 0 :=
  not_ne_iff.mp (fun he => h ((isUnit_map_iff i _).mp he.isUnit))

namespace Hom

lemma map_eq_zero [IsLocalRing R] [Nontrivial S] (f : E.Hom F) (i : R →+* S) :
    f.map i = 0 ↔ f = 0 := by
  refine ⟨fun e => ?_, by rintro rfl; simp⟩
  have h0 : f.map (Ideal.Quotient.mk (RingHom.ker i)) = 0 :=
    by
      apply map_injective (RingHom.kerLift_injective i)
      dsimp only
      rw [map_zero,map_map]
      exact e
  have h {K : Type} [Field K] (j : R →+* K) [IsLocalHom j] (P) :
      mapOn f.mor j P = 0 := by
    let k := Ideal.Quotient.lift (RingHom.ker i) j
      (fun r hr => field_kills j r fun hu => (hu.map i).ne_zero hr)
    have q := map_map f (Ideal.Quotient.mk (RingHom.ker i)) k
    rw [h0,map_zero] at q
    have q' : f.map j = 0 := q.symm
    exact (pt_map f j P).symm.trans (by rw [q',zero_pt])
  exact ext fun j P => (rigid f.mor h j P).trans
    ((_root_.map_zero (f.act j)).trans (zero_act ..).symm)


lemma map_injective_local [IsLocalRing R] [Nontrivial S] (i : R →+* S) :
    Function.Injective (fun f : E.Hom F => f.map i) :=
  fun _ _ e => sub_eq_zero.mp ((map_eq_zero _ i).mp ((map_sub ..).trans (sub_eq_zero.mpr e)))

end Hom

/-! ## Rigidity for bimaps -/

lemma zero_of_probe [IsLocalRing R] (f : E.scheme ⟶ F.scheme)
    (a : E.Probe) (h : mapOn f a.i a.P = 0)
    (i : R →+* S) (P) : mapOn f i P = 0 := by
  let z : E.Hom F := 0
  have he : f = z.mor := by
    apply SFT.Hom.ext
    apply ext_of_dense F.scheme.π (by simp) (E.lift a.i a.P).hom
    have e : mapOn f a.i a.P = mapOn z.mor a.i a.P := h.trans (Hom.zero_act ..).symm
    replace e := congrArg (F.lift _) e
    rw [lift_mapOn,lift_mapOn] at e
    exact congrArg Scheme.pt.hom e
  exact he.symm ▸ (show mapOn z.mor i P = 0 from Hom.zero_act ..)

lemma Probe.residual [IsLocalRing R] (a : E.Probe)
    {K : Type} [Field K] (j : a.D →+* K) [IsLocalHom j] :
    a.P.map j = 0 :=
  (Pt.map_zero_iff a.notAff _).mpr
    (field_kills _ _ (fun hu => (hu.map a.ε).ne_zero a.ε_t))



section
variable
  (B : ∀ {S : Type} [CommRing S] (i : R →+* S), (E.map i).Pt → (F.map i).Pt → (G.map i).Pt)
  (hn : ∀ {S T : Type} [CommRing S] [CommRing T] (i : R →+* S) (P Q) (j : S →+* T),
    B (j.comp i) (P.map j) (Q.map j) = (B i P Q).map j)
  (hl : ∀ {S : Type} [CommRing S] (i : R →+* S) (Q), B i 0 Q = 0)
  (hr : ∀ {S : Type} [CommRing S] (i : R →+* S) (P), B i P 0 = 0)
include hn hl hr

private lemma rigid_left [IsLocalRing S] (i : R →+* S) (P)
    (h : ∀ {K : Type} [Field K] (j : S →+* K) [IsLocalHom j], P.map j = 0)
    (Q) : B i P Q = 0 := by
  obtain ⟨f,hf⟩ := exists_mapOn (E := F.map i) (F := G.map i)
    (fun j Q => B (j.comp i) (P.map j) Q)
    (fun j Q k => by
      rw [← Pt.map_map]
      exact hn (j.comp i) (P.map j) Q k)
  have e := rigid f (by
    intro _ _ j _ Q
    exact (hf j Q).trans (by rw [h]; exact hl ..))
    (RingHom.id S) Q
  erw [hf, hf] at e
  exact (congrArg (fun P => B i P Q) (Pt.map_id P)).symm.trans (e.trans (hr ..))


private lemma rigidity_local [IsLocalRing S] (i : R →+* S) (P Q) :
    B i P Q = 0 := by
  obtain ⟨a⟩ := (E.map i).exists_probe
  obtain ⟨f,hf⟩ := exists_mapOn (E := E.map i) (F := G.map i)
    (fun j P => B (j.comp i) P (Q.map j))
    (fun j P k => by
      rw [← Pt.map_map]
      exact hn (j.comp i) P (Q.map j) k)
  have h := zero_of_probe f a
    ((hf _ _).trans (rigid_left B hn hl hr (a.i.comp i) a.P (fun j => a.residual j) _))
    (RingHom.id S) P
  erw [hf] at h
  exact (congrArg (B i P) (Pt.map_id Q)).symm.trans h

lemma rigidity (i : R →+* S) (P Q) :
    B i P Q = 0 :=
  Pt.ext_local fun j => (hn _ _ _ _).symm.trans
    ((rigidity_local B hn hl hr (j.comp i) (P.map j) (Q.map j)).trans (Pt.map_zero (E := G.map i) j).symm)

end


/-! ## Pointed maps are additive -/

lemma additive_of_pointed
    (f : ∀ {S : Type} [CommRing S] (i : R →+* S), (E.map i).Pt → (F.map i).Pt)
    (hn : ∀ {S T : Type} [CommRing S] [CommRing T] (i : R →+* S) (P) (j : S →+* T),
      f (j.comp i) (P.map j) = (f i P).map j)
    (h : f (RingHom.id R) 0 = 0)
    (i : R →+* S) (P Q) : f i (P + Q) = f i P + f i Q := by
  have hz {S : Type} [CommRing S] (i : R →+* S) : f i 0 = 0 := by
    have e := hn (RingHom.id R) 0 i
    rw [h,Pt.map_zero,Pt.map_zero] at e
    exact e
  apply sub_eq_zero.mp
  refine rigidity (fun i P Q => f i (P + Q) - (f i P + f i Q)) ?_ (by simp [hz]) (by simp [hz]) i P Q
  intro S T _ _ i P Q j
  rw [Pt.map_sub,Pt.map_add, ← hn, Pt.map_add, ← hn, ← hn]
  rfl

def Hom.ofPointed (f : E.scheme ⟶ F.scheme)
    (h : mapOn f (RingHom.id R) 0 = 0) : E.Hom F where
  mor := f
  respect := additive_of_pointed (mapOn f) (mapOn_map f) h

end OAI.NumberTheory.Transcendence.Modularity.EC
