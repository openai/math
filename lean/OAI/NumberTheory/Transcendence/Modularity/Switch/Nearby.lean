module

public import OAI.NumberTheory.Transcendence.Modularity.Switch.Constant
public import OAI.NumberTheory.Transcendence.Geo.Proj.Sample
import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelAdmissible

/-!
# Local constancy of torsion representations

Consider short coefficients in an algebraically closed normed field,
converging along a filter to a nonsingular pair.
We show the induced representations on torsion are eventually isomorphic,
for isometric field automorphisms fixing the coefficients.
We use specialization in the ring of (eventually) bounded sequences along
an ultrafilter, by modding out infinitesimals to get an auxiliary field.
Every sequence of torsion points lifts to torsion over this ring: choose
bounded projective representatives, and check relations by joint
injectivity to points (separatedness).

Further, if the specializations of two torsion points are equal then
evaluations are eventually equal (unramifiedness).

The cardinality bound over the auxiliary field is tight on each fiber
we're evaluating at. Thus if we lift sequences which give a complete
labeling on each fiber, we get a labeling at specialization too, and the
labelings eventually transport the addition table.

If two families have the same special fiber, use the same labels there.
This gives fiberwise isomorphisms eventually. Moreover even a sequence
of automorphisms as above acts on the bounded sequences compatibly with
specialization, so eventually these isomorphisms intertwine the given
automorphisms as well.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Switch.Nearby

variable {I : Type}

open CategoryTheory Limits AlgebraicGeometry in
theorem jointly {R K : Type} [CommRing R] [CommRing K]
    {X : Scheme.{0}} [IsSeparated (terminal.from X)] (f : I → R →+* K)
    (hf : ∀ a b, (∀ i, f i a = f i b) → a = b)
    (x y : X.pt R) (e : ∀ i, x.map (f i) = y.map (f i)) : x = y := by
  let h := terminal.from X
  let z := pullback.lift x.hom y.hom (show _ ≫ h = _ ≫ h from Subsingleton.elim ..)
  obtain ⟨w,hw⟩ := Scheme.Hom.exists_pt_of_jointly (pullback.diagonal h) f hf ⟨z⟩ (by
    intro i
    refine ⟨x.map (f i), Scheme.pt.ext ?_⟩
    change (Sp.map _ ≫ _) ≫ _ = _ ≫ z
    apply pullback.hom_ext
    · simp [z,pullback.lift_fst]
    · simp [z,pullback.lift_snd]
      exact congrArg Scheme.pt.hom (e i))
  have he : w.hom ≫ pullback.diagonal h = z := congrArg Scheme.pt.hom hw
  have ex : w.hom = x.hom := by simpa [z,pullback.lift_fst] using he =≫ pullback.fst h h
  have ey : w.hom = y.hom := by simpa [z,pullback.lift_snd] using he =≫ pullback.snd h h
  exact Scheme.pt.ext (ex.symm.trans ey)

open Filter Topology

variable {K : Type} [NormedField K]

variable (u : Ultrafilter I)

variable (K) in
def Bnd : Subring (I → K) where
  carrier := {x | ∃ C, ∀ᶠ i in (u : Filter I), ‖x i‖ ≤ C}
  zero_mem' := ⟨0,Eventually.of_forall (by simp)⟩
  one_mem' := ⟨1,Eventually.of_forall (by simp)⟩
  add_mem' := by
    rintro x y ⟨C,h⟩ ⟨D,g⟩
    exact ⟨C+D,(h.and g).mono fun _ e => (norm_add_le ..).trans (add_le_add e.1 e.2)⟩
  neg_mem' := by
    rintro x ⟨C,h⟩
    exact ⟨C,h.mono fun _ e => by simpa using e⟩
  mul_mem' := by
    rintro x y ⟨C,h⟩ ⟨D,g⟩
    refine ⟨C*D,(h.and g).mono fun _ e => ?_⟩
    rw [Pi.mul_apply,norm_mul]
    exact mul_le_mul e.1 e.2 (norm_nonneg _) ((norm_nonneg _).trans e.1)

def ev (i : I) : Bnd K u →+* K :=
  (Pi.evalRingHom _ i).comp (Bnd K u).subtype

theorem ext {x y : Bnd K u} (h : ∀ i, ev u i x = ev u i y) :
    x = y := Subtype.ext (funext h)

variable (K) in
def infinitesimal : Ideal (Bnd K u) where
  carrier := {x | Tendsto x.1 (u : Filter I) (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro x y h g
    exact add_zero (0 : K) ▸ (Tendsto.add h g)
  smul_mem' := by
    intro x y h
    rw [smul_eq_mul,mul_comm]
    exact Tendsto.zero_mul_isBoundedUnder_le h x.2

theorem away {x : Bnd K u} (h : x ∉ infinitesimal K u) :
    ∃ ε > 0, ∀ᶠ i in (u : Filter I), ε ≤ ‖ev u i x‖ := by
  change ¬ Tendsto (fun i => ev u i x) (u : Filter I) (𝓝 0) at h
  simp only [Metric.tendsto_nhds, dist_zero_right] at h
  push Not at h
  exact h

instance : (infinitesimal K u).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => one_ne_zero (tendsto_nhds_unique
    (tendsto_const_nhds (x := (1 : K)) (f := (u : Filter I))) h), ?_⟩
  intro J x hj hx hjx
  obtain ⟨ε,pos,h⟩ := away u hx
  let y : Bnd K u := ⟨fun i => (ev u i x)⁻¹, ε⁻¹, h.mono fun _ e =>
    by rw [norm_inv]; simpa using one_div_le_one_div_of_le pos e⟩
  have hz : 1 - x*y ∈ infinitesimal K u := by
    refine (tendsto_const_nhds (x := (0 : K))).congr' ?_
    filter_upwards [h] with i e
    change 0 = 1 - (ev u i x) * (ev u i x)⁻¹
    rw [mul_inv_cancel₀ (norm_pos_iff.mp (pos.trans_le e)),sub_self]
  simpa using J.add_mem (hj hz) (J.mul_mem_right y hjx)


variable (K) in
abbrev StdField := Bnd K u ⧸ infinitesimal K u

def reduce : Bnd K u →+* StdField K u := Ideal.Quotient.mk _

def constants : K →+* Bnd K u where
  toFun a := ⟨fun _ => a, ‖a‖, Eventually.of_forall fun _ => le_rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def IsIsoMetric (σ : K →+* K) : Prop := ∀ a, ‖σ a‖ = ‖a‖

theorem induce (σ : I → K →+* K) (hσ : ∀ i, IsIsoMetric (σ i)) :
    ∃ (τ : Bnd K u →+* Bnd K u) (ρ : StdField K u →+* StdField K u),
      (∀ i, (ev u i).comp τ = (σ i).comp (ev u i)) ∧
      (reduce u).comp τ = ρ.comp (reduce u) := by
  let τ : Bnd K u →+* Bnd K u :=
    { toFun := fun x => ⟨fun i => σ i (ev u i x), by
        obtain ⟨C,h⟩ := x.2
        exact ⟨C,h.mono fun i e => by rw [hσ i]; exact e⟩⟩
      map_zero' := Subtype.ext (funext fun i => map_zero ((σ i).comp (ev u i)))
      map_one' := Subtype.ext (funext fun i => map_one ((σ i).comp (ev u i)))
      map_add' := fun _ _ => Subtype.ext (funext fun i => map_add ((σ i).comp (ev u i)) ..)
      map_mul' := fun _ _ => Subtype.ext (funext fun i => map_mul ((σ i).comp (ev u i)) ..) }
  refine ⟨τ, Ideal.Quotient.lift _ ((reduce u).comp τ) ?_, fun _ => rfl, rfl⟩
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change Tendsto (fun i => σ i (ev u i x)) (u : Filter I) (𝓝 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  unfold IsIsoMetric at hσ
  simp_rw [hσ]
  exact tendsto_zero_iff_norm_tendsto_zero.mp hx

open AlgebraicGeometry PSpace

private theorem normalized {E : EC K} (P : E.Pt) :
    ∃ v, P.Rep v ∧ (∀ j, ‖v j‖ ≤ 1) ∧ ∃ j, v j = 1 := by
  obtain ⟨v,hv⟩ := P.exists_rep
  obtain ⟨j,_,h⟩ := Finset.univ.exists_max_image (fun j => ‖v j‖) (by simp)
  have nz : v j ≠ 0 := by
    intro he
    have vz (k) : v k = 0 := by simpa [he] using h k (Finset.mem_univ _)
    have : (⊤ : Ideal K) ≤ ⊥ := by
      rw [←hv.plane.unimod]
      exact Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; simp [vz])
    simp at this
  refine ⟨_,hv.unit_smul (Units.mk0 ((v j)⁻¹) (inv_ne_zero nz)),fun k => ?_,
    j, inv_mul_cancel₀ nz⟩
  change ‖(v j)⁻¹ * v k‖ ≤ 1
  rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr nz),mul_one]
  exact h k (Finset.mem_univ _)

theorem lift {G : EC (Bnd K u)} (P : ∀ i, (G.map (ev u i)).Pt) :
    ∃ Q : G.Pt, ∀ i, Q.map (ev u i) = P i := by
  choose v hv hn h using fun i => normalized (P i)
  choose k hk using h
  let w (j) : Bnd K u := ⟨fun i => v i j,1,Eventually.of_forall fun i => hn i j⟩
  let a (j) : Bnd K u := ⟨fun i => if j = k i then 1 else 0,1,
    Eventually.of_forall fun i => by dsimp only; split <;> simp⟩
  have hw : Unimod w := by
    have eq : ∑ j, a j * w j = 1 := by
      apply ext
      intro i
      simp only [map_sum,map_mul,map_one]
      change ∑ j, (if j = k i then 1 else 0) * v i j = 1
      simp [hk]
    rw [Unimod,Ideal.eq_top_iff_one, ← eq]
    exact sum_mem (fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j,rfl⟩))
  have he : G.toProjective.Equation w := by
    rw [G.equation_eqn]
    apply ext
    intro i
    rw [← EC.eqn_map,map_zero,← EC.equation_eqn]
    exact (hv i).eqn
  refine ⟨G.mkPt w hw he,fun i => ?_⟩
  exact ((EC.Pt.rep_mkPt ..).map _).unique (hv i)

private theorem joint_aux {R S : Type} [CommRing R] [CommRing S] {G : EC R}
    (f : I → R →+* S) (hf : ∀ a b, (∀ i, f i a = f i b) → a = b)
    (P Q : G.Pt) (e : ∀ i, P.map (f i) = Q.map (f i)) : P = Q := by
  apply EC.Pt.val_injective
  apply jointly f hf
  intro i
  rw [← EC.Pt.val_map, ← EC.Pt.val_map, e i]


open TateModule (torMap)

open Function

private theorem label {n d : ℕ} (hd : 0 < d)
    {S T : Type} [AddCommGroup S] [AddCommGroup T] [Module (ZMod n) S] [Module (ZMod n) T]
    [Finite T] (bound : Nat.card T ≤ d)
    {X : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, Module (ZMod n) (X i)]
    (size : ∀ i, Nat.card (X i) = d)
    (π : S →ₗ[ZMod n] T) (f : ∀ i, S →ₗ[ZMod n] X i)
    (hs : ∀ x : ∀ i, X i, ∃ y, ∀ i, f i y = x i)
    (hπ : ∀ x y, π x = π y → ∀ᶠ i in (u : Filter I), f i x = f i y) :
    ∃ (g : T → S), (∀ x, π (g x) = x) ∧
      (∀ i, Bijective ((f i) ∘ g)) ∧
      (∀ᶠ i in (u : Filter I), ∀ x y, f i (g (x+y)) = f i (g x) + f i (g y)) := by
  have fin (i) : Finite (X i) := (Nat.card_pos_iff.mp (by rw [size]; exact hd)).2
  let e (i) : Fin d ≃ X i := by
    letI := Fintype.ofFinite (X i)
    exact (Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card,size])).symm
  choose a ha using fun j => hs (fun i => e i j)
  have hi : Injective (π ∘ a) := by
    intro j k h
    obtain ⟨i,eq⟩ := (hπ _ _ h).exists
    rw [ha,ha] at eq
    exact (e i).injective eq
  let b := Equiv.ofBijective _ ((Nat.bijective_iff_injective_and_card _).mpr
    ⟨hi,(Nat.card_le_card_of_injective _ hi).antisymm (by simpa using bound)⟩)
  let g := a ∘ b.symm
  have e₀ (x) : π (g x) = x := b.apply_symm_apply x
  refine ⟨g,e₀,fun i => ?_,?_⟩
  · rw [show (f i) ∘ g = (e i) ∘ b.symm from funext fun _ => ha ..]
    exact (e i).bijective.comp b.symm.bijective
  · refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    simp_rw [← map_add]
    exact hπ _ _ (by rw [map_add,e₀,e₀,e₀])

private theorem all_choice {J : I → Type} [∀ i, Nonempty (J i)] {P : ∀ i, J i → Prop}
    (h : ∀ j : ∀ i, J i, ∀ᶠ i in (u : Filter I), P i (j i)) :
    ∀ᶠ i in (u : Filter I), ∀ j, P i j := by
  have (i : I) : ∃ j, P i j → ∀ j, P i j := by
    by_cases hp : ∀ j, P i j
    · exact ⟨Classical.ofNonempty,fun _ => hp⟩
    push Not at hp
    exact ⟨_,fun e => False.elim (hp.choose_spec e)⟩
  choose j hj using this
  exact (h j).mono (fun i => hj i)

private theorem synchronize {n : ℕ} {T : Type} [AddCommGroup T]
    {X Y : I → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Module (ZMod n) (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module (ZMod n) (Y i)]
    (f : ∀ i, T → X i) (g : ∀ i, T → Y i)
    (bf : ∀ i, Bijective (f i)) (bg : ∀ i, Bijective (g i))
    (af : ∀ᶠ i in (u : Filter I), ∀ x y, f i (x+y) = f i x + f i y)
    (ag : ∀ᶠ i in (u : Filter I), ∀ x y, g i (x+y) = g i x + g i y)
    {J : I → Type} [∀ i, Nonempty (J i)]
    (s : ∀ i, J i → X i → X i) (t : ∀ i, J i → Y i → Y i)
    (hs : ∀ j : ∀ i, J i, ∃ ρ : T → T,
      (∀ᶠ i in (u : Filter I), ∀ x, f i (ρ x) = s i (j i) (f i x)) ∧
      (∀ᶠ i in (u : Filter I), ∀ x, g i (ρ x) = t i (j i) (g i x))) :
    ∀ᶠ i in (u : Filter I), ∃ e : X i ≃ₗ[ZMod n] Y i,
      ∀ j x, e (s i j x) = t i j (e x) := by
  have h : ∀ᶠ i in (u : Filter I), ∀ j, ∃ ρ : T → T,
      (∀ x, f i (ρ x) = s i j (f i x)) ∧ (∀ x, g i (ρ x) = t i j (g i x)) := by
    apply all_choice
    intro j
    obtain ⟨ρ,hf,hg⟩ := hs j
    exact (hf.and hg).mono fun _ he => ⟨ρ,he⟩
  filter_upwards [af,ag,h] with i h₁ h₂ hi
  let F : T ≃+ X i := { Equiv.ofBijective _ (bf i) with map_add' := h₁ }
  let G : T ≃+ Y i := { Equiv.ofBijective _ (bg i) with map_add' := h₂ }
  let E := F.symm.trans G
  let L := E.toAddMonoidHom.toZModLinearMap n
  refine ⟨LinearEquiv.ofBijective L E.bijective, fun j x => ?_⟩
  obtain ⟨ρ,d,r⟩ := hi j
  obtain ⟨y,rfl⟩ := F.surjective x
  have e : F (ρ y) = s i j (F y) := d y
  change G (F.symm _) = t i j (G (F.symm (F y)))
  rw [← e,F.symm_apply_apply,F.symm_apply_apply]
  exact r y

variable {n : ℕ}

def push {R S : Type} [CommRing R] [CommRing S] {E : EC R} {F : EC S}
    (f : R →+* S) (h : E.map f = F) : E.torsion n →ₗ[ZMod n] F.torsion n :=
  torMap _ (E.mapToPt f h)

theorem push_comm {R S : Type} [CommRing R] [CommRing S] {E : EC R} {F : EC S}
    (f : R →+* S) (h : E.map f = F)
    {σ : R →+* R} (e : E.map σ = E) {τ : S →+* S} (g : F.map τ = F)
    (c : f.comp σ = τ.comp f) (x : E.torsion n) :
    push f h (push σ e x) = push τ g (push f h x) := by
  apply Subtype.ext
  apply EC.Pt.val_injective
  change (x.val.val.map σ).map f = (x.val.val.map f).map τ
  rw [Scheme.pt.map_map,Scheme.pt.map_map,c]

private theorem push_iff {R S : Type} [CommRing R] [CommRing S] {E : EC R} {F : EC S}
    (f : R →+* S) (h : E.map f = F) (x y : E.torsion n) :
    push f h x = push f h y ↔ x.val.map f = y.val.map f := by
  subst F
  exact Subtype.ext_iff


variable (K) in
structure Setup where
  R : Type
  D : Type
  [ring : CommRing R]
  [target : CommRing D]
  [domain : IsDomain D]
  ev : I → R →+* K
  reduce : R →+* D
  const : K →+* R
  joint (x y) : (∀ i, ev i x = ev i y) → x = y
  away (x) : reduce x ≠ 0 → ∀ᶠ i in (u : Filter I), ev i x ≠ 0
  action (σ : I → K →+* K) : (∀ i, IsIsoMetric (σ i)) →
    ∃ (τ : R →+* R) (ρ : D →+* D),
      (∀ i, (ev i).comp τ = (σ i).comp (ev i)) ∧
      reduce.comp τ = ρ.comp reduce
  lift {G : EC R} (P : ∀ i, (G.map (ev i)).Pt) :
    ∃ Q : G.Pt, ∀ i, Q.map (ev i) = P i
  gather {x : I → K} {a : K} (h : Tendsto x (u : Filter I) (𝓝 a)) :
    ∃ z, (∀ i, ev i z = x i) ∧ reduce z = reduce (const a)

attribute [instance] Setup.ring Setup.target Setup.domain

theorem setup_nonempty : Nonempty (Setup K u) := by
  refine ⟨Bnd K u, StdField K u, ev u, reduce u, constants u, (fun _ _ => ext u),
    ?_, induce u, @lift I K _ u, ?_⟩
  · intro x hx
    obtain ⟨ε,pos,he⟩ := away u (fun z => hx (Ideal.Quotient.eq_zero_iff_mem.mpr z))
    exact he.mono (fun _ e => norm_pos_iff.mp (pos.trans_le e))
  · intro x a h
    exact ⟨⟨x,h.norm.isBoundedUnder_le⟩,fun i => rfl,
      Ideal.Quotient.eq.mpr (show Tendsto (fun i => x i-a) _ _ from by
        simpa using h.sub_const a)⟩

variable {u} (U : Setup K u)

theorem lift_tors {n : ℕ} {G : EC U.R} (x : ∀ i, (G.map (U.ev i)).torsion n) :
    ∃ y, ∀ i, push (U.ev i) (E := G) rfl y = x i := by
  obtain ⟨P,h⟩ := U.lift (fun i => (x i).1)
  have hP : n • P = 0 := by
    apply joint_aux U.ev U.joint
    intro i
    rw [EC.Pt.map_nsmul,h,EC.Pt.map_zero]
    exact (x i).2
  exact ⟨⟨P,hP⟩,fun i => Subtype.ext (h i)⟩

variable [CharZero K] [IsAlgClosed K]

private theorem label_curve (hn : 0 < n) (cc : CardTors n)
    (G : EC U.R) (H : EC U.D) (h : G.map U.reduce = H) :
    ∃ f : ∀ i, H.torsion n → (G.map (U.ev i)).torsion n,
      (∀ i, Bijective (f i)) ∧
      (∀ᶠ i in (u : Filter I), ∀ x y, f i (x+y) = f i x + f i y) ∧
      ∀ (σ : I → K →+* K) (τ : U.R →+* U.R) (ρ : U.D →+* U.D),
        (∀ i, (U.ev i).comp τ = (σ i).comp (U.ev i)) →
        U.reduce.comp τ = ρ.comp U.reduce →
        G.map τ = G →
        ∀ (s : ∀ i, (G.map (U.ev i)).map (σ i) = G.map (U.ev i)) (d : H.map ρ = H),
          (∀ᶠ i in (u : Filter I), ∀ x,
            f i (push ρ d x) = push (σ i) (s i) (f i x)) := by
  let om := U.reduce.comp U.const
  have : CharZero U.D := ⟨by
    intro a b hab
    apply (Nat.cast_injective (R := K))
    apply om.injective
    rwa [map_natCast,map_natCast]⟩
  obtain ⟨fin,bnd⟩ := cc.bound hn _ H
  have un : IsUnit (n : U.R) := by
    rw [← map_natCast U.const]
    exact (isUnit_iff_ne_zero.mpr (by exact_mod_cast hn.ne')).map _
  have agree (x y : G.torsion n) (e : push U.reduce h x = push U.reduce h y) :
      ∀ᶠ i in (u : Filter I), push (U.ev i) rfl x = push (U.ev i) rfl y := by
    obtain ⟨a,ha⟩ := EC.Pt.eq_of_nsmul_open x.val y.val un
      ((show n • x.val = 0 from x.2).trans (show n • y.val = 0 from y.2).symm)
    have nz := (ha _).mp ((push_iff _ h x y).mp e)
    have he := U.away a nz.ne_zero
    exact he.mono (fun i hi => (push_iff (U.ev i) rfl x y).mpr
      ((ha _).mpr (isUnit_iff_ne_zero.mpr hi)))
  obtain ⟨g,hg,b,ad⟩ := label u (pow_pos hn _) bnd (fun _ => cc _ _) (push U.reduce h)
    (fun i => push (U.ev i) rfl)
    (fun x => lift_tors U x) agree
  refine ⟨fun i => (push (U.ev i) (E := G) rfl) ∘ g,b,ad,fun σ τ ρ l r t s d => eventually_all.mpr fun x => ?_⟩
  have e : push U.reduce h (g (push ρ d x)) = push U.reduce h (push τ t (g x)) := by
    rw [hg, show push U.reduce h (push τ t (g x)) = push ρ d (push U.reduce h (g x)) from push_comm _ h t d r _,hg]
  exact (agree _ _ e).mono (fun i hi => hi.trans (push_comm _ rfl t (s i) (l i) _))

def Close (n : ℕ) (E F : EC K) : Prop :=
  ∃ e : E.torsion n ≃ₗ[ZMod n] F.torsion n,
    ∀ (σ : K →+* K) (_ : IsIsoMetric σ)
      (h : E.map σ = E) (g : F.map σ = F) (x : E.torsion n),
      e (push σ h x) = push σ g (e x)

omit [CharZero K] [IsAlgClosed K] in
private theorem joint_curve (E F : EC U.R) (h : ∀ i, E.map (U.ev i) = F.map (U.ev i)) :
    E = F := by
  ext <;> apply U.joint <;> intro i
  · exact congrArg (fun X : EC K => X.a₁) (h i)
  · exact congrArg (fun X : EC K => X.a₂) (h i)
  · exact congrArg (fun X : EC K => X.a₃) (h i)
  · exact congrArg (fun X : EC K => X.a₄) (h i)
  · exact congrArg (fun X : EC K => X.a₆) (h i)

private theorem setup_close (hn : 0 < n) (cc : CardTors n)
    (E F : EC U.R) (e : F.map U.reduce = E.map U.reduce) :
    ∀ᶠ i in (u : Filter I), Close n (E.map (U.ev i)) (F.map (U.ev i)) := by
  obtain ⟨f,bf,af,ef⟩ := label_curve U hn cc E _ rfl
  obtain ⟨g,bg,ag,eg⟩ := label_curve U hn cc F _ e
  let J i := {σ : K →+* K // IsIsoMetric σ ∧
      (E.map (U.ev i)).map σ = E.map (U.ev i) ∧ (F.map (U.ev i)).map σ = F.map (U.ev i)}
  have ne (i) : Nonempty (J i) := ⟨RingHom.id K, fun _ => rfl,rfl,rfl⟩
  refine (synchronize (n := n) u f g bf bg af ag
    (fun i (j : J i) x => push j.1 j.2.2.1 x)
    (fun i (j : J i) x => push j.1 j.2.2.2 x) ?_).mono ?_
  · intro j
    let σ i := (j i).1
    obtain ⟨τ,ρ,l,r⟩ := U.action σ (fun i => (j i).2.1)
    have fixed (G : EC U.R) (h : ∀ i, (G.map (U.ev i)).map (σ i) = G.map (U.ev i)) :
        G.map τ = G := by
      apply joint_curve U
      intro i
      rw [EC.map_map,l,← EC.map_map,h]
    have t := fixed E (fun i => (j i).2.2.1)
    have d : (E.map U.reduce).map ρ = E.map U.reduce := by
      rw [EC.map_map,← r,← EC.map_map,t]
    exact ⟨push ρ d,ef _ _ _ l r t _ d,
      eg _ _ _ l r (fixed F (fun i => (j i).2.2.2)) _ d⟩
  · rintro i ⟨φ,hφ⟩
    exact ⟨φ,fun σ m h g x => hφ ⟨σ,m,h,g⟩ x⟩

omit [CharZero K] [IsAlgClosed K] in
private theorem gather {E : EC K} {a b : K} (h : Short E a b)
    (w : I → K × K) (hw : Tendsto w (u : Filter I) (𝓝 (a,b)))
    (F : I → EC K) (hf : ∀ i, Short (F i) (w i).1 (w i).2) :
    ∃ G : EC U.R, (∀ i, G.map (U.ev i) = F i) ∧
      G.map U.reduce = (E.map U.const).map U.reduce := by
  rw [nhds_prod_eq] at hw
  obtain ⟨c,hc,ec⟩ := U.gather hw.fst
  obtain ⟨d,hd,ed⟩ := U.gather hw.snd
  have ht : Tendsto (fun i => dis (w i).1 (w i).2) (u : Filter I) (𝓝 (dis a b)) :=
    tendsto_const_nhds.mul ((hw.fst.pow 3).sub (hw.snd.pow 2))
  obtain ⟨z,hz,_⟩ := U.gather (ht.inv₀ h.unit.ne_zero)
  have eq : dis c d * z = 1 := by
    apply U.joint
    intro i
    rw [map_mul,hz,map_one,show U.ev i (dis c d) = dis (w i).1 (w i).2 by
      simp [dis,map_ofNat,hc,hd]]
    exact mul_inv_cancel₀ (hf i).unit.ne_zero
  obtain ⟨G,g⟩ := realize (IsUnit.of_mul_eq_one _ eq)
  refine ⟨G,fun i => (g.map _).unique ?_,(g.map _).unique ?_⟩
  · rw [hc,hd]; exact hf i
  rw [ec,ed]
  exact (h.map _).map _

/-- Local constancy at the given short curve. -/
theorem eventually_close (hn : 0 < n) (cc : CardTors n)
    {E : EC K} {a b : K} (h : Short E a b) :
    ∀ᶠ w : K × K in 𝓝 (a,b), ∀ F : EC K, Short F w.1 w.2 → Close n E F := by
  by_contra! hf
  obtain ⟨w,hw,bad⟩ := frequently_iff_seq_forall.mp hf
  choose F hF no using bad
  let u := Ultrafilter.of (atTop (α := ℕ))
  obtain ⟨U⟩ := setup_nonempty (K := K) u
  obtain ⟨G,l,e⟩ := gather U h (fun _ => (a,b)) tendsto_const_nhds _ (fun _ => h)
  obtain ⟨H,r,d⟩ := gather U h w (hw.mono_left (Ultrafilter.of_le _)) F hF
  obtain ⟨i,cl⟩ := (setup_close U hn cc G H (d.trans e.symm)).exists
  rw [l,r] at cl
  exact no i cl

end OAI.NumberTheory.Transcendence.Modularity.Switch.Nearby
