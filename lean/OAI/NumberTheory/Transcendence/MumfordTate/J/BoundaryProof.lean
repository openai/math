module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.Symbolic
public import OAI.NumberTheory.Transcendence.MumfordTate.J.BoundaryFiniteness
public import OAI.NumberTheory.Transcendence.ACF.Spread

/-! # Good reduction for covers at effectively large primes -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Arith.Local ACF Effective ACF.Spread

namespace Cover

variable [Logic] [EnumQbar]

theorem FinitenessToolkit.assemblyStep : FinitenessToolkit where
  can := by
    eff_intro' n G c hc j
    eff_search
    · obtain ⟨d,a,h⟩ := hc.iso.monicCert j
      exact ⟨⟨d,a⟩,h⟩
    · eff
    eff_intro da
    eff_apply can_semi_of_decide
    eff_apply (Closed.decide (algebraMap qbar ℂ))
    unfold MonicCert
    acf_eff

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}

/-! ## Generic properties -/

lemma generic_emb (h : c.Good) {K : Type} [Field K] [IsAlgClosed K] (ι : qbar →+* K) :
    c.IsoSize K (c.Z ℂ).ncard := by
  obtain ⟨_,hn⟩ := exists_rep_finData n
  have : Eff G := Can.of_enumerate (by eff) _
  have : Eff c := Can.of_enumerate (by eff) _
  let P (w : World) := c.IsoSize w.K (c.Z ℂ).ncard
  have hp : Can (describe P) := by acf_eff
  exact (Closed.emb P ι hp).mp ⟨h.iso,rfl⟩

lemma generic (h : c.Good) : c.GenericGood where
  good := h
  isogeny K _ _ _ := (generic_emb h (IsAlgClosed.lift (R := ℚ)
    (S := qbar) (M := K)).toRingHom).1
  bijOn_Z ι := by
    have hk := generic_emb h ι
    have hq := generic_emb h (RingHom.id qbar)
    let f := GeneralLinearGroup.map (n := Fin c.m) ι
    have hinj : Function.Injective f := GLmap_injective _ ι.injective
    have hm : Set.MapsTo f (c.Z qbar) _ := fun _ => hq.1.map_mem_Z ι
    refine ⟨hm, hinj.injOn, (Set.eq_of_subset_of_ncard_le
      (Set.image_subset_iff.mpr hm) ?_ hk.1.finite).ge⟩
    rw [Set.ncard_image_of_injective _ hinj, hk.2,hq.2]

/-! ## Integral preimages -/

open MvPolynomial

omit [Logic] [EnumQbar] in
lemma MonicCert.padic {j d a} (h : c.MonicCert j d a) (hgood : c.Good)
    {p : Nat.Primes} {y} (hy : y ∈ c.H.pts (Qpbar p)) :
    glEntries y j ^ d +
      ∑ i, aeval (glEntries (c.q y)) (a i) * glEntries y j ^ (i : ℕ) = 0 := by
  let f := stdEmbBar p
  apply f.injective
  rw [map_zero, map_add, map_sum, map_pow]
  have e := h _ (c.H.map_mem f hy)
  rw [(hgood.isHom_Qpbar p).q_map f hy, glEntries_map, glEntries_map] at e
  have e' i : f (aeval (glEntries (c.q y)) (a i)) =
      aeval (f ∘ glEntries (c.q y)) (a i) :=
    comp_aeval_apply _ ({ toRingHom := f, commutes' := by simp } : _ →ₐ[ℚ] _) _
  simp only [map_mul,map_pow,e']
  exact e

local macro "BASE " n:ident g:ident c:ident h:ident ", " b:term : term =>
  `(ALL ($n:ident : Type) [DecidableEq $n] [Fintype $n] [ERep $n],
    finData $n ⟶ₑ INPUT ($g:ident : Model $n) ($c:ident : Cover $g) ($h:ident : ($c).Good), $b)

omit [Logic] [EnumQbar] in
lemma large_integral [FinitenessToolkit] :
    Can (BASE n G c _h, large (fun p _ => ∀ y ∈ c.H.pts (Qpbar p), IsInt (c.q y) → IsInt y)) := by
  eff_intro' n G c h
  eff_apply mono (fun p _ => ∀ j, ∀ y ∈ c.H.pts (Qpbar p),
    IsInt (c.q y) → ‖glEntries y j‖ ≤ 1)
  · exact fun p _ hp y hy hi => isInt_iff.mpr fun j => hp j y hy hi
  eff_apply large_finite
  · eff
  eff_intro j
  eff_obtain da hda := FinitenessToolkit.can n G c h j
  any_goals try eff
  eff_apply mono (fun p _ => ∀ i, ∀ x : _ → Qpbar p,
    (∀ j, ‖x j‖ ≤ 1) → ‖aeval x (da.2 i)‖ ≤ 1)
  · exact fun p _ hp y hy hi => root_norm (fun i => hp i _ hi.norm_le) (hda.padic h hy)
  eff_apply large_finite
  · eff
  eff_intro i
  eff_apply large_aeval_rat
  eff

/-! ## Indexing the kernel -/

abbrev Index (c : Cover G) := Σ k, Fin k → GL (Fin c.m) qbar

def names (w : World) (u : Index c) (i : Fin u.1) := w.gl (u.2 i)

def Named (u : Index c) (w : World) : Prop :=
  c.IsoSize w.K u.1 ∧ Set.range (names w u) = c.Z w.K ∧ Function.Injective (names w u)

lemma exists_named (h : c.Good) : ∃ u : Index c, Named u World.alg := by
  have hq := (generic h).isogeny qbar
  let := hq.finite.fintype
  let k := (c.Z qbar).ncard
  let e : Fin k ≃ (c.Z qbar) := (Fintype.equivFinOfCardEq
    (Set.fintypeCard_eq_ncard _)).symm
  let u : Index c := ⟨k, Subtype.val ∘ e⟩
  have he : names World.alg u = Subtype.val ∘ e := funext fun i => World.gl_alg _
  refine ⟨u,⟨hq,rfl⟩, ?_⟩
  rw [he]
  exact ⟨by simp, Subtype.val_injective.comp e.injective⟩

omit [EnumQbar] in
lemma describeNamed :
    Can (BASE n G c _h, INPUT u : Index c, describe (Named u)) := by
  unfold Named names
  acf_eff

lemma findIndex :
    Can (BASE n G c _h, FIND u : Index c, Named u World.alg) := by
  eff_intro' n G c h
  eff_search
  · exact exists_named h
  · eff
  eff_intro u
  eff_apply can_semi_of_decide
  eff_apply (Closed.decide (RingHom.id qbar))
  eff_apply describeNamed n G c h u World.alg
  all_goals eff

lemma list_Z :
    Can (BASE n G c _h, FIND l : List (GL (Fin c.m) qbar), ∀ z, z ∈ l ↔ z ∈ c.Z qbar) := by
  eff_intro' n G c h
  eff_obtain u hu := findIndex n G c h
  any_goals try eff
  eff_use List.ofFn u.2
  · eff
  intro z
  have e : names World.alg u = u.2 := funext fun i => World.gl_alg _
  have hr : Set.range u.2 = c.Z qbar := e ▸ hu.2.1
  rw [← hr,List.mem_ofFn]
  rfl

/-- If the enumeration works upstairs and in the residue world,
reduction is a bijection on the kernels provided enumerated points
are integral. -/
lemma modGood_of_named (h : c.Good) {p : Nat.Primes} {ι : Emb p} {u : Index c}
    (hq : Named u (World.emb ι)) (hr : Named u (World.residue p ι)) (hk : u.1 < p.val)
    (hi : ∀ y ∈ c.H.pts (Qpbar p), IsInt (c.q y) → IsInt y) :
    c.ModGood p where
  toGenericGood := generic h
  iso := hr.1.1
  card := lt_of_eq_of_lt hr.1.2 hk
  integral := hi
  reduce_Z := by
    let f : Fin u.1 → GL (Fin c.m) (Qpbar p) := names (World.emb ι) u
    let g : Fin u.1 → GL (Fin c.m) (kbar p) := names (World.residue p ι) u
    have hf : Set.range f = c.Z (Qpbar p) := hq.2.1
    have hg : Set.range g = c.Z (kbar p) := hr.2.1
    have he i : reduceGL p (f i) = g i := by
      have hx : f i ∈ c.Z (Qpbar p) := hf ▸ Set.mem_range_self i
      have hix := hi _ hx.1 (hx.2.symm ▸ isInt_one)
      have e : f i = GeneralLinearGroup.map ι (u.2 i) := World.gl_emb ..
      rw [e]
      exact (World.gl_residue (e ▸ hix)).symm
    rw [← hf, ← hg]
    refine ⟨by rintro _ ⟨i,rfl⟩; exact ⟨i,(he i).symm⟩, ?_, ?_⟩
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ h'
      rw [he,he] at h'
      exact congrArg f (hr.2.2 h')
    · rintro _ ⟨i,rfl⟩
      exact ⟨_, Set.mem_range_self i, he i⟩

lemma spread [FinitenessToolkit] :
    Can (BASE n G c _h, FIND b : ℕ, ∀ p : Nat.Primes, b < p.val → c.ModGood p) := by
  eff_intro' n G c h
  eff_obtain u hu := findIndex n G c h
  any_goals try eff
  eff_obtain b hb := large_integral n G c h
  any_goals try eff
  eff_have hp := describeNamed n G c h u
  any_goals try eff
  have hc : Named u World.complex := (Closed.emb _ (RingHom.id qbar) hp.can).mpr hu
  eff_obtain d hd := Closed.spread (Named u)
  · eff_apply hp
  eff_use max u.1 (max b d)
  · eff
  · intro p hp'
    simp only [max_lt_iff] at hp'
    let ι : Emb p := (IsAlgClosed.lift (R := ℚ)).toRingHom
    exact modGood_of_named h ((Closed.emb _ ι hp.can).mp hc)
      ((hd p hp'.2.2 ι).mp hc) hp'.1 (hb p hp'.2.1 ι)

end Cover

theorem BoundaryToolkit.assemblyStep [Logic] [EnumQbar] [Cover.FinitenessToolkit] :
    BoundaryToolkit where
  generic := Cover.generic
  list_Z := Cover.list_Z
  spread := Cover.spread

end OAI.NumberTheory.Transcendence.MumfordTate.J
