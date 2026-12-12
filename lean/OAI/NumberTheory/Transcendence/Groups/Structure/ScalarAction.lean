module

public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
public import OAI.NumberTheory.Transcendence.Groups.RSys.RectField
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MonoReader
import OAI.NumberTheory.Transcendence.Groups.Structure.Radical
import OAI.NumberTheory.Transcendence.Groups.Group.Word

/-!
# Scalar action from conjugation-invariant tests

A space of operators is determined on a test subspace by its restriction to a
distinguished invariant subspace. A group element acting trivially on the
invariant subspace and moving a test vector forces every operator in the space
to act by a scalar on the test subspace.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Groups.ScalarAction

open Matrix

variable {e : Type} [Fintype e] [DecidableEq e]

/-- An irreducible (or zero) piece H with trivial quotient in a particularly
rigid kind of extension. We insist on absence of fixed vectors. -/
public structure IsRigiditySubspace (s : Set (GL e ℂ)) (H : Submodule ℂ (e → ℂ)) : Prop where
  trivialQuot (g) : g ∈ s → ∀ x, g.val *ᵥ x - x ∈ H
  essential (L : Submodule ℂ (e → ℂ)) : L ≠ ⊥ →
    (∀ g ∈ s, ∀ x ∈ L, g.val *ᵥ x ∈ L) → H ≤ L
  noFixed (x) : (∀ g ∈ s, g.val *ᵥ x = x) → x = 0

/-- A conjugation-invariant operator space whose restriction to `H` determines its
restriction to `D`. The subspace `D` may be an arbitrary line. -/
public structure StableOperatorSpace (s : Set (GL e ℂ)) (H D : Submodule ℂ (e → ℂ))
    (T : Submodule ℂ (Matrix e e ℂ)) : Prop where
  id : 1 ∈ T
  conj (g) : g ∈ s → ∀ M ∈ T, g.val * M * g⁻¹.val ∈ T
  calibrate (M) : M ∈ T → (∀ x ∈ H, M *ᵥ x = 0) → ∀ x ∈ D, M *ᵥ x = 0

variable {H D : Submodule ℂ (e → ℂ)} {s : Set (GL e ℂ)} {G : Subgroup (GL e ℂ)}
  {T : Submodule ℂ (Matrix e e ℂ)}

/-! ## A translation from the unipotent radical -/

lemma IsRigiditySubspace.of_zSubgroupClosure (h : IsRigiditySubspace s H) : IsRigiditySubspace (zSubgroupClosure s) H where
  trivialQuot := by
    have z : ZClosed {g : GL e ℂ | ∀ x, g.val *ᵥ x - x ∈ H} :=
      zClosed_setOf_forall fun _ =>
        ((regular_units_val.matrix_mulVec regular_const).sub regular_const).vPi.zClosed_mem _
    intro g hg
    refine zSubgroupClosure_subset z (fun x => by simp) ?_ hg
    rintro _ ⟨f, hf, i, hi, rfl⟩ x
    rw [Units.val_mul, ← mulVec_mulVec]
    simpa only [sub_add_sub_cancel] using H.add_mem (h.trivialQuot f hf (i.val *ᵥ x)) (hi x)
  essential L nz stable := h.essential L nz fun _ hg =>
    stable _ (subset_zSubgroupClosure s hg)
  noFixed x hx := h.noFixed x fun _ hg => hx _ (subset_zSubgroupClosure s hg)

lemma StableOperatorSpace.of_zSubgroupClosure (h : StableOperatorSpace s H D T) : StableOperatorSpace (zSubgroupClosure s) H D T where
  id := h.id
  calibrate := h.calibrate
  conj := by
    have z : ZClosed {g : GL e ℂ | ∀ M ∈ T, g.val * M * g⁻¹.val ∈ T} :=
      zClosed_setOf_forall fun _ => zClosed_setOf_forall fun _ =>
        ((regular_units_val.mul regular_const).mul
          regular_id'.inv.units_val).vMatrix.zClosed_mem _
    intro g hg
    refine zSubgroupClosure_subset z (fun M hM => by simpa) ?_ hg
    rintro _ ⟨f, hf, i, hi, rfl⟩ M hM
    simpa only [_root_.mul_inv_rev, Units.val_mul, mul_assoc] using h.conj f hf _ (hi M hM)

lemma IsRigiditySubspace.exists_unipotentRadical_moves_point [StructureTheory] (z : ZClosed (G : Set (GL e ℂ)))
    (h : IsRigiditySubspace G H) {d : e → ℂ} (hd : d ∉ H) :
    ∃ u ∈ G, u.val *ᵥ d ≠ d ∧ ∀ x ∈ H, u.val *ᵥ x = x := by
  let U := unipotentRadical G
  have le : U ≤ G := unipotentRadical_le _
  have nontrivial : Nontrivial (e → ℂ) :=
    ⟨⟨d,0, fun e => hd (e.symm ▸ H.zero_mem)⟩⟩
  have fix : H ≤ fixedMod (tautRep U) ⊥ := by
    obtain ⟨v, vn, hv⟩ := z.theory.radical_unipotent.exists_fixed_taut z.theory.radical_closed
    refine h.essential _ (fun e => vn ?_) ?_
    · have a := (mem_fixedMod_bot _).mpr hv
      exact e.le a
    · have b := repStable_fixedMod le z.theory.radical_normal (repStable_bot (tautRep G))
      exact fun g hg _ hx => b ⟨g,hg⟩ hx
  have key (u) (hu : u ∈ U) (x) (hx : x ∈ H) : u.val *ᵥ x = x :=
    (mem_fixedMod_bot _).mp (fix hx) ⟨u,hu⟩
  obtain ⟨L, levi, _⟩ := z.theory.exists_levi (definedOver_complex _)
  have stable : RepStable (tautRep L) H := by
    intro g x hx
    change g.val.val *ᵥ _ ∈ _
    simpa using H.add_mem (h.trivialQuot _ (levi.le g.prop) x) hx
  obtain ⟨w, wd, wt⟩ := levi.reductive.exists_fixed_mod (coeffRegular_taut L)
    stable d (fun g => h.trivialQuot _ (levi.le g.prop) d)
  obtain ⟨g,hg,hgw⟩ : ∃ g ∈ G, g.val *ᵥ w ≠ w := by
    by_contra! hc
    rw [h.noFixed w hc] at wd
    exact hd (by simpa using wd)
  obtain ⟨g,gl,u,hu,rfl⟩ := levi.mul g hg
  refine ⟨u, le hu, fun ud => hgw ?_, key _ hu⟩
  have uw := key u hu _ wd
  rw [mulVec_sub, ud, sub_left_inj] at uw
  rw [Units.val_mul, ← mulVec_mulVec, uw]
  exact wt ⟨g,gl⟩

/-- A subspace containing the orbit of any nonzero vector contains the distinguished subspace. -/
lemma IsRigiditySubspace.le_of_orbit_subset (h : IsRigiditySubspace G H) (L : Submodule ℂ (e → ℂ)) {x} (hx : x ≠ 0)
    (hL : ∀ g ∈ G, g.val *ᵥ x ∈ L) :
    H ≤ L := by
  let J : Submodule ℂ (e → ℂ) := {
    carrier := {y | ∀ g ∈ G, g.val *ᵥ y ∈ L}
    zero_mem' := fun _ _ => by simp
    add_mem' := fun h k g hg => by rw [mulVec_add]; exact L.add_mem (h g hg) (k g hg)
    smul_mem' := fun c _ h g hg => by rw [mulVec_smul]; exact L.smul_mem _ (h g hg) }
  have nz : J ≠ ⊥ := fun e => hx (e.le (show x ∈ J from hL))
  have sub : J ≤ L := fun y hy => by simpa using hy 1 G.one_mem
  refine le_trans (h.essential _ nz ?_) sub
  intro g hg y hy f hf
  rw [mulVec_mulVec]
  exact hy (f*g) (G.mul_mem hf hg)

/-- Vanishing on one nonzero orbit gives vanishing on the distinguished subspace. -/
lemma IsRigiditySubspace.eq_zero_on_subspace_of_orbit (h : IsRigiditySubspace G H) (A : Matrix e e ℂ) {x} (hx : x ≠ 0)
    (ha : ∀ g ∈ G, A *ᵥ g.val *ᵥ x = 0) :
    ∀ v ∈ H, A *ᵥ v = 0 :=
  fun _ hv => h.le_of_orbit_subset (LinearMap.ker A.mulVecLin) hx ha hv

/-- Schur’s lemma applied to an operator intertwining one nonzero orbit. -/
lemma IsRigiditySubspace.actsByScalar_of_orbit_intertwining (h : IsRigiditySubspace G H) {M : Matrix e e ℂ} {x y : e → ℂ}
    (hx : x ∈ H) (hn : x ≠ 0) (hy : y ∈ H)
    (orbit : ∀ g ∈ G, M *ᵥ g.val *ᵥ x = g.val *ᵥ y) :
    ∃ c : ℂ, ∀ v ∈ H, M *ᵥ v = c • v := by
  have stable : H ≤ H.comap M.mulVecLin := by
    refine h.le_of_orbit_subset _ hn (fun g hg => ?_)
    change M *ᵥ _ ∈ H
    rw [orbit g hg]
    simpa using H.add_mem (h.trivialQuot _ hg y) hy
  let A : Module.End ℂ H := M.mulVecLin.restrict (fun _ hv => stable hv)
  have : Nontrivial H := ⟨⟨⟨x,hx⟩, 0, fun e => hn (congrArg Subtype.val e)⟩⟩
  obtain ⟨c,hc⟩ := A.exists_eigenvalue
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  have nz : v.val ≠ 0 := fun e => hv.2 (Subtype.ext e)
  have eig : M *ᵥ v.val = c • v.val := congrArg Subtype.val hv.apply_eq_smul
  refine ⟨c, ?_⟩
  suffices hz : ∀ w ∈ H, (M - c • 1) *ᵥ w = 0 by
    simpa only [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] using hz
  refine h.eq_zero_on_subspace_of_orbit _ nz (fun g hg => ?_)
  rw [sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_smul, ← eig]
  suffices hz : (M * g.val - g.val * M) *ᵥ v.val = 0 by
    simpa only [sub_mulVec, ← mulVec_mulVec] using hz
  refine h.eq_zero_on_subspace_of_orbit _ hn (fun f hf => ?_) _ v.prop
  rw [sub_mulVec, ← mulVec_mulVec, mulVec_mulVec x g.val f.val, ← Units.val_mul,
    orbit _ (G.mul_mem hg hf), ← mulVec_mulVec _ g.val M, orbit _ hf, Units.val_mul,
    ← mulVec_mulVec, sub_self]

/-! ## Rigidity via conjugation and Schur’s lemma -/

lemma StableOperatorSpace.commutator_and_sandwich_mem (t : StableOperatorSpace G H D T) {M} (hM : M ∈ T) {A : Matrix e e ℂ}
    {u} (hu : u ∈ G) (e : u.val = 1 + A) (nil : A * A = 0) :
    M * A - A * M ∈ T ∧ A * M * A ∈ T := by
  have inv : u⁻¹.val = 1 - A := by
    have i : u.val * (1 - A) = 1 := by rw [e]; noncomm_ring [nil]
    calc
      _ = u⁻¹.val * 1 := by rw [mul_one]
      _ = 1 - A := by nth_rw 1 [← i]; rw [← mul_assoc, Units.inv_mul, one_mul]
  have p := t.conj u hu M hM
  have q := t.conj u⁻¹ (G.inv_mem hu) M hM
  rw [e, inv] at p
  rw [inv_inv, e, inv] at q
  have diff : (2 : ℂ) • (M * A - A * M) ∈ T := by
    convert T.sub_mem q p using 1
    rw [two_smul]
    noncomm_ring
  have w := T.smul_mem ((2 : ℂ)⁻¹) diff
  rw [inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at w
  refine ⟨w, ?_⟩
  convert T.sub_mem (T.sub_mem hM w) p using 1
  noncomm_ring

variable {N : Matrix e e ℂ}

/-- Conjugated translation `g(1+N)g⁻¹` has linear part `gN`. -/
lemma StableOperatorSpace.conj_commutator_and_sandwich_mem (t : StableOperatorSpace G H D T) (h : IsRigiditySubspace G H) {M} (hM : M ∈ T)
    {u} (hu : u ∈ G) (add : u.val = 1 + N)
    (into : ∀ x, N *ᵥ x ∈ H) (ann : ∀ x ∈ H, N *ᵥ x = 0) {g} (hg : g ∈ G) :
    M * (g.val * N) - (g.val * N) * M ∈ T ∧ (g.val * N) * M * (g.val * N) ∈ T := by
  have cancel (f) (hf : f ∈ G) : N * f.val = N := by
    refine ext_of_mulVec_single fun i => ?_
    rw [← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub]
    exact ann _ (h.trivialQuot _ hf _)
  apply t.commutator_and_sandwich_mem hM (G.mul_mem (G.mul_mem hg hu) (G.inv_mem hg))
  · rw [Units.val_mul, Units.val_mul, add, mul_add, mul_one, add_mul, Units.mul_inv,
      mul_assoc, cancel _ (G.inv_mem hg)]
  · have nil : N * N = 0 := by
      refine ext_of_mulVec_single fun i => ?_
      rw [← mulVec_mulVec, ann _ (into _), zero_mulVec]
    rw [mul_assoc, ← mul_assoc N, cancel _ hg, nil, mul_zero]

lemma StableOperatorSpace.actsByScalar_of_translation (t : StableOperatorSpace G H D T) (h : IsRigiditySubspace G H) {M} (hM : M ∈ T)
    {u} (hu : u ∈ G) (add : u.val = 1 + N)
    (into : ∀ x, N *ᵥ x ∈ H) (ann : ∀ x ∈ H, N *ᵥ x = 0)
    {d} (hd : d ∈ D) (nz : N *ᵥ d ≠ 0) :
    ∃ c : ℂ, ∀ v ∈ D, M *ᵥ v = c • v := by
  -- Calibrate double bracket, then drop the leading g.
  have zero : ∀ v ∈ H, (N * M) *ᵥ v = 0 := by
    refine h.eq_zero_on_subspace_of_orbit _ nz (fun g hg => ?_)
    have b := (t.conj_commutator_and_sandwich_mem h hM hu add into ann hg).2
    have c := t.calibrate _ b (fun v hv => by
      rw [← mulVec_mulVec, ← mulVec_mulVec v, ann _ hv, mulVec_zero, mulVec_zero]) _ hd
    replace c := congrArg g⁻¹.val.mulVec c
    simp only [← mul_assoc, mulVec_mulVec, Units.inv_mul, one_mul, mulVec_zero] at c ⊢
    exact c
  -- Calibrate single bracket (now that it kills H).
  have orbit (g) (hg : g ∈ G) :
      M *ᵥ g.val *ᵥ N *ᵥ d = g.val *ᵥ N *ᵥ M *ᵥ d := by
    have b := (t.conj_commutator_and_sandwich_mem h hM hu add into ann hg).1
    rw [← sub_eq_zero, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      ← sub_mulVec]
    refine t.calibrate _ ?_ ?_ _ hd
    · rwa [mul_assoc]
    · intro v hv
      rw [sub_mulVec, ← mulVec_mulVec, ann _ hv, mul_assoc, ← mulVec_mulVec v,
        zero _ hv, mulVec_zero, mulVec_zero, sub_zero]
  obtain ⟨c, hc⟩ := h.actsByScalar_of_orbit_intertwining (into _) nz (into _) orbit
  have b := t.calibrate _ (T.sub_mem hM (T.smul_mem c t.id))
  simp only [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at b
  exact ⟨c, b hc⟩

/-- Every operator in the test space acts by a scalar on `D` when `D` is outside `H`. -/
public theorem actsByScalar_of_not_le [StructureTheory] (h : IsRigiditySubspace s H) (t : StableOperatorSpace s H D T)
    (ex : ¬ D ≤ H) (M) (hM : M ∈ T) :
    ∃ c : ℂ, ∀ v ∈ D, M *ᵥ v = c • v := by
  obtain ⟨d,hd,out⟩ := Set.not_subset.mp ex
  obtain ⟨u,hu,nfix,fix⟩ := h.of_zSubgroupClosure.exists_unipotentRadical_moves_point (zClosed_zSubgroupClosure s) out
  refine t.of_zSubgroupClosure.actsByScalar_of_translation h.of_zSubgroupClosure hM hu (N := u.val - 1) (by abel) ?_ ?_ hd ?_
  · intro x
    rw [sub_mulVec, one_mulVec]
    exact h.of_zSubgroupClosure.trivialQuot _ hu _
  · intro x hx
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    exact fix _ hx
  · rw [sub_mulVec, one_mulVec]
    exact sub_ne_zero.mpr nfix

/-! ## From sharp variation to the distinguished invariant subspace -/

/-- A pairing invariant under the primal action gives the required invariant
subspace in the dual action when the dual has sharp variation. -/
public theorem isRigiditySubspace_dotPerp {α : Type} (m : α → GL e ℂ)
    (V : Submodule ℂ (e → ℂ)) (B : Matrix e e ℂ)
    (sharp : MumfordTate.M.SharpVariation (fun g => (glDual (m g)).toLin.toLinearEquiv))
    (fix : ∀ g, ∀ x ∈ V, (m g).val *ᵥ x = x)
    (pair : ∀ g, (m g).valᵀ * B * (m g).val = B)
    (ker : ∀ x, B *ᵥ x = 0 → x ∈ V) :
    IsRigiditySubspace (Set.range (glDual ∘ m)) (dotPerp V) := by
  obtain ⟨p, ⟨f, hf⟩, sep⟩ := sharp
  let d (g) := (glDual (m g)).val
  change ∀ y, f y = 0 → d p *ᵥ y = y at hf
  change ∀ x, (∀ g, d p *ᵥ d g *ᵥ x = d g *ᵥ x) → x = 0 at sep
  refine ⟨?_, ?essential, ?fixed⟩
  · rintro _ ⟨g, rfl⟩ x
    refine mem_dotPerp.mpr (fun y hy => ?_)
    have i := dotProduct_glDual_mulVec (m g) x y
    rw [fix g _ hy] at i
    rw [sub_dotProduct, sub_eq_zero]
    exact i
  case fixed =>
    intro x hx
    have eq (g) : d g *ᵥ x = x := hx _ ⟨g,rfl⟩
    exact sep _ fun g => by rw [eq, eq]
  case essential =>
    intro L hn stable
    have act g : MatStable (d g) L := stable _ ⟨g,rfl⟩
    -- Rank-one variation lands entirely in L.
    obtain ⟨z, hz, nz⟩ : ∃ z ∈ L, f z ≠ 0 := by
      by_contra! c
      exact hn (eq_bot_iff.mpr fun x hx => sep x fun g => hf _ (c _ (act g hx)))
    have var (x) : d p *ᵥ x - x ∈ L := by
      let w := (f x / f z) • z
      have hw : w ∈ L := L.smul_mem _ hz
      have eq := hf (x - w) (by
        dsimp only [w]
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ nz, sub_self])
      rw [mulVec_sub, sub_eq_sub_iff_sub_eq_sub] at eq
      rw [eq]
      exact L.sub_mem (act p hw) hw

    -- Thus the primal test element is identity on ann(L).
    have step (y) (hy : y ∈ dotPerp L) : (m p).val *ᵥ y = y := by
      have stable' : MatStable (m p).val (dotPerp L) :=
        (act p).dotPerp_dual
      have q (x) : x ⬝ᵥ y = x ⬝ᵥ (m p).val *ᵥ y := by
        have b := mem_dotPerp.mp (stable' hy) _ (var x)
        rw [dotProduct_comm, sub_dotProduct, sub_eq_zero] at b
        exact (dotProduct_glDual_mulVec (m p) x y).symm.trans b
      ext i
      simpa using (q (Pi.single i 1)).symm
    -- B(ann L) accordingly invisible to the tested conjugates.
    have intertwine (g) (x) : d g *ᵥ B *ᵥ x = B *ᵥ (m g).val *ᵥ x := by
      rw [mulVec_mulVec, mulVec_mulVec]
      have eq := congrArg (d g * ·) (pair g)
      have inv : d g * (m g).valᵀ = 1 := (glDual (m g)).mul_inv
      rw [← mul_assoc, ← mul_assoc, inv, one_mul] at eq
      rw [eq]
    rw [← dotPerp_dotPerp L, dotPerp_le_iff]
    intro x hx
    refine ker x (sep _ (fun g => ?_))
    rw [intertwine g, intertwine p, step ((m g).val *ᵥ x) ((act g).dotPerp_dual hx)]

end OAI.NumberTheory.Transcendence.Groups.ScalarAction
