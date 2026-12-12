module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.InputData

/-!
# FlagInterpolation: ultraproduct tape calculus

See credits in the other files. Some existing similar vector API in `PadicSchanuel`,
here just a restatement of `matrixGerm` in slightly different form.

The surjectivity and compatibility lemmas can be used to interpret
data on germs via pointwise data. In particular note the equivalence
at fixed grid bounds `fuse_fits`, `exists_fuse`, `fuse_eq_iff`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Matrix Filter

variable {R Ω I J : Type*} {u : Ultrafilter Ω}

section Vectors

private def stick (x : I → R) : Matrix I Unit R := of (fun i _ => x i)

lemma fuseVec_apply (u : Ultrafilter Ω) (x : Ω → I → R) (i : I) :
    fuseVec u x i = seqGerm u (fun ω => x ω i) := rfl

lemma fuseVec_surjective (u : Ultrafilter Ω) :
    Function.Surjective (fuseVec u (R := R) (I := I)) := by
  intro y
  obtain ⟨x,h⟩ := matrixGerm_surjective u (stick y)
  exact ⟨fun ω i => x ω i (), funext fun i => congrArg (· i ()) h⟩

lemma fuseVec_eq [Finite I] {x y : Ω → I → R} : fuseVec u x = fuseVec u y ↔ x =ᶠ[u] y := by
  rw [funext_iff]
  simp_rw [fuseVec_apply,seqGerm,Germ.coe_eq,EventuallyEq]
  rw [← eventually_all]
  simp_rw [← funext_iff]

lemma fuseVec_mul [Semiring R] [Fintype I] (u : Ultrafilter Ω)
    (M : Ω → Matrix J I R) (x : Ω → I → R) :
    fuseVec u (fun ω => M ω *ᵥ x ω) = matrixGerm u M *ᵥ fuseVec u x :=
  funext fun i => congrArg (· i ()) (matrixGerm_mul u M (fun ω => stick (x ω)))

lemma fuseVec_zero [Zero R] (u : Ultrafilter Ω) : fuseVec u (R := R) (I := I) 0 = 0 := rfl

lemma fuseVec_add [Add R] (u : Ultrafilter Ω) (x y : Ω → I → R) :
    fuseVec u (fun ω => x ω + y ω) = fuseVec u x + fuseVec u y := rfl

end Vectors

variable [Field R]
variable {V V' : Ω → Submodule R (I → R)} {W : Ω → Submodule R (J → R)}
variable {x : Ω → I → R} {M : Ω → Matrix J I R}

section Spaces

variable [Finite I]

lemma fuseVec_mem : fuseVec u x ∈ fuseSpace u V ↔ ∀ᶠ ω in u, x ω ∈ V ω := by
  refine ⟨?_, fun h => ⟨x,rfl,h⟩⟩
  rintro ⟨y,e,h⟩
  filter_upwards [fuseVec_eq.mp e,h] with ω hω hy
  exact hω ▸ hy

lemma fuseSpace_le : fuseSpace u V ≤ fuseSpace u V' ↔ ∀ᶠ ω in u, V ω ≤ V' ω := by
  constructor
  · intro h
    by_contra he
    have hne : ∀ᶠ ω in u, ∃ a, a ∈ V ω ∧ a ∉ V' ω :=
      (Ultrafilter.eventually_not.mpr he).mono fun ω e => by
        change ¬ (∀ ⦃a⦄, a ∈ V ω → a ∈ V' ω) at e
        simpa only [not_forall, exists_prop] using e
    obtain ⟨a,ha⟩ := hne.choice
    exact Ultrafilter.eventually_not.mp (eventually_and.mp ha).2
      (fuseVec_mem.mp (h (fuseVec_mem.mpr (eventually_and.mp ha).1)))
  · rintro h _ ⟨a,rfl,ha⟩
    exact fuseVec_mem.mpr ((h.and ha).mono fun _ hi => hi.1 hi.2)

lemma fuseSpace_eq : fuseSpace u V = fuseSpace u V' ↔ V =ᶠ[u] V' := by
  rw [le_antisymm_iff, fuseSpace_le, fuseSpace_le, ← eventually_and]
  exact eventually_congr (Eventually.of_forall fun _ => le_antisymm_iff.symm)

lemma fuseSpace_inf :
    fuseSpace u (fun ω => V ω ⊓ V' ω) = fuseSpace u V ⊓ fuseSpace u V' := by
  ext a; obtain ⟨x,rfl⟩ := fuseVec_surjective u a
  rw [Submodule.mem_inf,fuseVec_mem,fuseVec_mem,fuseVec_mem]
  exact eventually_and

lemma fuseSpace_top : fuseSpace u (I := I) (R := R) (fun _ => ⊤) = ⊤ := by
  ext a; obtain ⟨x,rfl⟩ := fuseVec_surjective u a
  simp [fuseVec_mem]

lemma fuseSpace_bot : fuseSpace u (I := I) (R := R) (fun _ => ⊥) = ⊥ := by
  ext a; obtain ⟨x,rfl⟩ := fuseVec_surjective u a
  rw [fuseVec_mem,Submodule.mem_bot,← fuseVec_zero u,fuseVec_eq]
  rfl

lemma fuseSpace_sup :
    fuseSpace u (fun ω => V ω ⊔ V' ω) = fuseSpace u V ⊔ fuseSpace u V' := by
  apply le_antisymm
  · rintro _ ⟨x,rfl,h⟩
    simp only [Submodule.mem_sup] at h
    obtain ⟨y,hy⟩ := h.choice
    obtain ⟨h₁,h₂⟩ := eventually_and.mp hy
    obtain ⟨z,hz⟩ := h₂.choice
    refine Submodule.mem_sup.mpr
      ⟨_, fuseVec_mem.mpr h₁, _, fuseVec_mem.mpr (eventually_and.mp hz).1, ?_⟩
    rw [← fuseVec_add,fuseVec_eq]
    exact (eventually_and.mp hz).2
  · exact sup_le
      (fuseSpace_le.mpr (Eventually.of_forall fun _ => le_sup_left))
      (fuseSpace_le.mpr (Eventually.of_forall fun _ => le_sup_right))

lemma fuseSpace_pair [Finite J] :
    fuseSpace u (fun ω => pairSpace (V ω) (W ω)) =
      pairSpace (fuseSpace u V) (fuseSpace u W) := by
  ext a; obtain ⟨z,rfl⟩ := fuseVec_surjective u a
  rw [mem_pairSpace, fuseVec_mem]
  change _ ↔ fuseVec u (fun ω => z ω ∘ _) ∈ _ ∧ fuseVec u (fun ω => z ω ∘ _) ∈ _
  rw [fuseVec_mem,fuseVec_mem]
  exact eventually_and

end Spaces

section Maps
variable [Fintype I] [Finite J]

lemma fuseSpace_comap :
    fuseSpace u (fun ω => (W ω).comap (M ω).mulVecLin) =
      (fuseSpace u W).comap (matrixGerm u M).mulVecLin := by
  ext a; obtain ⟨x,rfl⟩ := fuseVec_surjective u a
  rw [fuseVec_mem,Submodule.mem_comap,mulVecLin_apply,← fuseVec_mul,fuseVec_mem]
  rfl

lemma fuseSpace_map :
    fuseSpace u (fun ω => (V ω).map (M ω).mulVecLin) =
      (fuseSpace u V).map (matrixGerm u M).mulVecLin := by
  apply le_antisymm
  · rintro _ ⟨y,rfl,hy⟩
    change (∀ᶠ ω in u, ∃ x, x ∈ V ω ∧ M ω *ᵥ x = y ω) at hy
    obtain ⟨x,hx⟩ := hy.choice
    refine ⟨fuseVec u x, fuseVec_mem.mpr (eventually_and.mp hx).1, ?_⟩
    rw [mulVecLin_apply,← fuseVec_mul,fuseVec_eq]
    exact (eventually_and.mp hx).2
  · rw [Submodule.map_le_iff_le_comap,← fuseSpace_comap,fuseSpace_le]
    exact Eventually.of_forall fun _ => Submodule.map_le_iff_le_comap.mp le_rfl

lemma fuseSpace_range :
    fuseSpace u (fun ω => (M ω).mulVecLin.range) =
      (matrixGerm u M).mulVecLin.range := by
  simp_rw [← Submodule.map_top]
  rw [fuseSpace_map,fuseSpace_top]

lemma fuseSpace_ker :
    fuseSpace u (fun ω => (M ω).mulVecLin.ker) =
      (matrixGerm u M).mulVecLin.ker := by
  unfold LinearMap.ker
  rw [fuseSpace_comap,fuseSpace_bot]

lemma inj_flicker :
    Function.Injective (matrixGerm u M).mulVecLin ↔
      ∀ᶠ ω in u, Function.Injective (M ω).mulVecLin := by
  simp_rw [← LinearMap.ker_eq_bot]
  rw [← fuseSpace_ker,← fuseSpace_bot,fuseSpace_eq]
  rfl

lemma surj_flicker :
    Function.Surjective (matrixGerm u M).mulVecLin ↔
      ∀ᶠ ω in u, Function.Surjective (M ω).mulVecLin := by
  simp_rw [← LinearMap.range_eq_top]
  rw [← fuseSpace_range,← fuseSpace_top,fuseSpace_eq]
  rfl

lemma fuseSpace_span (u : Ultrafilter Ω) (x : Ω → I → J → R) :
    fuseSpace u (fun ω => Submodule.span R (Set.range (x ω))) =
      Submodule.span (UltraGerm u R) (Set.range fun i => fuseVec u (fun ω => x ω i)) := by
  have := fuseSpace_range (u := u) (M := fun ω => of fun j i => x ω i j)
  simp only [Matrix.range_mulVecLin] at this
  exact this

end Maps

section Dimension
variable [Finite I]

private lemma represent (Y : Submodule (UltraGerm u R) (I → UltraGerm u R)) :
    ∃ V, fuseSpace u V = Y ∧
      ∀ᶠ ω in u, Module.finrank R (V ω) = Module.finrank (UltraGerm u R) Y := by
  let e := (Module.finBasis (UltraGerm u R) Y).equivFun.symm
  let l := Y.subtype.comp e.toLinearMap
  obtain ⟨M,h⟩ := matrixGerm_surjective u (LinearMap.toMatrix' l)
  have eq : (matrixGerm u M).mulVecLin = l := by
    rw [h]; exact Matrix.toLin'_toMatrix' _
  have hi : Function.Injective (matrixGerm u M).mulVecLin := by
    rw [eq]; exact Y.subtype_injective.comp e.injective
  refine ⟨fun ω => (M ω).mulVecLin.range, ?_, ?_⟩
  · rw [fuseSpace_range,eq]
    simp [l, LinearMap.range_comp]
  · filter_upwards [inj_flicker.mp hi] with ω hω
    rw [LinearMap.finrank_range_of_inj hω, Module.finrank_pi, Fintype.card_fin]

lemma fuseSpace_surjective (u : Ultrafilter Ω) :
    Function.Surjective (fuseSpace u (R := R) (I := I)) :=
  fun Y => let ⟨_,h,_⟩ := represent Y; ⟨_,h⟩

lemma finrank_fuseSpace (u : Ultrafilter Ω) (V : Ω → Submodule R (I → R)) :
    ∀ᶠ ω in u, Module.finrank R (V ω) = Module.finrank (UltraGerm u R) (fuseSpace u V) := by
  obtain ⟨_,eq,h⟩ := represent (fuseSpace u V)
  filter_upwards [h, fuseSpace_eq.mp eq] with ω hω eω
  rwa [← eω]

end Dimension

section Units

variable [Fintype I] [DecidableEq I] {A : Ω → Matrix I I R}

lemma isUnit_flicker : IsUnit (matrixGerm u A) ↔ ∀ᶠ ω in u, IsUnit (A ω) := by
  simp_rw [← Matrix.mulVec_surjective_iff_isUnit]
  exact surj_flicker

private lemma inv_z {B : Matrix I I R} (hb : ¬ IsUnit B) : B⁻¹ = 0 :=
  Matrix.nonsing_inv_apply_not_isUnit _ (hb ∘ B.isUnit_iff_isUnit_det.mpr)

lemma flicker_inv (u : Ultrafilter Ω) (A : Ω → Matrix I I R) :
    matrixGerm u (fun ω => (A ω)⁻¹) = (matrixGerm u A)⁻¹ := by
  by_cases h : IsUnit (matrixGerm u A)
  · refine (Matrix.inv_eq_right_inv ?_).symm
    rw [← matrixGerm_mul, ← matrixGerm_one u,matrixGerm_eq]
    exact (isUnit_flicker.mp h).mono fun _ hω => matR hω
  · rw [inv_z h, ← matrixGerm_zero u, matrixGerm_eq]
    exact (Ultrafilter.eventually_not.mpr (mt isUnit_flicker.mpr h)).mono fun _ hω => inv_z hω

end Units

/-! ### Tapes -/

variable {F F' : Ω → Tape R I} {G : Ω → Tape R J} {d : I → ℤ} {N : ℕ}

section Finite

variable [Finite I]

lemma fuse_le (h : ∀ᶠ ω in u, F ω ≤ F' ω) : fuse u F ≤ fuse u F' :=
  fun p => fuseSpace_le.mpr (h.mono fun _ hω => hω p)

lemma fuse_congr (h : F =ᶠ[u] F') : fuse u F = fuse u F' :=
  funext fun p => fuseSpace_eq.mpr (h.mono fun _ hω => congrFun hω p)

lemma fuse_inf : fuse u (fun ω => F ω ⊓ F' ω) = fuse u F ⊓ fuse u F' :=
  funext fun _ => fuseSpace_inf

lemma fuse_sup : fuse u (fun ω => F ω ⊔ F' ω) = fuse u F ⊔ fuse u F' :=
  funext fun _ => fuseSpace_sup

lemma fuse_pair [Finite J] :
    fuse u (fun ω => pairTape (F ω) (G ω)) = pairTape (fuse u F) (fuse u G) :=
  funext fun _ => fuseSpace_pair

lemma fuse_std (u : Ultrafilter Ω) (d : I → ℤ) :
    fuse u (fun _ => std (R := R) d) = std d := by
  ext p a; obtain ⟨x,rfl⟩ := fuseVec_surjective u a
  simp only [fuse,fuseVec_mem,mem_std,fuseVec_apply,eventually_all]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  exact Germ.coe_eq.symm

lemma fuse_fits (h : ∀ᶠ ω in u, Fits N (F ω)) : Fits N (fuse u F) where
  anti := fun _ _ hp => fuseSpace_le.mpr (h.mono fun _ hω => hω.anti hp)
  lo := by
    rw [fuse,← fuseSpace_top, fuseSpace_eq]
    exact h.mono fun _ hω => hω.lo
  hi := by
    rw [fuse,← fuseSpace_bot, fuseSpace_eq]
    exact h.mono fun _ hω => hω.hi

end Finite

lemma fuse_push [Fintype I] [Finite J] :
    fuse u (fun ω => push (M ω) (F ω)) = push (matrixGerm u M) (fuse u F) :=
  funext fun _ => fuseSpace_map

lemma fuse_pull [Fintype I] [Finite J] :
    fuse u (fun ω => pull (M ω) (G ω)) = pull (matrixGerm u M) (fuse u G) :=
  funext fun _ => fuseSpace_comap

lemma fuse_maps [Fintype I] [Finite J] (h : ∀ᶠ ω in u, Maps (F ω) (G ω) (M ω)) :
    Maps (fuse u F) (fuse u G) (matrixGerm u M) := by
  rw [← push_le,← fuse_push]
  exact fuse_le (h.mono fun _ hω => push_le.mpr hω)

lemma fuse_maps_iff [Fintype I] [Finite J] (hf : ∀ᶠ ω in u, Fits N (F ω))
    (hg : ∀ᶠ ω in u, Fits N (G ω)) :
    Maps (fuse u F) (fuse u G) (matrixGerm u M) ↔ ∀ᶠ ω in u, Maps (F ω) (G ω) (M ω) := by
  refine ⟨fun h => ?_, fuse_maps⟩
  rw [← push_le, ← fuse_push] at h
  have ht : ∀ᶠ ω in u, ∀ p ∈ Finset.Ioc (-(N:ℤ)) N, push (M ω) (F ω) p ≤ G ω p :=
    (eventually_all_finset _).mpr fun p _ => fuseSpace_le.mp (h p)
  filter_upwards [hf,hg,ht] with ω f g t
  rw [← push_le]; intro p
  rcases le_or_gt p (-(N:ℤ)) with hp | hp
  · rw [g.top hp]; exact le_top
  rcases lt_or_ge (N:ℤ) p with hp' | hp'
  · rw [push,f.bot hp',Submodule.map_bot]; exact bot_le
  exact t p (Finset.mem_Ioc.mpr ⟨hp,hp'⟩)

lemma fuse_le_iff [Finite I] (hf : ∀ᶠ ω in u, Fits N (F ω))
    (hf' : ∀ᶠ ω in u, Fits N (F' ω)) :
    fuse u F ≤ fuse u F' ↔ ∀ᶠ ω in u, F ω ≤ F' ω := by
  classical
  let := Fintype.ofFinite I
  simpa only [matrixGerm_one,maps_one_iff] using fuse_maps_iff (M := fun _ => 1) hf hf'

lemma fuse_eq_iff [Finite I] (hf : ∀ᶠ ω in u, Fits N (F ω))
    (hf' : ∀ᶠ ω in u, Fits N (F' ω)) :
    fuse u F = fuse u F' ↔ F =ᶠ[u] F' := by
  rw [le_antisymm_iff, fuse_le_iff hf hf', fuse_le_iff hf' hf, ← eventually_and]
  exact eventually_congr (Eventually.of_forall fun _ => le_antisymm_iff.symm)

section Frames

variable [Fintype I] [DecidableEq I] {A : Ω → Matrix I I R}

lemma fuse_shows (h : ∀ᶠ ω in u, Shows (F ω) d (A ω)) :
    Shows (fuse u F) d (matrixGerm u A) where
  unit := isUnit_flicker.mpr (h.mono fun _ hω => hω.unit)
  eq := by
    rw [← fuse_std u, ← fuse_push]
    exact fuse_congr (h.mono fun _ hω => hω.eq)

lemma fuse_shows_iff (hf : ∀ᶠ ω in u, Fits N (F ω)) :
    Shows (fuse u F) d (matrixGerm u A) ↔ ∀ᶠ ω in u, Shows (F ω) d (A ω) := by
  refine ⟨fun h => ?_, fuse_shows⟩
  have hd := h.fits_iff.mp (fuse_fits hf)
  have hu := isUnit_flicker.mp h.unit
  have heq := h.eq
  rw [← fuse_std u, ← fuse_push, fuse_eq_iff (hu.mono fun _ => hd.fits.push) hf] at heq
  exact (hu.and heq).mono fun _ hi => ⟨hi.1,hi.2⟩

end Frames

variable [Finite I]

lemma ht_fuse (hf : ∀ᶠ ω in u, Fits N (F ω)) :
    ∀ᶠ ω in u, ht (F ω) = ht (fuse u F) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨d,B,h⟩ := exists_shows (fuse_fits hf).finite
  obtain ⟨A,rfl⟩ := matrixGerm_surjective u B
  exact ((fuse_shows_iff hf).mp h).mono fun _ hω => hω.ht.trans h.ht.symm

lemma exists_fuse {T : Tape (UltraGerm u R) I} (ht : Fits N T) :
    ∃ F, fuse u F = T ∧ ∀ ω, Fits N (F ω) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨d,B,h⟩ := exists_shows ht.finite
  obtain ⟨A,rfl⟩ := matrixGerm_surjective u B
  have hd : Fits N (std (R := R) d) := (h.fits_iff.mp ht).fits
  refine ⟨fun ω => if IsUnit (A ω) then push (A ω) (std d) else std d, ?_, ?_⟩
  · rw [← h.eq, ← fuse_std u, ← fuse_push]
    exact fuse_congr ((isUnit_flicker.mp h.unit).mono fun _ hω => ite_eq_left hω)
  · intro ω
    dsimp only
    split
    · exact hd.push (by assumption)
    · exact hd

lemma finite_degree : {d : I → ℤ | InScale N d}.Finite :=
  Set.Finite.pi' fun _ => Set.finite_Icc (-(N:ℤ)) (N:ℤ)

lemma freeze_degree {d : Ω → I → ℤ} (h : ∀ᶠ ω in u, InScale N (d ω)) :
    ∃ e, InScale N e ∧ ∀ᶠ ω in u, d ω = e :=
  (Ultrafilter.eventually_exists_mem_iff (P := fun e ω => d ω = e) finite_degree).mp
    (h.mono fun ω hω => ⟨d ω, hω, rfl⟩)

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
