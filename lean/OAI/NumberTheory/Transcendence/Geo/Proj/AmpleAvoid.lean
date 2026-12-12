module

public import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers

/-!
# Finite avoidance

If X has an ample line bundle then every finite subset of an open U
fits inside an affine open in U. More precisely we can take a D(s),
for a section s of a sufficiently high twist of an arbitrary line bundle.
-/

public section

open AlgebraicGeometry Filter CategoryTheory

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X : Scheme.{0}} {L : X.Line} {s t : X.Raw} {U : X.Opens} {x : X}

theorem isAffineOpen_unitOpen_add (hs : L.Reg s) (ht : L.Reg t)
    (ha : IsAffineOpen (X.unitOpen s)) (hb : IsAffineOpen (X.unitOpen t)) :
    IsAffineOpen (X.unitOpen (s+t)) := by
  let V := X.unitOpen (s+t)
  let u : X.Rawˣ := unitize (s+t)
  have hu : L.RegOn V u.val := ((hs.add ht).regOn _).unitize
    (fun _ => Scheme.isUnit_of_mem_unitOpen)
  have hf := hu.frame_iff'.mp (hs.regOn _)
  have hg := hu.frame_iff'.mp (ht.regOn _)
  have e : hf.sectionOf + hg.sectionOf = 1 := by
    refine X.germOs_ext fun x hx => ?_
    rw [map_add, hf.germOs_sectionOf, hg.germOs_sectionOf, map_one,
      ← Pi.add_apply, ← mul_add, Pi.mul_apply]
    have h : u.val x = (s+t) x := unitize_apply (Scheme.isUnit_of_mem_unitOpen hx)
    rw [← h, ← Pi.mul_apply, Units.inv_mul]
    rfl
  apply isAffineOpen_of_isAffineOpen_basicOpen V {hf.sectionOf, hg.sectionOf}
  · apply (Ideal.eq_top_iff_one _).mpr
    rw [← e]
    exact add_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  · rintro _ (rfl | rfl)
    · rw [← hf.unitOpen_eq, Scheme.unitOpen_mul, Scheme.unitOpen_coe_unit,
        top_inf_eq, inf_comm]
      exact (hs.add ht).isAffineOpen_inf ha
    · rw [← hg.unitOpen_eq, Scheme.unitOpen_mul, Scheme.unitOpen_coe_unit,
        top_inf_eq, inf_comm]
      exact (hs.add ht).isAffineOpen_inf hb

theorem Reg.unitOpen_add_le (hs : L.Reg s) (ht : L.Reg t) :
    X.unitOpen (s+t) ≤ X.unitOpen s ⊔ X.unitOpen t := by
  intro x hx
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add
    (show IsUnit (s x + t x) from Scheme.isUnit_of_mem_unitOpen hx)).imp
      hs.mem_unitOpen.mpr ht.mem_unitOpen.mpr

theorem Reg.mem_unitOpen_add (hs : L.Reg s) (ht : L.Reg t)
    (hx : x ∈ X.unitOpen s) (hn : x ∉ X.unitOpen t) :
    x ∈ X.unitOpen (s+t) := by
  apply (hs.add ht).mem_unitOpen.mpr
  have hu : IsUnit (s x + t x + -t x) := by
    rw [add_neg_cancel_right]; exact Scheme.isUnit_of_mem_unitOpen hx
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hu).resolve_right
    (fun h => hn (ht.mem_unitOpen.mpr (by simpa using h.neg)))

theorem IsAmple.eventually_avoid_finset (h : L.IsAmple)
    (M : X.Line) {S : Finset X} (hS : ∀ x ∈ S, x ∈ U) :
    ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L^n * M).Reg s ∧ IsAffineOpen (X.unitOpen s) ∧
      (∀ x ∈ S, x ∈ X.unitOpen s) ∧ X.unitOpen s ≤ U := by
  classical
  induction S using Finset.strongInductionOn generalizing U with
  | _ S ih =>
    by_cases h' : ∃ x ∈ S, ∃ y ∈ S, y ≠ x ∧ x ⤳ y
    · obtain ⟨x, hx, y, hy, hne, hxy⟩ := h'
      filter_upwards [ih _ (Finset.erase_ssubset hx)
        (fun _ hz => hS _ (Finset.erase_subset _ _ hz))] with n hn
      obtain ⟨s, hs, ha, hm, hi⟩ := hn
      refine ⟨s, hs, ha, fun z hz => ?_, hi⟩
      by_cases e : z = x
      · subst z
        exact hxy.mem_open (X.unitOpen s).isOpen (hm y (Finset.mem_erase.mpr ⟨hne,hy⟩))
      · exact hm z (Finset.mem_erase.mpr ⟨e,hz⟩)
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · refine Eventually.of_forall fun n => ⟨0, reg_zero _, ?_⟩
      simp [isAffineOpen_bot]
    let U' : X.Opens := ⟨U \ closure {x}, U.isOpen.sdiff isClosed_closure⟩
    let V : X.Opens :=
      ⟨U \ (⋃ y ∈ S.erase x, closure {y}), U.isOpen.sdiff
        ((S.erase x).finite_toSet.isClosed_biUnion (fun _ _ => isClosed_closure))⟩
    have hxv : x ∈ V := by
      refine ⟨hS x hx, fun hm => ?_⟩
      obtain ⟨y, hy, hyx⟩ := Set.mem_iUnion₂.mp hm
      obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
      exact h' ⟨y, hy, x, hx, hne.symm, specializes_iff_mem_closure.mpr hyx⟩
    have hu (y) (hy : y ∈ S.erase x) : y ∈ U' := by
      obtain ⟨hne, hy⟩ := Finset.mem_erase.mp hy
      exact ⟨hS y hy, fun hxy => h' ⟨x,hx,y,hy,hne,specializes_iff_mem_closure.mpr hxy⟩⟩
    obtain ⟨W, hxw, haw, hiw, hw⟩ := h.exists_eventually_unitOpen M hxv
    filter_upwards [ih _ (Finset.erase_ssubset hx) hu, hw] with n h₁ h₂
    obtain ⟨s, hs, ha, hm, hi⟩ := h₁
    obtain ⟨t, ht, rfl⟩ := h₂
    refine ⟨s+t, hs.add ht, isAffineOpen_unitOpen_add hs ht ha haw,
      fun y hy => ?_, (hs.unitOpen_add_le ht).trans
        (sup_le (fun _ hz => (hi hz).1) (fun _ hz => (hiw hz).1))⟩
    by_cases e : y = x
    · rw [add_comm, e]
      exact ht.mem_unitOpen_add hs hxw
        (fun h => (hi h).2 (subset_closure rfl))
    · have hye := Finset.mem_erase.mpr ⟨e,hy⟩
      exact hs.mem_unitOpen_add ht (hm y hye) (fun h => (hiw h).2
        (Set.mem_iUnion₂.mpr ⟨y,hye,subset_closure rfl⟩))

theorem IsAmple.eventually_avoid (h : L.IsAmple)
    {S : Set X} (hf : S.Finite) (hS : S ⊆ U) :
    ∀ᶠ n : ℕ in atTop, ∃ s : X.Raw, (L^n).Reg s ∧ IsAffineOpen (X.unitOpen s) ∧
      S ⊆ X.unitOpen s ∧ X.unitOpen s ≤ U := by
  filter_upwards [h.eventually_avoid_finset 1
    (fun _ hx => hS (hf.mem_toFinset.mp hx))] with n hn
  obtain ⟨s, hs, ha, hm, hi⟩ := hn
  rw [mul_one] at hs
  exact ⟨s, hs, ha, fun _ hx => hm _ (hf.mem_toFinset.mpr hx), hi⟩

theorem IsAmple.exists_affine_finite (h : L.IsAmple) {S : Set X} (hf : S.Finite) (hS : S ⊆ U) :
    ∃ V : X.Opens, IsAffineOpen V ∧ S ⊆ V ∧ V ≤ U :=
  let ⟨_, _, _, ha, hm, hi⟩ := (h.eventually_avoid hf hS).exists
  ⟨_, ha, hm, hi⟩

end OAI.NumberTheory.Transcendence.LineBundle

namespace AlgebraicGeometry

variable {X Y : Scheme.{0}} {U : X.Opens}

theorem IsQuasiProjective.exists_affine_finite (f : X ⟶ Y) [IsQuasiProjective f] [IsAffine Y]
    {S : Set X} (hf : S.Finite) (hS : S ⊆ U) :
    ∃ V : X.Opens, IsAffineOpen V ∧ S ⊆ V ∧ V ≤ U :=
  let ⟨_, h⟩ := exists_isAmple f
  h.exists_affine_finite hf hS

theorem IsProjective.exists_affine_finite (f : X ⟶ Y) [IsProjective f] [IsAffine Y]
    {S : Set X} (hf : S.Finite) (hS : S ⊆ U) :
    ∃ V : X.Opens, IsAffineOpen V ∧ S ⊆ V ∧ V ≤ U :=
  let ⟨_, h⟩ := exists_isAmple f
  h.exists_affine_finite hf hS

end AlgebraicGeometry
