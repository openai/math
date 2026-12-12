module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.FlagsRegular

/-! Orbit geometry in any flag chart. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Flags

open Groups Matrix Exponential.Siegel Set

attribute [local instance high] Groups.zariski

variable {g : ℕ} {R : Type} [CommRing R] [Algebra ℂ R] [Preaffine R]
  [ChartRing R] [RegularAdd R] [RegularNeg R] [RegularMul R]

/-- On an open of the inputs where the flag action lands in the chart,
a Zariski dense subset suffices for density of output. -/
theorem act_mem_zClosure {X : Type} [Preaffine X] {a : X → GLFlag g} {x : X → Flag g R}
    (ha : Regular a) (hx : Regular x) {s : Set X} {t : Set (Flag g R)}
    (h : ∀ p ∈ s, Admissible (a p) (x p) → act (a p) (x p) ∈ t)
    {p : X} (hp : p ∈ zClosure s) (had : Admissible (a p) (x p)) :
    act (a p) (x p) ∈ zClosure t := by
  refine mem_closure_iff.mpr fun u hu hm => ?_
  obtain ⟨q,⟨hd,hq⟩,hs⟩ := mem_closure_iff.mp hp _ (zOpen_act ha hx hu) ⟨had,hm⟩
  exact ⟨_,hq,h q hs hd⟩

variable {H : Subgroup (GLFlag g)}

theorem zIrreducible_orbit (hH : ZIrreducible (H : Set (GLFlag g)))
    {a : GLFlag g} {x : Flag g R} (hne : (orbit a H x).Nonempty) :
    ZIrreducible (orbit a H x) := by
  refine ⟨hne, ?_⟩
  rintro u v hu hv ⟨_,⟨b,hb,db,rfl⟩,hub⟩ ⟨_,⟨c,hc,dc,rfl⟩,hvc⟩
  have f (s : Set (Flag g R)) (hs : IsOpen s) :
      ZOpen {t | Admissible (a*t) x ∧ act (a*t) x ∈ s} :=
    zOpen_act (regular_const.mul regular_id) regular_const hs
  obtain ⟨t,ht,⟨dt,hu⟩,_,hv⟩ := hH.nonempty_inter (f u hu) (f v hv)
    ⟨b,hb,db,hub⟩ ⟨c,hc,dc,hvc⟩
  exact ⟨_,⟨t,ht,dt,rfl⟩,hu,hv⟩

variable [Affine R]

theorem zConstructible_orbit (hH : ZClosed (H : Set (GLFlag g)))
    (a : GLFlag g) (x : Flag g R) :
    ZConstructible (orbit a H x) := by
  have h : ZClosed ({p : GLFlag g × Flag g R | p.1 ∈ H} ∩
      {p | Admissible (a*p.1) x ∧ act (a*p.1) x = p.2}) :=
    (hH.preimage regular_fst).inter
      (zClosed_act (regular_const.mul regular_fst) regular_const regular_snd)
  convert h.zConstructible.image regular_snd using 1
  ext; simp [orbit]

omit [Affine R] [Preaffine R] [ChartRing R] [RegularAdd R] [RegularNeg R] [RegularMul R] in
theorem mem_orbit_iff {a b : GLFlag g} (hb : b ∈ H) {x y : Flag g R}
    (d : Admissible (a*b*a⁻¹) y) :
    act (a*b*a⁻¹) y ∈ orbit a H x ↔ y ∈ orbit a H x := by
  constructor
  · rintro ⟨h,hh,dh,e⟩
    have t := d.inv
    rw [← e] at t
    refine ⟨_,H.mul_mem (H.inv_mem hb) hh, ?_⟩
    rw [show a*(b⁻¹*h) = (a*b*a⁻¹)⁻¹*(a*h) by simp [mul_assoc]]
    obtain ⟨dp,ep⟩ := act_comp dh t
    exact ⟨dp,by rw [ep,e,act_inv d]⟩
  · rintro ⟨h,hh,dh,rfl⟩
    refine ⟨_,H.mul_mem hb hh,?_⟩
    rw [show a*(b*h) = a*b*a⁻¹*(a*h) by simp [mul_assoc]]
    exact act_comp dh d

theorem isLocallyClosed_orbit (hH : ZClosed (H : Set (GLFlag g)))
    (a : GLFlag g) (x : Flag g R) :
    IsLocallyClosed (orbit a H x) := by
  let o := orbit a H x
  let t := zClosure o
  obtain ⟨u,hu,sub,dense⟩ := (zConstructible_orbit hH a x).exists_relative_dense_open
    (t := t) subset_zClosure subset_rfl
  let v (b : GLFlag g) := {y | Admissible (a*b*a⁻¹) y ∧ act (a*b*a⁻¹) y ∈ u}
  refine ⟨⋃ b ∈ H, v b, t,
    isOpen_iUnion fun _ => isOpen_iUnion fun _ => zOpen_act regular_const regular_id hu,
    isClosed_closure, Set.ext fun y => ?_⟩
  constructor
  · intro hy
    have hty := subset_zClosure hy
    refine ⟨?_,hty⟩
    obtain ⟨z,_,hz⟩ := mem_closure_iff.mp (dense hty) univ isOpen_univ trivial
    obtain ⟨c,hc,dc,rfl⟩ := sub hz
    obtain ⟨b,hb,db,rfl⟩ := hy
    apply mem_iUnion₂.mpr
    have eq : a*(c*b⁻¹)*a⁻¹*(a*b) = a*c := by simp [mul_assoc]
    have d : Admissible (a*(c*b⁻¹)*a⁻¹*(a*b)) x := by rwa [eq]
    exact ⟨_, H.mul_mem hc (H.inv_mem hb), (admissible_mul db).mp d,
      by rw [← act_mul d db, eq]; exact hz.2⟩
  · rintro ⟨h,hy⟩
    obtain ⟨b,hb,d,ha⟩ := mem_iUnion₂.mp h
    refine (mem_orbit_iff hb d).mp (sub ⟨?_,ha⟩)
    exact act_mem_zClosure regular_const regular_id
      (fun _ hz dz => (mem_orbit_iff hb dz).mpr hz) hy d

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Flags
