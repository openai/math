module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Ray

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

/-! Primitive characters. -/

variable {K : Type} [Field K] [NumberField K]

variable {A : Type*} [AddCommGroup A]
variable {q : D K →+ A} {F G : D K} {x y : Kˣ}

/-- Primitive ray character, phrased for arbitrary target. -/
structure Primary (F : D K) (q : D K →+ A) : Prop where
  nn : 0 ≤ F
  respects : Respects F q
  witness : ∀ v ∈ F.bad, ∃ x : Kˣ,
    Near (F-v.atom) x ∧ Away F.bad (divisor (x : K)) ∧ q (divisor (x : K)) ≠ 0

lemma Respects.units (h : Respects F q)
    (hx : Away F.bad (divisor (x : K)))
    (close : ∀ v ∈ F.bad, v.Halo (F v) ((y : K)-x)) :
    q (divisor (y : K)) = q (divisor (x : K)) := by
  have t : Tight F.bad 0 x := fun v hv ↦ ⟨x.ne_zero,hx v hv⟩
  rw [← sub_eq_zero,← map_sub,← divisor_div y.ne_zero x.ne_zero,← Units.val_div_eq_div_val]
  apply h
  rw [Units.val_div_eq_div_val]
  exact t.near_div (fun v hv ↦ by simpa using close v hv)

omit [NumberField K] in
lemma D.atom_le {v : V K} (h : 0 ≤ F) (hv : v ∈ F.bad) : v.atom ≤ F :=
  (v.atom_le h).mpr (D.mem_bad.mp hv)

lemma Primary.integral (h : Primary F q) {v : V K} (hv : v ∈ F.bad) :
    ∃ u : Kˣ, Tight F.bad 0 u ∧ (u : K) ∈ D.lat 0 ∧
      (u : K)-1 ∈ D.lat (F-v.atom) ∧ q (divisor (u : K)) ≠ 0 := by
  obtain ⟨x,n,a,ne⟩ := h.witness v hv
  obtain ⟨u,t,le,close⟩ := approximate_tight (t := F.bad) (J := 0) (a := fun _ ↦ (x : K))
    (fun w hw ↦ ⟨x.ne_zero,a w hw⟩) F
  have hu := (lat_iff u.ne_zero).mpr le
  refine ⟨u,t,hu,V.lat.mpr (fun w ↦ ?_),by rwa [h.respects.units a close]⟩
  have l := sub_le_self F v.atom_nn
  by_cases hw : w ∈ D.bad (F-v.atom)
  · exact (n.close (fun w hw ↦ (close w (D.bad_mono l hw)).mono (l w))) w hw
  exact ((V.lat.mp hu w).sub w.one_at.halo).mono (not_lt.mp (mt D.mem_bad.mpr hw))

private lemma lower {v : V K} (hv : v ∈ F.bad)
    (kills : ∀ x : Kˣ, Near (F-v.atom) x → Away F.bad (divisor (x : K)) →
      q (divisor (x : K)) = 0) :
    ∃ q', Respects (F-v.atom) q' ∧ ∀ I, Away F.bad I → q' I = q I := by
  set G := F - v.atom
  have other {w : V K} (hw : w ∈ F.bad) (hne : v ≠ w) : w ∈ G.bad := by
    simpa [G,V.atom_apply,hne] using hw
  by_cases inG : v ∈ G.bad
  · exact ⟨q, fun x n ↦ kills x n (n.away.mono fun w hw ↦ by
      by_cases h : v = w
      · exact h ▸ inG
      exact other hw h),fun _ _ ↦ rfl⟩
  obtain ⟨u,near,a,_⟩ := (Away.atom inG).neg.move F.bad
  have one : divisor (u : K) v = 1 := by
    have := a v hv
    simp [V.atom_apply] at this
    omega
  let f : D K →+ D K :=
    { toFun := fun I ↦ I - I v • divisor (u : K)
      map_zero' := by simp
      map_add' := by intros; rw [Finsupp.add_apply,add_smul]; abel }
  refine ⟨q.comp f, fun x n ↦ ?_, fun I h ↦ ?_⟩
  · let b := divisor (x : K) v
    let y := x / u^b
    have ny : Near G y := by simpa [y] using n.div (near.zpow b)
    have eq : divisor (y : K) = divisor (x : K) - b • divisor (u : K) := by
      rw [show (y : K) = (x : K) / (u : K)^b by simp [y],
        divisor_div x.ne_zero (zpow_ne_zero _ u.ne_zero), divisor_zpow]
    change q (divisor (x : K) - b • _) = 0
    rw [← eq]
    apply kills y ny
    intro w hw
    by_cases h : v = w
    · rw [← h,eq]; simp [one,b]
    exact ny.away w (other hw h)
  · change q (I - I v • _) = _
    rw [h v hv,zero_smul,sub_zero]

lemma Respects.primary (h : Respects F q) (nn : 0 ≤ F) :
    ∃ G ≤ F, ∃ q', Primary G q' ∧ ∀ I, Away F.bad I → q' I = q I := by
  induction e : F.size using Nat.strong_induction_on generalizing F q with
  | h n ih =>
    by_cases pr : Primary F q
    · exact ⟨_,le_rfl,_,pr,fun _ _ ↦ rfl⟩
    replace pr := mt (Primary.mk nn h) pr
    push Not at pr
    obtain ⟨v,hv,kills⟩ := pr
    obtain ⟨q',h',a⟩ := lower hv kills
    have nn' := sub_nonneg.mpr (D.atom_le nn hv)
    have le := sub_le_self F v.atom_nn
    have lt : (F-v.atom).size < n := by
      calc
        _ < (F-v.atom).size * v.atom.size :=
          lt_mul_of_one_lt_right (D.size_pos nn') (by rw [D.size_atom]; exact v.one_lt_q)
        _ = n := by rw [← D.size_add nn' v.atom_nn, sub_add_cancel,e]
    obtain ⟨G,le',r,p,a'⟩ := ih _ lt h' nn' rfl
    exact ⟨G,le'.trans le,r,p,fun I hi ↦
      (a' I (hi.mono (D.bad_mono le))).trans (a I hi)⟩

lemma Smooth.primary {t : Finset (V K)} (h : Smooth t q) :
    ∃ F : D K, F.bad ⊆ t ∧ ∃ q', Primary F q' ∧ ∀ I, Away t I → q' I = q I := by
  obtain ⟨n,h⟩ := h
  obtain ⟨F,le,r⟩ := h.primary (deep_nn _ _)
  exact ⟨F,by simpa using D.bad_mono le,by simpa using r⟩

lemma Primary.of_zero (h : Respects 0 q) : Primary 0 q :=
  ⟨le_rfl,h,by simp⟩

lemma Primary.zero : Primary (0 : D K) (0 : D K →+ A) :=
  of_zero (fun _ _ ↦ rfl)

lemma Primary.neg (h : Primary F q) : Primary F (-q) where
  nn := h.nn
  respects x n := by simp [h.respects x n]
  witness v hv := by simpa using h.witness v hv

lemma Primary.eq_zero (h : Primary F q) (z : ∀ I, Away F.bad I → q I = 0) :
    F = 0 ∧ q = 0 := by
  have : F = 0 := by
    ext v
    apply D.zero_off h.nn
    intro hv
    obtain ⟨x,_,a,ne⟩ := h.witness v hv
    exact ne (z _ a)
  subst F
  exact ⟨rfl, AddMonoidHom.ext (fun I ↦ z I (by simpa using Away.empty I))⟩

private lemma witness_add {r : D K →+ A}
    (h : Primary F q) (g : Primary G r) (d : Disjoint F.bad G.bad)
    {v : V K} (hv : v ∈ F.bad) :
    ∃ y : Kˣ, Near (F+G-v.atom) y ∧ Away (D.bad (F+G)) (divisor (y : K)) ∧
      (q+r) (divisor (y : K)) ≠ 0 := by
  obtain ⟨x,n,a,ne⟩ := h.witness v hv
  obtain ⟨y,close,_⟩ := approximate 0 (F.bad ∪ G.bad)
    (fun w ↦ if w ∈ F.bad then (x : K) else 1) (fun w ↦ F w + G w)
  have gzero : ∀ w ∈ F.bad, G w = 0 :=
    fun _ hw ↦ D.zero_off g.nn (Finset.disjoint_left.mp d hw)
  have cf : ∀ w ∈ F.bad, w.Halo (F w) ((y : K)-x) := by
    intro w hw
    simpa only [ite_eq_left hw, gzero w hw, add_zero] using close w (Finset.mem_union_left _ hw)
  have ty : Tight F.bad 0 y :=
    Tight.close (x := (x : K)) (fun w hw ↦ ⟨x.ne_zero,a w hw⟩) (by simpa using cf)
  have ng : Near G y := by
    intro w hw
    have hf := Finset.disjoint_left.mp d.symm hw
    simpa only [ite_eq_right hf, D.zero_off h.nn hf, zero_add] using close w (Finset.mem_union_right _ hw)
  rw [D.bad_add h.nn g.nn]
  refine ⟨y,fun w hw ↦ ?_, Away.union (fun w hw ↦ (ty w hw).2) ng.away, ?_⟩
  · by_cases hf : w ∈ F.bad
    · have le := sub_le_self F v.atom_nn
      have near : Near (F-v.atom) y :=
        n.close (fun w hw ↦ (cf w (D.bad_mono le hw)).mono (le w))
      have eq : (F+G-v.atom) w = (F-v.atom) w := by simp [gzero w hf]
      rw [eq]
      exact near w (D.mem_bad.mpr (eq ▸ D.mem_bad.mp hw))
    · have le : (F+G-v.atom) w ≤ G w := by simpa [D.zero_off h.nn hf] using v.atom_nn w
      exact (ng w (D.mem_bad.mpr ((D.mem_bad.mp hw).trans_le le))).mono le
  · rwa [AddMonoidHom.add_apply, h.respects.units a cf, g.respects y ng, add_zero]

lemma Primary.add {r : D K →+ A} (h : Primary F q) (g : Primary G r)
    (d : Disjoint F.bad G.bad) : Primary (F+G) (q+r) where
  nn := add_nonneg h.nn g.nn
  respects x n := by
    rw [AddMonoidHom.add_apply, h.respects x (n.mono (le_add_of_nonneg_right g.nn)),
      g.respects x (n.mono (le_add_of_nonneg_left h.nn)), add_zero]
  witness v hv := by
    rw [D.bad_add h.nn g.nn,Finset.mem_union] at hv
    rcases hv with hv|hv
    · exact witness_add h g d hv
    rw [add_comm F,add_comm q]
    exact witness_add g h d.symm hv
