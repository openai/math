module

public import OAI.NumberTheory.Transcendence.MixedTate.EDS.Lie
public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Lyndon

/-!
# Binary Lyndon brackets

We need two standard properties. In characteristic zero primitive
elements (constant term zero) are Lie; Lie elements even in finite
characteristic are detected by their Lyndon coefficients. We give
direct leading-term proofs reusing the binary Lyndon tools of the
Hoffman development.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.EDS.T

open Curves

open Hoffman

variable {u v w : List Bool}

lemma append_mem (u v : List Bool) : u ++ v ∈ shuffles u v := by
  induction u <;> cases v <;> simp [shuffles_cons_cons, *]

lemma put_left (h : w ∈ shuffles u v) (a) : a::w ∈ shuffles (a::u) v := by
  cases v
  · simpa using h
  · simp [shuffles_cons_cons, h]

lemma put_right (h : w ∈ shuffles u v) (a) : a::w ∈ shuffles u (a::v) := by
  cases u
  · simpa using h
  · simp [shuffles_cons_cons, h]

lemma cons_cases {a b : Bool} (e : a :: u ≤ b :: v) :
    a < b ∨ a = b ∧ u ≤ v := by
  rcases e.lt_or_eq with lt|eq
  · exact (List.cons_lt_cons_iff.mp lt).imp_right (fun h => ⟨h.1, h.2.le⟩)
  · cases eq; exact .inr ⟨rfl, le_rfl⟩

/-- Exchange argument: releasing the larger of two words from a
delay (and delaying the smaller instead) cannot hurt. -/
lemma exchange_shuffle (p) (e : v ≤ u) (h : w ∈ shuffles (p ++ u) v) :
    ∃ z ∈ shuffles (p ++ v) u, w ≤ z := by
  induction w generalizing u v p with
  | nil => exact ⟨_, append_mem _ _, le_append [] _⟩
  | cons x w ih =>
    rcases p with _|⟨a,p⟩
    · exact ⟨_, (shuffles_comm _ _).mem_iff.mp h, le_rfl⟩
    rcases v with _|⟨b,v⟩
    · simp only [shuffles_nil_right, List.mem_singleton] at h
      rw [h, List.append_nil]
      exact ⟨_, append_mem _ _, le_rfl⟩
    rw [List.cons_append, shuffles_cons_cons] at h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨_, hw, hz⟩ := List.mem_map.mp h
      cases hz
      obtain ⟨_, hz, le⟩ := ih p e hw
      exact ⟨_, put_left hz _, List.cons_le_cons _ le⟩
    obtain ⟨_, hw, hz⟩ := List.mem_map.mp h
    cases hz
    rcases u with _|⟨c,u⟩
    · exact (not_le.mpr (List.nil_lt_cons _ _) e).elim
    rcases cons_cases e with lt|⟨rfl,e'⟩
    · exact ⟨_, put_right (append_mem _ _) _, (List.cons_lt_cons_iff.mpr (.inl lt)).le⟩
    obtain ⟨z,hz,le⟩ := ih ((a::p) ++ [x]) e' (by simpa)
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hz
    exact ⟨_, put_right hz _, List.cons_le_cons _ le⟩

lemma max_shuffle (e : ∀ s, s <:+ u → s ≠ [] → v ≤ s)
    (h : w ∈ shuffles u v) : w ≤ u ++ v := by
  induction u generalizing w with
  | nil => simp at h; simp [h]
  | cons a u ih =>
    rcases v with _|⟨b,v⟩
    · simp at h; simp [h]
    have ih' (z) (hz : z ∈ shuffles u (b::v)) : z ≤ u ++ b::v :=
      ih (fun s hs => e s (hs.trans ⟨[a],rfl⟩)) hz
    rw [shuffles_cons_cons] at h
    simp only [List.mem_append, List.mem_map] at h
    rcases h with (⟨_,h,rfl⟩|⟨_,h,rfl⟩)
    · exact List.cons_le_cons _ (ih' _ h)
    rcases cons_cases (e _ (List.suffix_refl _) (by simp)) with lt|⟨rfl,e'⟩
    · rw [List.cons_append]
      exact (List.cons_lt_cons_iff.mpr (.inl lt)).le
    obtain ⟨_,hz,le⟩ := exchange_shuffle [b] e' h
    exact List.cons_le_cons _ (le.trans (ih' _ ((shuffles_comm _ _).mem_iff.mp hz)))

variable {k l : Type*} [CommRing k] [CommRing l]
variable {P Q : T k Bool}

lemma Prim.ly_min [IsAddTorsionFree k] (h : Prim P)
    (hw : w ≠ []) (hn : P w ≠ 0) (hm : On (w ≤ ·) P) : Lyndon w := by
  -- least nonempty suffix argument (cf. private least_suffix in Hoffman.Lyndon)
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image (w.tails.toFinset.erase []) id
    ⟨w, by simp [hw]⟩
  simp at hv hmin
  have ly : Lyndon v :=
    ⟨hv.1, fun s hs ne suf => lt_of_le_of_ne (hmin s hs (suf.trans hv.2)) ne.symm⟩
  obtain ⟨u,rfl⟩ := hv.2
  by_cases hu : u = []
  · simpa [hu] using ly
  have e (s) (hs : s <:+ u) (ns : s ≠ []) : v ≤ s := by
    obtain ⟨p,rfl⟩ := hs
    have le := hmin (s ++ v) (by simp [ns]) ⟨p, (List.append_assoc ..).symm⟩
    exact le_of_not_gt fun lt => (ly.append_lt ns lt).not_ge le
  have hz := h u v hu hv.1
  rw [shuffleSum, List.sum_map_eq_nsmul_single (u ++ v)] at hz
  · let : BEq (List Bool) := instBEqOfDecidableEq
    have pos : 0 < (shuffles u v).count (u ++ v) :=
      List.count_pos_iff.mpr (append_mem u v)
    exact (hn (nsmul_right_injective pos.ne' (by simpa only [smul_zero] using hz))).elim
  · intro z ne hz
    exact hm.off (fun g => ne ((max_shuffle e hz).antisymm g))

structure Lead (u : List Bool) (P : T k Bool) : Prop where
  homog : Homog u.length P
  le : On (u ≤ ·) P
  coeff : P u = 1

lemma Lead.label (a : Bool) : Lead [a] (X k a) :=
  ⟨On.letter rfl, On.letter le_rfl, by simp⟩

lemma Lead.mul (h : Lead u P) (g : Lead v Q) : Lead (u++v) (P*Q) where
  homog := by rw [List.length_append]; exact h.homog.mul g.homog
  le := On.mul (h.le.and h.homog) g.le (by
    rintro r s ⟨hr, len⟩ hs
    rcases hr.lt_or_eq with lt|rfl
    · have np : ¬u <+: r := fun p => lt.ne (p.eq_of_length len.symm)
      exact (lt_append_left_of_not_prefix lt np _).le.trans (le_append ..)
    · exact le_of_not_gt (fun lt => not_lt_of_ge hs ((lt_after_prefix _).mp lt)))
  coeff := by rw [coeff_homog_mul _ _ h.homog, h.coeff, g.coeff, one_mul]

lemma Lead.bracket (lt : u++v < v++u) (h : Lead u P) (g : Lead v Q) :
    Lead (u++v) ⁅P,Q⁆ := by
  have a := h.mul g
  have b := g.mul h
  rw [Ring.lie_def]
  refine ⟨a.homog.sub ?_, a.le.sub (b.le.mono (fun _ hw => lt.le.trans hw)), ?_⟩
  · simpa [Nat.add_comm] using b.homog
  · rw [coeff_sub, b.le.off (not_le.mpr lt), sub_zero, a.coeff]

lemma make_lead (k : Type*) [CommRing k] (hw : Lyndon w) :
    ∃ P : T k Bool, IsLie P ∧ Lead w P := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    rcases hw.cases with rfl | ⟨m,rfl⟩ | hm
    · exact ⟨_, .letter _, .label _⟩
    · cases m with
      | zero => exact ⟨_, .letter false, .label false⟩
      | succ m =>
        rw [singleThree_succ] at hlen ⊢
        obtain ⟨_,h,g⟩ := ih _ (by simp [← hlen]) (singleThree_lyndon m) rfl
        exact ⟨_, h.bracket (.letter true), g.bracket (by
          rw [singleThree, List.cons_append, List.singleton_append]
          exact List.cons_lt_cons_iff.mpr (.inl (by decide))) (.label true)⟩
    · obtain ⟨u,v,rfl,hu,hv,-,-,lt⟩ := hw.split hm
      obtain ⟨_,h,a⟩ := ih _ (by simp [← hlen, List.length_pos_iff, hv.1]) hu rfl
      obtain ⟨_,g,b⟩ := ih _ (by simp [← hlen, List.length_pos_iff, hu.1]) hv rfl
      exact ⟨_, h.bracket g, a.bracket lt b⟩

lemma has_min (hne : P ≠ 0) : ∃ w, P w ≠ 0 ∧ On (w ≤ ·) P := by
  simpa [On] using P.support.exists_min_image id (support_nonempty hne)

lemma Prim.peel [IsAddTorsionFree k] {motive : T k Bool → Prop}
    (zero : motive 0)
    (step : ∀ (P Q : T k Bool) w, Lyndon w → IsLie Q →
      motive (P - P w • Q) → motive P)
    (h : Prim P) (hempty : P [] = 0) : motive P := by
  by_cases e : P = 0
  · exact e.symm ▸ zero
  obtain ⟨n,hb⟩ := bounded List.length P
  let g (w : List Bool) := ∀ (R : T k Bool),
      Prim R → R [] = 0 → On (fun w => w.length ≤ n) R →
      R w ≠ 0 → On (w ≤ ·) R → motive R
  have aux (w : List Bool) (hw : w.length ≤ n) : g w := by
    refine ((length_le_finite Bool n).wellFoundedOn (r := (· > ·))).induction
      (P := g) (x := w) hw ?_
    intro v hv ih R hr h0 hb hn hm
    have ly := hr.ly_min (by rintro rfl; contradiction) hn hm
    obtain ⟨Q,H,A⟩ := make_lead k ly
    apply step R Q v ly H
    by_cases e : R - R v • Q = 0
    · rw [e]; exact zero
    obtain ⟨z,hz,hzm⟩ := has_min e
    have lt : v < z := by
      refine lt_of_le_of_ne ((hm.sub (A.le.smul (R v))) z hz) ?_
      rintro rfl; simp [A.coeff] at hz
    have bd := hb.sub ((A.homog.smul (R v)).mono (fun _ len => len.le.trans hv))
    exact ih z (bd z hz) lt _ (hr.sub (H.prim.smul _)) (by simp [h0, H.nil]) bd hz hzm
  obtain ⟨w,hw,hm⟩ := has_min e
  exact aux w (hb w hw) P h hempty hb hw hm

lemma Prim.lie [IsAddTorsionFree k] (h : Prim P) (hempty : P [] = 0) : IsLie P := by
  refine Prim.peel (motive := IsLie) .zero ?_ h hempty
  intro P Q w _ H i
  simpa using i.add (H.smul (P w))

lemma IsLie.map_zero_of_ly [IsAddTorsionFree k] (h : IsLie P) (f : k →+* l) :
    (∀ w, Lyndon w → base f P w = 0) → base f P = 0 := by
  refine Prim.peel (motive := fun P => (∀ w, Lyndon w → base f P w = 0) → base f P = 0)
    (fun _ => map_zero _) ?_ h.prim h.nil
  intro P Q w ly _ ih hz
  have z : f (P w) = 0 := by simpa using hz w ly
  rw [map_sub, base_smul, z, zero_smul, sub_zero] at ih
  exact ih hz

lemma IsLie.zero_of_ly (h : IsLie P) (hz : ∀ w, Lyndon w → P w = 0) : P = 0 := by
  let f : MvPolynomial k ℤ →+* k := (MvPolynomial.aeval id).toRingHom
  obtain ⟨Q,H,rfl⟩ := h.lift f (fun c => ⟨MvPolynomial.X c, by simp [f]⟩)
  exact H.map_zero_of_ly f hz

end OAI.NumberTheory.Transcendence.MixedTate.EDS.T
