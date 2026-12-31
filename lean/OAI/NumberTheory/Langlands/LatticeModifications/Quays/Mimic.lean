module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Binary
public import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
public import OAI.AlgebraicGeometry.Langlands.Ban

/-!
Find an ultrafilter of classical points emulating a spectral point,
respecting all nontrivial value comparisons on the affinoid;
also for a point of the perfected affinoid.
-/

@[expose] public section
noncomputable section

open OAI.AlgebraicGeometry.Langlands

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays

open Filter Set

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A]

variable (K) in
lemma zoom {x : Berk A} {a b : A} (hb : 0 < x b) (h : x a ≤ x b) :
    ∃ (C : AffinoidAlg K) (f : A →ₐ[K] C), (∃ y, Berk.map f y = x) ∧
      ∀ z : Berk C, z (f a) ≤ z (f b) := by
  obtain ⟨c,hc⟩ := NormedField.exists_lt_norm K (1 / x b)
  let d := algebraMap K A c
  have hm : x ∈ Affinoid.minus (d*b) := by
    change 1 ≤ x _
    rw [map_mul,Berk.apply_algebraMap]
    exact ((div_lt_iff₀ hb).mp hc).le
  obtain ⟨B,f,hf⟩ := Affinoid.isRegion_minus K (d*b)
  obtain ⟨y,rfl⟩ := hf.surj hm
  have hu : IsUnit (f b) := by
    refine (Affinoid.isUnit_iff (K := K) _).mpr fun z h => ?_
    have g := hf.mem (Berk.pt z)
    change 1 ≤ ‖z (f (d*b))‖ at g
    exact not_le.mpr (zero_lt_one (α := ℝ)) (by simpa [h] using g)
  obtain ⟨r,hr⟩ : f b ∣ f a := hu.dvd
  obtain ⟨C,g,hg⟩ := Affinoid.isRegion_plus K r
  rw [Berk.map_apply,hr,map_mul] at h
  have hy : y r ≤ 1 := le_of_mul_le_mul_left (by simpa using h) hb
  obtain ⟨z,rfl⟩ := hg.surj hy
  refine ⟨C,g.comp f,⟨z,Berk.map_comp ..⟩,fun w => ?_⟩
  rw [AlgHom.comp_apply,hr,map_mul,map_mul]
  exact mul_le_of_le_one_right (apply_nonneg ..) (hg.mem w)

variable (K) in
lemma finite_match (x : Berk A) (s : Finset (A × A))
    (h : ∀ t ∈ s, 0 < x t.2 ∧ x t.1 ≤ x t.2) :
    ∃ z : A →ₐ[K] K, ∀ t ∈ s, ‖z t.1‖ ≤ ‖z t.2‖ := by
  classical
  have aux : ∃ (B : AffinoidAlg K) (f : A →ₐ[K] B), (∃ y, Berk.map f y = x) ∧
      ∀ z : Berk B, ∀ t ∈ s, z (f t.1) ≤ z (f t.2) := by
    induction s using Finset.induction with
    | empty => exact ⟨⟨A⟩,.id _ _,⟨x,rfl⟩, by simp⟩
    | insert t s ht ih =>
      rw [Finset.forall_mem_insert] at h
      obtain ⟨B,f,⟨y,rfl⟩,k⟩ := ih h.2
      obtain ⟨C,g,⟨w,rfl⟩,q⟩ := zoom K (x := y) (b := f t.2) (a := f t.1) h.1.1 h.1.2
      exact ⟨C,g.comp f,⟨w,Berk.map_comp ..⟩, fun z =>
        (Finset.forall_mem_insert ..).mpr ⟨q z, k (Berk.map g z)⟩⟩
  obtain ⟨B,f,⟨y,_⟩,k⟩ := aux
  have : Nonempty (Berk B) := ⟨y⟩
  obtain ⟨v⟩ := (Berk.denseRange_pt (K := K) (A := B)).nonempty
  exact ⟨v.comp f,k (Berk.pt v)⟩

def Emulates (x : Berk A) (u : Ultrafilter (A →ₐ[K] K)) : Prop :=
  ∀ a b, 0 < x b → x a ≤ x b → ∀ᶠ z in (u : Filter (A →ₐ[K] K)), ‖z a‖ ≤ ‖z b‖

variable (K) in
lemma emulate (x : Berk A) : ∃ u, Emulates (K := K) x u := by
  classical
  let tasks (t : A × A) := 0 < x t.2 ∧ x t.1 ≤ x t.2
  choose z hz using fun s : Finset (A × A) =>
    finite_match K x (s.filter tasks) fun _ h => (Finset.mem_filter.mp h).2
  refine ⟨(Ultrafilter.of atTop).map z,fun a b hb h => ?_⟩
  change ∀ᶠ s in (Ultrafilter.of (atTop : Filter (Finset (A × A))) : Filter (Finset (A × A))), ‖z s a‖ ≤ ‖z s b‖
  exact .filter_mono (Ultrafilter.of_le _) <|
    (eventually_ge_atTop {(a,b)}).mono fun s hs =>
      hz s (a,b) (Finset.mem_filter.mpr ⟨hs (Finset.mem_singleton_self _),hb,h⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Quays

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays
open Filter

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A]
  [CompleteSpace A] [Affinoid K A]

def Mimics (x : Berk (Ban K A)) (u : Ultrafilter (A →ₐ[K] K)) : Prop :=
  ∀ a b, 0 < x b → x a ≤ x b →
    ∀ᶠ z in (u : Filter (A →ₐ[K] K)), ‖Ban.eval z a‖ ≤ ‖Ban.eval z b‖

omit [IsAlgClosed K] in
lemma nearby (a : Ban K A) {e : ℝ} (he : 0 < e) :
    ∃ b : Ban K A, ‖a-b‖ ≤ e ∧ ∃ n : ℕ, 0 < n ∧ b ^ n ∈ Set.range (Ban.of K A) := by
  obtain ⟨m,f,g,h⟩ := Ban.approx a e he
  obtain ⟨b,k⟩ := Ban.exists_of_approx (f := g)
    (fun _ h' => ⟨m,f,g,fun z => ⟨(h z).1,by simpa using h'.le⟩⟩)
  refine ⟨b,(Ban.norm_le_iff he.le).mpr ?_,ringExpChar K ^ m,pow_pos ?_ _,f,?_⟩
  · intro z
    rw [map_sub,k,← dist_eq_norm_sub]
    exact (h z).2
  · exact expChar_pos K _
  · apply Ban.ext
    intro z
    rw [Ban.eval_of,map_pow,k,(h z).1]

def Raw (b : Ban K A) := ∃ n : ℕ, 0 < n ∧ b ^ n ∈ Set.range (Ban.of K A)

def beach (z : A →ₐ[K] K) : Berk (Ban K A) :=
  Berk.pull (Ban.eval z) ⟨1,fun b => by rw [one_mul]; exact Ban.norm_eval_le _ _⟩
    (Berk.pt (AlgHom.id K K))

omit [CompleteSpace K] [IsAlgClosed K] [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
lemma berk_cap (x : Berk (Ban K A)) (a b) :
    x a ≤ max (x b) ‖a-b‖ := by
  have := x.isNonarchimedean K b (a-b)
  rw [add_sub_cancel] at this
  exact this.trans (max_le_max le_rfl (x.le_norm _))

omit [CompleteSpace K] [IsAlgClosed K] [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] in
lemma near_eq (x : Berk (Ban K A)) {a b} (h : ‖a-b‖ < x a) : x b = x a := by
  apply le_antisymm
  · exact (berk_cap x b a).trans (sup_le le_rfl (by rw [norm_sub_rev]; exact h.le))
  exact (le_max_iff.mp (berk_cap x a b)).resolve_right h.not_ge

lemma mimic (x : Berk (Ban K A)) : ∃ u, Mimics x u := by
  let y := Berk.pull (Ban.of K A)
    ⟨1,fun a => by rw [one_mul]; exact Ban.norm_of_le _⟩ x
  obtain ⟨u,h⟩ := emulate K y
  let l : Filter (A →ₐ[K] K) := u
  have k {a b : Ban K A} (ha : Raw a) (hb : Raw b) (p : 0 < x b) (e : x a ≤ x b) :
      ∀ᶠ z in l, (beach z) a ≤ (beach z) b := by
    obtain ⟨m,hm,v,hv⟩ := ha
    obtain ⟨n,hn,w,hw⟩ := hb
    have hv' : (Ban.of K A) (v ^ n) = a ^ (m*n) := by rw [map_pow,hv,pow_mul]
    have hw' : (Ban.of K A) (w ^ m) = b ^ (m*n) := by rw [map_pow,hw,mul_comm,pow_mul]
    have h' : ∀ᶠ z in l, ‖z (v ^ n)‖ ≤ ‖z (w ^ m)‖ := by
      apply h
      · change 0 < x ((Ban.of K A) _)
        rw [hw',map_pow]; exact pow_pos p _
      · change x ((Ban.of K A) _) ≤ x ((Ban.of K A) _)
        rw [hv',hw',map_pow,map_pow]; exact pow_le_pow_left₀ (apply_nonneg ..) e _
    filter_upwards [h'] with z hz
    apply le_of_pow_le_pow_left₀ (mul_pos hm hn).ne' (apply_nonneg ..)
    rw [← map_pow, ← map_pow, ← hv', ← hw']
    change ‖Ban.eval z _‖ ≤ ‖Ban.eval z _‖
    simpa only [Ban.eval_of]
  refine ⟨u,fun a b p e => ?_⟩
  obtain ⟨c,hc,hcb⟩ := NormedField.exists_norm_lt K p
  let d : Ban K A := algebraMap K _ c
  have hd : Raw d := ⟨1,by decide,algebraMap K A c, by rw [AlgHom.commutes,pow_one]⟩
  obtain ⟨a',ea,ha⟩ := nearby a (half_pos hc)
  obtain ⟨b',eb,hb⟩ := nearby b (half_pos hc)
  have le := (half_lt_self hc).trans hcb
  have xb : x b' = x b := near_eq x (eb.trans_lt le)
  have p' : 0 < x b' := xb.symm ▸ p
  have dc : x d ≤ x b' := by rw [xb,Berk.apply_algebraMap]; exact hcb.le
  have ac : x a' ≤ x b' := by
    rw [xb]
    exact (berk_cap x a' a).trans (sup_le e (by rw [norm_sub_rev]; exact ea.trans le.le))
  change ∀ᶠ z in l, beach z a ≤ beach z b
  filter_upwards [k hd hb p' dc,k ha hb p' ac] with z dc' ac'
  rw [Berk.apply_algebraMap] at dc'
  have le' := (half_lt_self hc).trans_le dc'
  have : beach z b = beach z b' := near_eq _ (by rw [norm_sub_rev]; exact eb.trans_lt le')
  exact this.symm ▸ (berk_cap _ _ _).trans (sup_le ac' (ea.trans le'.le))

end OAI.NumberTheory.Langlands.LatticeModifications.Quays
