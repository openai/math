module

public import OAI.NumberTheory.Langlands.MotionArtin
public import OAI.NumberTheory.Langlands.Displacement
public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.Hub
public import OAI.RepresentationTheory.Langlands.MatRep
import OAI.NumberTheory.Langlands.LFieldNormal
import Mathlib.GroupTheory.PGroup

/-!
# Recording p-adic matrices with polynomial degree in the precision modulus

Normal closures from a fixed base: finite shifts suffice, preserving the
bound. Orders are primary over level zero. Good primes remain good.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open ArithmeticGeometry.Langlands RepresentationTheory.Langlands
open _root_.Subgroup Set _root_.Filter

variable {D : Hub} {S : OpenSubgroup (AbsGal ℚ)}

/-- Matrix to be recorded. -/
structure Ink (D : Hub) (S : OpenSubgroup (AbsGal ℚ)) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  mat : MatRep (integers D.K) S ι

attribute [instance] Ink.fin Ink.dec

def Ink.red (a : Ink D S) (k : ℕ) := a.mat.map (Word.mk k)


private lemma red_entry (a : Ink D S) (k) (g : S) (i j) :
    a.red k g i j = Word.mk k (a.mat g i j) := rfl

lemma Ink.down (a : Ink D S) {m k} (h : m ≤ k) {g g' : S}
    (e : a.red k g = a.red k g') : a.red m g = a.red m g' := by
  ext i j
  rw [red_entry, red_entry, ← Word.reduce_mk h, ← Word.reduce_mk h (a.mat g' i j),
    ← red_entry, ← red_entry, e]

lemma Ink.one_down (a : Ink D S) {m k} (h : m ≤ k) {g : S}
    (e : a.red k g = 1) : a.red m g = 1 := by
  simpa using a.down h (e.trans (map_one _).symm)

/-- descends through labels. -/
def Ink.Hit (a : Ink D S) (k : ℕ) (F : GField) : Prop :=
  ∀ g g' : S, F.proj g = F.proj g' → a.red k g = a.red k g'

private lemma up (a : Ink D S) {k} (p : 1 ≤ k) {g}
    (e : a.red k g = 1) : a.red (k+1) (g^D.ℓ.val) = 1 := by
  let z : D.W (k+1) := (D.ℓ.val: D.W (k+1)) ^ k
  have h : a.red k g = a.red k 1 := by rw [e,map_one]
  have ex (i j) := Matrix.ext_iff.mpr h i j
  simp_rw [red_entry, Word.mk_eq_iff_dvd] at ex
  choose m eq using ex
  let M := Matrix.of (fun i j => Word.mk (k+1) (m i j))

  have u : a.red (k+1) g = 1 + z • M := by
    rw [← map_one (a.red (k+1)), ← sub_eq_iff_eq_add']
    ext i j
    rw [Matrix.sub_apply,red_entry,red_entry,← map_sub,eq,map_mul,map_pow,map_natCast]
    rfl
  have nz : (D.ℓ.val : D.W (k+1)) * z = 0 := by
    unfold z
    rw [← pow_succ', ← map_natCast (Word.mk (k+1)), ← map_pow,
      ← map_zero (Word.mk (k+1)), Word.mk_eq_iff_dvd, sub_zero]
  have zz : z*z = 0 := by
    obtain ⟨t,ht⟩ := pow_dvd_pow (D.ℓ.val : D.W (k+1)) p
    rw [pow_one,mul_comm _ t] at ht
    conv_lhs => lhs; rw [show z = _ from ht]
    rw [mul_assoc,nz,mul_zero]
  have h (t : ℕ) : (1 + z • M)^t = 1 + ((t : D.W (k+1))*z) • M := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ,ih,mul_add,mul_one,add_mul,one_mul,smul_mul_assoc,mul_smul_comm,
        smul_smul,mul_assoc,zz,mul_zero,zero_smul,add_zero,Nat.cast_succ,add_mul,one_mul,
        add_smul,add_assoc]
  rw [map_pow,u,h,nz,zero_smul,add_zero]


def Width (D : Hub) : Prop := ∃ d : ℕ, ∀ k, Nat.card (D.W k) ≤ d^k

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

/-- Unramified test. -/
def Ink.Quiet (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    (a : Ink D S) (p : Nat.Primes) : Prop :=
  goodPrime K (FinPlace.ratEquiv.symm p)
    {k | ∃ h : GalCompact.gal K k ∈ S, a.mat ⟨_,h⟩ = 1}

/-- Visible degrees. -/
structure Price (D : Hub) (F : ℕ → GField) : Prop where
  mono : Monotone F
  primary (k) : ∃ d : ℕ, (F k).d = (F 0).d * D.ℓ.val^d
  growth : ∃ c : ℝ, ∀ k, Real.log (F k).d ≤ c * (1+k)

private lemma negative (a : Ink D S) (c : Continuous a.mat) (F : GField) (k) :
    ∃ G : GField, G.U.toSubgroup =
      F.U.toSubgroup ⊓ ((a.red k).ker.map S.toSubgroup.subtype).normalCore := by
  have h : Continuous (a.red k) :=
    continuous_matrix fun i j => Word.continuous_mk.comp (c.matrix_elem i j)
  have o := S.isOpen.isOpenMap_subtype_val _
    ((isOpen_discrete ({1} : Set (Matrix _ _ _))).preimage h)
  let R : OpenSubgroup (AbsGal ℚ) := ⟨_,isOpen_core ⟨(a.red k).ker.map S.toSubgroup.subtype, o⟩⟩
  exact ⟨GField.fixed (F.U ⊓ R) (by change (F.U.toSubgroup ⊓ ((a.red k).ker.map S.toSubgroup.subtype).normalCore).Normal; infer_instance),
    by rw [GField.U_fixed]; rfl⟩


section
variable (a : Ink D S) (F : GField) (e : ℕ) (G : ℕ → GField)
    (u : ∀ k, (G k).U.toSubgroup =
      F.U.toSubgroup ⊓ ((a.red (e+k)).ker.map S.toSubgroup.subtype).normalCore)
include u

private lemma growth (w : Width D) : ∃ c : ℝ, ∀ k, Real.log (G k).d ≤ c*(1+k) := by
  obtain ⟨d,hd⟩ := w
  let n := Nat.card a.ι
  let h := S.toSubgroup.index
  let M := ((d+1)^(n*n))^h
  let R := F.d * M^e * h^h
  have mn : 0 < M := by unfold M; positivity
  have hp : 0 < h := by unfold h; rw [index_eq_card]; exact Nat.card_pos
  have fp := F.toLField.d_pos
  have rp : 0 < R := by unfold R; positivity
  refine ⟨Real.log R + Real.log M, fun k => ?_⟩
  suffices t : (G k).d ≤ R * M^k by
    refine (Real.log_le_log (by exact_mod_cast (G k).d_pos)
      (show ((G k).d:ℝ) ≤ R*(M:ℝ)^k by exact_mod_cast t)).trans ?_
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast rp)
    have : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast mn)
    nlinarith

  have idx : (a.red (e+k)).ker.index ≤ ((d+1)^(e+k))^(n*n) := by
    let f := a.red (e+k)
    rw [index_eq_card]
    let g := QuotientGroup.lift _ f le_rfl
    have gi : Function.Injective g := (MonoidHom.ker_eq_bot_iff _).mp (by
      refine le_bot_iff.mp (fun x hx => ?_)
      induction x using QuotientGroup.induction_on
      exact (QuotientGroup.eq_one_iff _).mpr hx)
    refine (Nat.card_le_card_of_injective g gi).trans ?_
    change Nat.card (a.ι → a.ι → D.W (e+k)) ≤ _
    rw [Nat.card_fun,Nat.card_fun, ← pow_mul]
    exact Nat.pow_le_pow_left ((hd _).trans (by gcongr;omega)) _
  have : S.toSubgroup.FiniteIndex := finiteIndex_of_finite_quotient
  rw [← LField.index_U,u]
  refine index_inf_le.trans ((Nat.mul_le_mul_left _ (index_core_le _ S.toSubgroup ?_)).trans ?_)
  · refine (normal_subgroupOf_iff_le_normalizer (map_subtype_le _)).mp ?_
    rw [subgroupOf,comap_map_eq_self_of_injective Subtype.val_injective]
    infer_instance

  · rw [index_map_subtype,LField.index_U]
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ idx) _)).trans ?_
    change F.d * (((d+1)^(e+k))^(n*n)*h)^h ≤ _
    rw [mul_pow, pow_right_comm (d+1), pow_right_comm ((d+1)^(n*n)),pow_add]
    change F.d * (M^e * M^k * h^h) ≤ _
    exact le_of_eq (by unfold R; ac_rfl)

private lemma price (he : 1 ≤ e) (w : Width D) : Price D G := by
  have anti : Antitone (fun k => (G k).U.toSubgroup) := by
    intro i j h
    dsimp only
    rw [u,u]
    refine inf_le_inf_left _ (normalCore_mono (map_mono (fun g hg => ?_)))
    exact a.one_down (Nat.add_le_add_left h e) hg
  refine ⟨fun i j h => LField.U_le.mp (anti h), ?_, growth _ _ _ _ u w⟩
  intro k
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    let U := (G (k+1)).U
    let V := (G k).U
    let H := U.toSubgroup.subgroupOf V.toSubgroup
    have h (x : V) : x^D.ℓ.val ∈ H := by
      have h : (x:AbsGal ℚ) ∈ (G k).U.toSubgroup := x.property
      change (x : AbsGal ℚ)^_ ∈ (G (k+1)).U.toSubgroup
      rw [u] at h ⊢
      refine ⟨pow_mem h.1 _, fun z => ?_⟩
      obtain ⟨g,hg,ez⟩ := h.2 z
      exact ⟨g^_, up a (by omega : 1 ≤ e+k) hg, by rw [map_pow,ez,conj_pow]⟩
    have : H.Normal := by unfold H subgroupOf; infer_instance
    have p : IsPGroup D.ℓ.val (↥V.toSubgroup ⧸ H) := by
      intro z
      induction z using QuotientGroup.induction_on
      rename_i x
      exact ⟨1, by rw [pow_one, ← QuotientGroup.mk_pow]; exact (QuotientGroup.eq_one_iff _).mpr (h x)⟩
    have : Fact D.ℓ.val.Prime := ⟨D.ℓ.prop⟩
    obtain ⟨m,hm⟩ := IsPGroup.iff_card.mp p

    obtain ⟨n,en⟩ := ih
    refine ⟨n+m,?_⟩
    rw [pow_add,← mul_assoc,← en,← LField.index_U, ← LField.index_U,
      mul_comm,← hm]
    exact (relIndex_mul_index (anti (Nat.le_succ k))).symm

end

def Guard (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    (F : GField) (p : Nat.Primes) : Prop :=
  goodPrime K (FinPlace.ratEquiv.symm p) {k | GalCompact.gal K k ∈ F.U}

/-- Record one block with controlled degrees, preserving primes. -/
theorem Ink.record (a : Ink D S) (c : Continuous a.mat) (F : GField)
    (w : Width D) {e : ℕ} (he : 1 ≤ e) :
    ∃ G, Price D G ∧ ∀ k, F ≤ G k ∧ a.Hit (e+k) (G k) ∧
      ∀ p, a.Quiet K p → Guard K F p → Guard K (G k) p := by
  choose G u using fun k => negative a c F (e+k)
  refine ⟨G,price _ _ _ _ u he w,fun k => ⟨LField.U_le.mp ?_,?_,?_⟩⟩
  · change (G k).U.toSubgroup ≤ F.U.toSubgroup
    rw [u]; exact inf_le_left
  · intro g g' h
    have t : ((g'⁻¹*g : S):AbsGal ℚ) ∈ (G k).U.toSubgroup := by
      exact (GField.proj_eq_one _).mp (by simp [h])
    rw [u] at t
    obtain ⟨_,r,m⟩ := normalCore_le _ t.2
    have t' : a.red (e+k) (g'⁻¹*g) = 1 := Subtype.ext m ▸ r
    rw [← mul_inv_cancel_left g' g,map_mul,t',mul_one]
  · intro p q b x hx g hg
    change GalCompact.gal K g ∈ (G k).U.toSubgroup
    rw [u]
    refine ⟨b x hx g hg,fun z => ?_⟩

    obtain ⟨l,rfl⟩ := GalCompact.gal_surjective K z
    rw [← map_inv,← map_mul,← map_mul]
    let t : TimeGroup K := (1,l)
    have m : (1,l*g*l⁻¹) ∈ (t • x).D := by
      rw [show (1,l*g*l⁻¹) = t * (1,g) * t⁻¹ by ext <;> simp [t]]
      change _ • _ = _
      change (1,g) • x = x at hg
      rw [mul_smul,inv_smul_smul,mul_smul,hg]
    obtain ⟨hz,eq⟩ := q _ ((x.rational_smul t).trans hx) _ m
    refine ⟨⟨_,hz⟩,?_,rfl⟩
    change (Word.mk _).mapMatrix (a.mat _) = 1
    rw [eq,map_one]

theorem record_family {I : Type} [Finite I] [Nonempty I] (a : I → Ink D S)
    (c : ∀ i, Continuous (a i).mat) (F : GField) (w : Width D)
    {e : ℕ} (he : 1 ≤ e) :
    ∃ G, Price D G ∧ ∀ k, F ≤ G k ∧ (∀ i, (a i).Hit (e+k) (G k)) ∧
      ∀ p, (∀ i, (a i).Quiet K p) → Guard K F p → Guard K (G k) p := by
  classical
  let := Fintype.ofFinite I
  let R := fun i => (a i).mat
  let b : Ink D S := {ι := _, mat := MatRep.pi R}
  have cb : Continuous b.mat := by
    apply continuous_matrix
    rintro ⟨i,m⟩ ⟨j,n⟩
    simp only [b,MatRep.pi_apply]
    by_cases h : i = j
    · subst j
      simpa using (c i).matrix_elem m n
    · simp [Matrix.blockDiagonal'_apply_ne _ _ _ h]; exact continuous_const
  obtain ⟨G,p,u⟩ := b.record (K := K) cb F w he
  refine ⟨G,p,fun k => ⟨(u k).1,fun i g g' eq => ?_,fun v q => (u k).2.2 v ?_⟩⟩
  · have h := (u k).2.1 g g' eq
    change ((MatRep.pi R).map _) _ = ((MatRep.pi R).map _) _ at h
    rw [MatRep.map_pi, MatRep.pi_eq_iff] at h
    exact h i
  · intro x hx g hg
    obtain ⟨h,-⟩ := q (Classical.ofNonempty) x hx g hg
    refine ⟨h,?_⟩

    change MatRep.pi R _ = _
    rw [← map_one (MatRep.pi R), MatRep.pi_eq_iff]
    intro i
    rw [map_one]
    exact (q i x hx g hg).choose_spec

end OAI.NumberTheory.Langlands.Reel
