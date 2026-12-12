module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.PulseEcho

/-!
# Tester matrices recorded over the diamond group ring

By the simultaneous frame at character specializations, the diagonal
tester actions occur as specializations of a single integral matrix.
To get its augmentation small for a tester, it's enough the tester
vanish on certain weight-two rows.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Nat (Primes)
open Filter

namespace OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse

open Arith Arith.Local GLAd
open scoped CScalar


variable {p : Primes} {u : ℕ} {J : Type} (F : CoeffField p)

abbrev Tape (F : CoeffField p) (u : ℕ) (J : Type) :=
  Lambda p u J (integers F)

theorem tape_ext [Finite J] {x y : Tape F u J}
    (h : ∀ χ, chiToC F χ x = chiToC F χ y) : x = y :=
  Lambda.ext_of_eval (Qpbar p) (by intro a b h; exact Subtype.ext (Subtype.ext h))
    (fun χ => (ιp p).injective (h χ))

private theorem local_lift {O B K A : Type}
    [CommRing O] [CommRing B] [CommRing K] [CommRing A]
    [IsLocalRing B] [IsLocalRing A]
    [Algebra O B] [Algebra O K] [Algebra O A] [Algebra A K]
    [IsScalarTower O A K] [Algebra.IsIntegral O B] [Algebra.IsIntegral O A]
    [IsIntegralClosure A O K] (h : B →ₐ[O] K) :
    ∃ f : B →+* A, IsLocalHom f ∧ ∀ x, h x = algebraMap A K (f x) := by
  let := h.toRingHom.toAlgebra
  have : IsScalarTower O B K := IsScalarTower.of_algebraMap_eq (fun x => (h.commutes x).symm)
  let g : B →ₐ[O] A := IsIntegralClosure.lift O A K
  refine ⟨g.toRingHom,?_,fun x => (IsIntegralClosure.algebraMap_lift O A K x).symm⟩
  let := g.toRingHom.toAlgebra
  have : IsScalarTower O B A := IsScalarTower.of_algebraMap_eq (fun x => (g.commutes x).symm)
  have : Algebra.IsIntegral B A := Algebra.IsIntegral.tower_top O
  have hm := Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := B) (IsLocalRing.maximalIdeal A)
  exact ((IsLocalRing.local_hom_TFAE (algebraMap B A)).out 1 5).mpr
    (IsLocalRing.eq_maximalIdeal hm)

abbrev toTape : integers F →+* Tape F u J :=
  algebraMap (integers F) _

theorem chi_cast (χ : DChar p u J) :
    (chiToC F χ).comp (toTape F) = ocast p (integers F) :=
  RingHom.ext fun x => congrArg (ιp p) ((Lambda.eval χ).commutes x)

def atZero : Tape F u J →+* OBar p :=
  (algebraMap (integers F) _).comp Lambda.aug.toRingHom

theorem zero_cast :
    (atZero (u := u) (J := J) F).comp (toTape F) = algebraMap (integers F) _ :=
  RingHom.ext fun x => congrArg (algebraMap (integers F) (OBar p))
    (Lambda.aug.commutes x)

theorem tape_lift [Finite J] [FiniteDimensional ℚ_[p] F] (χ : DChar p u J) :
    ∃ f : Tape F u J →+* OBar p, IsLocalHom f ∧ chiToC F χ = (oToC p).comp f := by
  obtain ⟨f,hf,e⟩ := local_lift (O := integers F) (A := OBar p) (Lambda.eval χ)
  exact ⟨f,hf,RingHom.ext (fun x => congrArg (ιp p) (e x))⟩

theorem zero_char :
    chiToC F (1 : DChar p u J) = (oToC p).comp (atZero F) := by
  refine RingHom.ext (fun x => ?_)
  apply congrArg (ιp p)
  change Lambda.eval 1 x = algebraMap (integers F) (Qpbar p) (Lambda.aug x)
  induction x using Lambda.induction_on with
  | diamond => simp
  | add => simp_all
  | smul c x ih => rw [map_smul,ih,Algebra.smul_def,map_smul,smul_eq_mul,map_mul]

theorem ideal_test {b} (x : Tape F u J) :
    x ∈ Lambda.ideal b ↔ (p.val : OBar p)^b ∣ atZero F x := by
  rw [Lambda.mem_ideal,dvd_iff_norm_le,dvd_iff_norm_le,norm_pow,norm_pow,
    norm_p_integers,norm_p_integers]
  rfl

variable {D : Type} [Fintype D] [DecidableEq D]

section

variable {O B T A : Type} [CommRing O] [CommRing B] [CommRing T]
    [Algebra O B] [Algebra O T]

/-- Algebra homomorphism to matrices by testing ring homomorphisms. -/
theorem matrix_lift (j : A → T →+* ℂ)
    (hin : ∀ x y, (∀ a, j a x = j a y) → x = y)
    (f : A → B →+* Matrix D D ℂ)
    (hf : ∀ a c, f a (algebraMap O _ c) = algebraMap ℂ _ (j a (algebraMap O _ c)))
    (h : ∀ x, ∃ M, ∀ a, (j a).mapMatrix M = f a x) :
    ∃ g : B →ₐ[O] Matrix D D T, ∀ x a, (j a).mapMatrix (g x) = f a x := by
  choose g hg using h
  have inj : ∀ M N : Matrix D D T, (∀ a, (j a).mapMatrix M = (j a).mapMatrix N) → M = N :=
    fun _ _ e => Matrix.ext fun _ _ => hin _ _ (fun a => Matrix.ext_iff.mpr (e a) _ _)
  refine ⟨{ toFun := g
            map_one' := inj _ _ (fun a => by rw [hg,map_one,map_one])
            map_mul' := fun x y => inj _ _ (fun a => by rw [hg,map_mul,map_mul,hg,hg])
            map_zero' := inj _ _ (fun a => by rw [hg,map_zero,map_zero])
            map_add' := fun x y => inj _ _ (fun a => by rw [hg,map_add,map_add,hg,hg])
            commutes' := fun c => inj _ _ ?_ }, hg⟩
  intro a
  rw [hg,hf]
  ext i j
  simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
  split <;> simp

end

variable {ρ : Res p} {s : Signs} {m i : ℕ} [Packets]

/-- Pivot-frame assertion over the diamond coefficient ring. -/
def Chart (E : EichlerMap p m i) (ρ : Res p) (s : Signs) (t : Test (Tape F u J) GLAd)
    (d : D → Coord m t.IX) (w : D → Sheet m t.IX (Tape F u J)) : Prop :=
  ∀ χ, SheetBasis d (changeBy (chiToC F χ) ∘ w) (clean E ρ s (t.map (chiToC F χ)))

variable {F} {t : Test (Tape F u J) GLAd}

theorem exists_chart [GLq.Hecke] [FrobeniusDensity] [SymbolLifting]
    [Finite J] [FiniteDimensional ℚ_[p] F]
    (E : EichlerMap p m i)
    (ht : Signed p t s) (hρ : ρ.Good) (h : Tuned ρ s) :
    ∃ (n : ℕ) (d : Fin n → Coord m t.IX), ∃ w, Chart F E ρ s t d w := by
  have : Finite (DChar p u J) := Lambda.finite_character _ _
  refine ⟨_, frame E (cs := (toTape F).comp (algebraMap _ _)) (hk := Signed_le ht)
    ht hρ h _ ?_ (tape_lift F)⟩
  intro χ
  rw [← RingHom.comp_assoc,chi_cast,ocast,RingHom.comp_assoc,
    ← IsScalarTower.algebraMap_eq]
  rfl

abbrev Hub (F : CoeffField p) (r : Family ρ) := tester (integers F) r

variable {r : Family ρ} {E : EichlerMap p m i} {d : D → Coord m t.IX}
  {w : D → Sheet m t.IX (Tape F u J)}

namespace Chart

variable (c : Chart F E ρ s t d w)

def atChar (r : Family ρ) (χ : DChar p u J) : Hub F r →+* Matrix D D ℂ :=
  (echo E (t := t.map (chiToC F χ)) (c χ)).toRingHom.comp (singOut _ _)

theorem cast_char (χ) (z) :
    c.atChar r χ (algebraMap (integers F) _ z) =
    algebraMap ℂ _ (chiToC F χ (toTape F z)) := by
  rw [← (echo E (t := t.map (chiToC F χ)) (c χ)).commutes,← RingHom.comp_apply (chiToC F χ),chi_cast]
  change echo E (t := t.map _) (c χ) (singOut _ r _) = _
  refine congrArg (echo E (t := t.map (chiToC F χ)) (c χ)) (funext fun j => ?_)
  exact congrArg (oToC p) ((tester.eval _ r j).commutes z)

/-- Matrix read by applying a script to frame vectors. -/
def cut (c : Chart F E ρ s t d w) (z : Script (integers F)) : Matrix D D (Tape F u J) :=
  let _ := c
  Matrix.of fun l k => (d l).get (sound (revise (toTape F) z) (w k))

def Tracks (_c : Chart F E ρ s t d w) (x : Hub F r) (z : Script (integers F)) : Prop :=
  recite p z ∈ Weight.tame p ∧
  ∀ j, weight j = (m,i) → ∀ v ∈ j.val.gl.Fixed t.ker,
    Weight.act j.val.gl (recite p z) v = singOut _ r x j • v

theorem cut_char {x : Hub F r} {z} (hz : c.Tracks x z) (χ) :
    (chiToC F χ).mapMatrix (c.cut z) = c.atChar r χ x := by
  ext l k
  change chiToC F χ ((d l).get (sound (revise (toTape F) z) (w k))) = echo E (t := t.map _) (c χ) (singOut _ r x) l k
  rw [← Coord.get_map,changeBy_sound,revise_twice,chi_cast]
  exact (echo_entry E (t := t.map _) (c χ) hz.1 (fun j hj v hv =>
    hz.2 j hj v (j.val.gl.Fixed_anti (t.ker_le_map_ker _) hv)) l k).symm

/-- Representation by matrices over the tape. -/
def Records (g : Hub F r →ₐ[integers F] Matrix D D (Tape F u J)) : Prop :=
  ∀ x χ, (chiToC F χ).mapMatrix (g x) = c.atChar r χ x

variable [Finite J]

theorem record [FrobeniusDensity] (hr : Attaches r) :
    ∃ g, c.Records (r := r) g := by
  apply matrix_lift _ (fun _ _ => tape_ext F) _ (c.cast_char (r := r))
  intro x
  obtain ⟨z,hz,h⟩ := script hr (Set.finite_singleton (m,i)) t.ker_open x
  exact ⟨_, c.cut_char ⟨hz,h⟩⟩

variable {c}
variable {g : Hub F r →ₐ[integers F] Matrix D D (Tape F u J)}

theorem Records.eq (hg : c.Records g) {x z} (hz : c.Tracks x z) : g x = c.cut z := by
  ext l k : 1
  exact tape_ext F fun χ => Matrix.ext_iff.mpr ((hg x χ).trans (c.cut_char hz χ).symm) l k

omit [Finite J] in
theorem Records.trace (hg : c.Records g) (x) (χ) :
    Lambda.eval χ (g x).trace =
      ∑ᶠ j, (2 : Qpbar p) * singleMult ρ s (t.map (chiToC F χ)) m i j *
        (tester.eval (integers F) r j x : Qpbar p) := by
  have e : chiToC F χ (g x).trace = (c.atChar r χ x).trace := by
    rw [← hg,Matrix.trace,map_sum]
    rfl
  apply (ιp p).injective
  rw [map_finsum]
  · refine e.trans ((echo_trace E (t := t.map _) (c χ) (singOut _ r x)).trans
      (finsum_congr (fun j => ?_)))
    rw [map_mul,map_mul,map_ofNat,map_natCast]
    rfl
  · exact singleMult_finite.subset (fun j hj h => hj (by dsimp only; rw [h,Nat.cast_zero,mul_zero,zero_mul]))

omit [Finite J] [Fintype D] in
theorem clean_zero (c : Chart F E ρ s t d w) (k : D) :
    changeBy (oToC p) (changeBy (atZero F) (w k)) ∈
      clean E ρ s ((t.map (atZero F)).map (oToC p)) := by
  have h := (c 1).mem k
  rw [zero_char] at h
  exact h

end Chart

variable {H : Subgroup GLAd}

def Hushed (H : Subgroup GLAd) (x : Hub F r) : Prop :=
  ∀ j ∈ flock ρ {(0,0)} H, tester.eval _ r j x = 0

variable [FrobeniusDensity]

omit [Fintype D] in
theorem Chart.tracks_mute (c : Chart F E ρ s t d w) (hr : Attaches r)
    {x : Hub F r} (hx : Hushed H x) (ho : IsOpen (H : Set GLAd)) :
    ∃ z, c.Tracks x z ∧ Mute ρ H (recite p z) := by
  obtain ⟨z,hz,h⟩ := script hr ((Set.finite_singleton (0,0)).insert (m,i))
    (H := t.ker ⊓ H) (t.ker_open.inter ho) x
  refine ⟨z,⟨hz,fun j hj v hv => h j (Or.inl hj) v
    (j.val.gl.Fixed_anti inf_le_left hv)⟩,?_⟩
  intro a ha v hv
  let j : Rows ρ := ⟨_,ha⟩
  by_cases he : j.val.gl.Fixed H = ⊥
  · have : v = 0 := (Submodule.mem_bot ℂ).mp ((SetLike.ext_iff.mp he v).mp hv)
    rw [this,map_zero]
  refine (h j (Or.inr rfl) v (j.val.gl.Fixed_anti inf_le_right hv)).trans ?_
  change oToC p (tester.eval _ r j x) • _ = _
  rw [hx j ⟨rfl,he⟩,map_zero,zero_smul]

variable [GLq.Hecke] [EichlerInjection] [SymbolLifting]

theorem Chart.Records.small [Finite J] {c : Chart F E ρ s t d w}
    {g : Hub F r →ₐ[integers F] Matrix D D (Tape F u J)} (hg : c.Records g)
    (ht : Signed p t s) (hρ : ρ.Good) (h : Tuned ρ s)
    (hr : Attaches r) (ho : H.IsCO) (le : H ≤ (t.map (atZero F)).ker)
    {b} (hd : H ≤ Kp (p.val ^ b))
    {x} (hx : Hushed H x)
    (l k) : g x l k ∈ Lambda.ideal b := by
  obtain ⟨z,hz,hm⟩ := c.tracks_mute hr hx ho.isOpen
  rw [hg.eq hz, ideal_test]
  change _ ∣ atZero F ((d l).get (sound (revise (toTape F) z) (w k)))
  rw [← Coord.get_map, changeBy_sound, revise_twice, zero_cast]
  exact mute_small E (ht.map _) hρ h (c.clean_zero k) ho le hd
    (by rw [revise_twice]; exact hz.1)
    (by rw [revise_twice]; exact hm) _


section

omit [Packets] [FrobeniusDensity] [GLq.Hecke] [EichlerInjection] [SymbolLifting]

variable {B T O : Type} [CommRing O] [CommRing B] [CommRing T] [Algebra O B] [Algebra O T]

theorem matrix_deep (I : Ideal B) (K : Ideal T)
    (g : B →ₐ[O] Matrix D D T) (z : B) (q : O) (hq : algebraMap O _ q ∈ K)
    (h : ∀ x ∈ I, ∃ y, ∀ a b, g (z*x - q • y) a b ∈ K)
    (n : ℕ) (x) (hx : x ∈ I^n) :
    (g (z^n * x)).trace ∈ K^n := by
  have base (u) (hu : u ∈ I) (a b) : g (z*u) a b ∈ K := by
    obtain ⟨y,hy⟩ := h u hu
    rw [← sub_add_cancel (z*u) (q • y),map_add,Matrix.add_apply]
    refine add_mem (hy a b) ?_
    rw [map_smul, Matrix.smul_apply, Algebra.smul_def]
    exact Ideal.mul_mem_right _ _ hq
  suffices ∀ a b, g (z^n * x) a b ∈ K^n from sum_mem (fun a _ => this a a)
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx
    change x ∈ I^n • I at hx
    refine Submodule.smul_induction_on (p := fun x =>
      ∀ a b, g (z^(n+1) * x) a b ∈ K^(n+1)) hx ?_ ?_
    · intro u hu v hv a b
      rw [smul_eq_mul,pow_succ z,mul_mul_mul_comm,map_mul,Matrix.mul_apply,pow_succ K]
      exact sum_mem (fun c _ => Ideal.mul_mem_mul (ih u hu a c) (base v hv c b))
    intro u v hu hv a b
    rw [mul_add,map_add,Matrix.add_apply]
    exact add_mem (hu a b) (hv a b)

end

abbrev gapProd (F : CoeffField p) (r : Family ρ) (Q : Finset Primes) : Hub F r :=
  ∏ q ∈ Q, tester.gap (integers F) r q

def Rate (F : CoeffField p) (ρ : Res p) (Q : Finset Primes) (b L : ℕ) (H : Subgroup GLAd) : Prop :=
  ∀ (r : Family ρ), Attaches r →
    ∀ x ∈ tester.tiny (integers F) r ^ L,
    ∃ y : Hub F r, Hushed H (gapProd F r Q * x - (p.val : integers F)^b • y)

variable [Finite J] [FiniteDimensional ℚ_[p] F]

theorem traces_of_rate (ht : Signed p t s) (hρ : ρ.Good) (h : Tuned ρ s)
    {Q : Finset Primes} {L : ℕ → ℕ}
    (rate : ∀ b, ∃ H : Subgroup GLAd, H.IsCO ∧ H ≤ (t.map (atZero F)).ker ∧ H ≤ Kp (p.val ^ b) ∧
      Rate F ρ Q b (L b) H)
    (W) :
    Traces F L Q ρ W (fun χ => signedMult p (t.map (chiToC F χ)) s) := by
  apply Traces.of_singletons
  rintro ⟨m,i⟩ _
  refine ⟨fun χ => singleMult_finite, fun r hr => ?_⟩
  obtain ⟨e⟩ := EichlerInjection.exists_map p m i
  obtain ⟨n,d,w,c⟩ := exists_chart e ht hρ h
  obtain ⟨g,hg⟩ := c.record (r := r) hr
  refine ⟨(Matrix.traceLinearMap _ _ _).comp g.toLinearMap, fun χ x => hg.trace x χ, ?_⟩
  intro b n x hx
  rw [pow_mul] at hx
  obtain ⟨H,ho,le,hd,rh⟩ := rate b
  refine matrix_deep _ (Lambda.ideal b) g (gapProd F r Q) ((p.val : integers F)^b)
    ?_ ?_ n x hx
  · rw [Lambda.mem_ideal, AlgHom.commutes, Algebra.algebraMap_self_apply]
  intro z hz
  obtain ⟨y,hy⟩ := rh r hr z hz
  exact ⟨y, hg.small ht hρ h hr ho le hd hy⟩

end OAI.NumberTheory.Transcendence.Modularity.Pat.Pulse
