module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.ShellModel
public import OAI.NumberTheory.Transcendence.Modularity.Pat.ShellClip

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local
open Nat (Primes)

namespace Pat

open Filter GLq

abbrev LocalTests (A : Type) [CommRing A] := (q : Primes) → Test A (GLq q)
abbrev Mask := Primes → Bool

variable {p q : Primes} {C : Mask} {P : Panel}
variable {A R : Type} [CommRing A] [CommRing R]

structure Slots (p : Primes) (t : LocalTests A) (s : Signs) : Prop where
  ae : ∀ᶠ q in cofinite, t q = Test.triv A (co_K q)
  tidy : (t p).H ≤ Kp p 2
  le_K (q : Primes) : (t q).H ≤ K q
  finite : (Function.support s).Finite
  sign (q : Primes) : s q ≠ 0 → s q ^ 2 = 1
  odd (q : Primes) : s q ≠ 0 → 2 < p.val
  tame : s p = 0
  iw (q : Primes) : s q ≠ 0 → t q = Test.triv A (co_I q)

lemma Slots.map {t : LocalTests A} {s : Signs} (h : Slots p t s) (f : A →+* R) :
    Slots p (fun q => (t q).map f) s where
  ae := by
    filter_upwards [h.ae] with q hq
    rw [hq, Test.map_triv]
  tidy := h.tidy
  le_K := h.le_K
  finite := h.finite
  sign := h.sign
  odd := h.odd
  tame := h.tame
  iw q ne := by rw [h.iw q ne, Test.map_triv]

lemma Slots.of_map (t : LocalTests A) {s : Signs} {f : A →+* R} (hf : Function.Injective f)
    (h : Slots p (fun q => (t q).map f) s) :
    Slots p t s where
  ae := by
    filter_upwards [h.ae] with q hq
    exact Test.map_injective hf (hq.trans (Test.map_triv _ _).symm)
  tidy := h.tidy
  le_K := h.le_K
  finite := h.finite
  sign := h.sign
  odd := h.odd
  tame := h.tame
  iw q ne := Test.map_injective hf ((h.iw q ne).trans (Test.map_triv _ _).symm)

section Integral
variable (p C P)

def models : LocalTests (OBar p) :=
  fun q => (clip (C q) (P q)).model p

def signs : Signs :=
  fun q => sign p (C q) (P q)

lemma models_iso (q : Primes) :
    ((models p C P q).map (oToC p)).IsIso (clip (C q) (P q)) :=
  Test.model_iso ..

variable {P}

lemma models_sph (h : P q = .sph) : models p C P q = Test.triv _ (co_K q) := by
  rw [models, h, clip_sph, Test.model_triv]

lemma signs_sph (h : P q = .sph) : signs p C P q = 0 :=
  sign_basic _ (h.symm ▸ Probe.sph_basic)

lemma signs_basic (h : P.Basic) : signs p C P = 0 :=
  funext fun q => sign_basic _ (h q)

variable {p}

lemma signs_agree {P' : Panel} (h : P.Agree p P') :
    signs p C P = signs p C P' := by
  have aux {q} {b b' : Probe q} (ha : Probe.Agree p b b') :
      sign p (C q) b = sign p (C q) b' := by cases ha <;> rfl
  exact funext fun q => aux (h q)

lemma models_agree {P' : Panel} (h : P.Agree p P') (q : Primes) :
    (models p C P q).map (IsLocalRing.residue _) =
      (models p C P' q).map (IsLocalRing.residue _) := by
  have aux {b b' : Probe q} (ha : Probe.Agree p b b') :
      ((clip (C q) b).model p).map (IsLocalRing.residue _) =
        ((clip (C q) b').model p).map (IsLocalRing.residue _) := by
    cases ha with
    | refl => rfl
    | char e =>
      rw [clip_basic, clip_basic]
      exact Test.model_close _ _ _ _ _ _ e
  exact aux (h q)

lemma slots_models (h : P.Good p) : Slots p (models p C P) (signs p C P) := by
  have nz q (ne : signs p C P q ≠ 0) :
      signs p C P q ^ 2 = 1 ∧ 2 < p.val ∧
      models p C P q = Test.triv _ (co_I q) := by
    have good := h.probe q
    unfold signs models at *
    cases eq : P q with
    | basic => rw [eq] at ne; exact (ne rfl).elim
    | st =>
      rw [eq] at ne good
      simp only [sign, clip] at *
      split at ne
      · rename_i k
        rw [ite_eq_left k, ite_eq_left k.2]
        exact ⟨good, k.1, Test.model_triv ..⟩
      · exact False.elim (ne rfl)
  refine ⟨h.ae.mono (fun q => models_sph p C), ?_, ?_, ?_,
    fun q ne => (nz q ne).1,
    fun q ne => (nz q ne).2.1,
    sign_basic _ h.tidy.basic,
    fun q ne => (nz q ne).2.2⟩
  · rw [models, Test.model_H]
    have tid := h.tidy
    obtain ⟨t, eq⟩ := tid.basic
    rw [eq] at tid ⊢
    exact tid
  · intro q
    rw [models, Test.model_H]
    have good := h.probe q
    cases eq : P q with
    | basic => rw [eq] at good; exact good
    | st =>
      rw [clip]
      split
      · exact K0_le ..
      · exact le_rfl
  · exact show ∀ᶠ q in cofinite, signs p C P q = 0 from
      h.ae.mono (fun q => signs_sph p C)

end Integral

section Uniform

lemma models_level (h : P.Good p) :
    ∃ B : Primes → ℕ, (∀ᶠ q in cofinite, B q = 0) ∧
      ∀ C q, Kp q (B q) ≤ (models p C P q).ker := by
  have step (q) : ∃ n, (P q = .sph → n = 0) ∧
      ∀ C, Kp q n ≤ (models p C P q).ker := by
    by_cases hq : P q = .sph
    · refine ⟨0, fun _ => rfl, fun C => ?_⟩
      rw [Kp_zero, models_sph _ _ hq, Test.triv_ker]
    let k c := ((clip c (P q)).model p).ker
    have all (c) : (k c : Set (GLq q)) ∈ nhds 1 :=
      (Test.ker_open _).mem_nhds (k c).one_mem
    obtain ⟨n, _, sub⟩ := (Kp_basis q).mem_iff.mp (iInter_mem.mpr all)
    exact ⟨n, fun e => (hq e).elim, fun C _ hx => Set.mem_iInter.mp (sub hx) (C q)⟩
  choose B hb hb' using step
  exact ⟨B, h.ae.mono hb, fun C q => hb' q C⟩

abbrev BaseOK (C : Mask) (P : Panel) {F : CoeffField p}
    (u : LocalTests (integers F)) :=
  ∀ q, (u q).map (algebraMap _ _) = models p C P q

lemma base_exists (h : P.Good p) :
    ∀ᶠ F : CoeffField p in largeCoeff p,
      ∀ C, ∃ u : LocalTests (integers F), BaseOK C P u := by
  have fin : {q | P q ≠ .sph}.Finite := h.ae
  have all : ∀ᶠ F : CoeffField p in largeCoeff p,
      ∀ q, P q ≠ .sph → ∀ c, ∃ v : Test (integers F) (GLq q),
        v.map (algebraMap _ _) = (clip c (P q)).model p :=
    fin.eventually_all.mpr fun _ _ => eventually_all.mpr fun _ => Test.eventually_descends _
  filter_upwards [all] with F a
  intro C
  suffices ∀ q, ∃ v : Test (integers F) (GLq q),
      v.map (algebraMap _ _) = models p C P q by
    choose u hu using this
    exact ⟨u, hu⟩
  intro q
  by_cases hq : P q = .sph
  · rw [models_sph _ _ hq]
    exact ⟨_, Test.map_triv ..⟩
  exact a q hq (C q)

lemma BaseOK.slots {F : CoeffField p} {u : LocalTests (integers F)}
    (b : BaseOK C P u) (h : P.Good p) :
    Slots p u (signs p C P) := by
  refine Slots.of_map u (FaithfulSMul.algebraMap_injective _ (OBar p)) ?_
  rw [funext b]
  exact slots_models _ h

end Uniform

section Diamond

variable {n : ℕ} {J : Type}

section OneSlot
variable (x y : (ZMod q)ˣ →* Delta p n J)

def dTest (A : Type) [CommRing A] : Test (Lambda p n J A) (GLq q) :=
  Test.ofChar (co_I q) ((Lambda.diamond A).comp (dia q x y))
    ((dia_lc q x y).comp (Lambda.diamond A))

private lemma char_eq {H : Subgroup (GLq q)} {co : H.IsCO}
    {f g : H →* A} {lc : IsLocallyConstant f} {lc' : IsLocallyConstant g}
    (e : ∀ i, f i = g i) :
    Test.ofChar co f lc = Test.ofChar co g lc' := by
  have : f = g := MonoidHom.ext e
  subst f
  rfl

lemma dTest_aug (A : Type) [CommRing A] :
    (dTest x y A).map Lambda.aug.toRingHom = Test.triv A (co_I q) := by
  rw [dTest, Test.map_ofChar]
  exact char_eq fun _ => Lambda.aug_diamond _

lemma dTest_chi (F : CoeffField p) (χ : DChar p n J) (c : Bool) :
    (dTest x y (integers F)).map (chiToC F χ) =
      clip c (.dia (Panel.character χ x) (Panel.character χ y)) := by
  rw [dTest, Test.map_ofChar, Probe.dia, clip_basic]
  refine char_eq (fun i => ?_)
  change ιp p ((Lambda.eval χ) ((Lambda.diamond (integers F)) (dia q x y i))) = _
  rw [Lambda.eval_diamond, dia_apply, dia_apply, map_mul, map_mul]
  rfl

end OneSlot

variable {Q : Finset Primes} (a b : Panel.Diamonds p n J Q)

lemma signs_tw (hf : P.Fresh p Q) (χ : DChar p n J) :
    signs p C (P.tw Q a b χ) = signs p C P := by
  funext q
  unfold signs
  by_cases hq : q ∈ Q
  · rw [Panel.tw_mem _ _ _ _ hq, (hf q hq).2]
    rfl
  · rw [Panel.tw_out _ _ _ _ hq]

def twSlots (u : LocalTests A) : LocalTests (Lambda p n J A) :=
  fun q => if h : q ∈ Q then dTest (a q h) (b q h) A else (u q).map (algebraMap _ _)

lemma Slots.twSlots {u : LocalTests A} (h : Slots p u (signs p C P)) (hf : P.Fresh p Q) :
    Slots p (twSlots a b u) (signs p C P) where
  ae := by
    have : ∀ᶠ q in cofinite, q ∉ Q := by simp [eventually_cofinite]
    filter_upwards [this, h.ae] with q hq e
    rw [Pat.twSlots, dite_eq_right hq, e, Test.map_triv]
  tidy := by rw [Pat.twSlots, dite_eq_right hf.notMem]; exact h.tidy
  le_K q := by
    rw [Pat.twSlots]
    split
    · exact K0_le ..
    · exact h.le_K q
  finite := h.finite
  sign := h.sign
  odd := h.odd
  tame := h.tame
  iw q ne := by
    have out : q ∉ Q := fun hq => ne (signs_sph _ _ (hf q hq).2)
    rw [Pat.twSlots, dite_eq_right out, h.iw q ne, Test.map_triv]

lemma aug_comp :
    Lambda.aug.toRingHom.comp (algebraMap A (Lambda p n J A)) = RingHom.id A :=
  RingHom.ext fun _ => Lambda.aug.commutes _

lemma chi_comp (F : CoeffField p) (χ : DChar p n J) :
    (chiToC F χ).comp (algebraMap (integers F) _) =
      (oToC p).comp (algebraMap (integers F) _) := by
  refine RingHom.ext fun r => ?_
  change ιp p ((Lambda.eval χ) (algebraMap (integers F) _ r)) = _
  rw [AlgHom.commutes]
  rfl

variable {F : CoeffField p} {u : LocalTests (integers F)}

lemma BaseOK.tw_kernel (base : BaseOK C P u) {g : GLq q}
    (inside : q ∈ Q → g ∈ I q) (outside : q ∉ Q → g ∈ (models p C P q).ker) :
    g ∈ ((twSlots a b u q).map Lambda.aug.toRingHom).ker := by
  rw [twSlots]
  split
  · rw [dTest_aug, Test.triv_ker]
    exact inside ‹_›
  · rw [Test.map_map, aug_comp, Test.map_id,
      ← Test.map_ker _ (FaithfulSMul.algebraMap_injective _ (OBar p)), base q]
    exact outside ‹_›

lemma BaseOK.tw_iso (base : BaseOK C P u) (χ : DChar p n J) (q : Primes) :
    ((twSlots a b u q).map (chiToC F χ)).IsIso (clip (C q) (P.tw Q a b χ q)) := by
  rw [twSlots, Panel.tw]
  split
  · rw [dTest_chi _ _ _ _ (C q)]
  · rw [Test.map_map, chi_comp, ←Test.map_map, base q]
    exact models_iso ..

end Diamond
end Pat
end OAI.NumberTheory.Transcendence.Modularity
