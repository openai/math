module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleClass
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Etale

/-!
# Chern classes of sections with support

A regular section `s` gives a lift of the first Chern class with
support on its zero locus, agreeing locally with the symbol
of the local equation. We use the calculation in
`Picard/Etale` of the relative class (fiber complex there)
and transport it to the model with support.

Also the multi-section version of this fact.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport

variable {X Y : Scheme.{0}} {S : Set X} {T : Set Y}

section Fiber
open Cx
variable {U V : Scheme.{0}} {i : ℤ} {R : Type} [CommRing R]

variable (j : U ⟶ X) [IsOpenImmersion j] (hj : Set.range j = Sᶜ)

def asFiber : H R S i ≃+ (fiber (Et.pull R j)).H i :=
  AddEquiv.ofBijective _ ((ses R j hj).qiso_toFiber i)

lemma π_asFiber (x : H R S i) :
    (fiber.π _).H i (asFiber j hj x) = forget x := by
  simpa only [ShortExact.π_toFiber] using!
    (DFunLike.congr_fun ((fiber.π _).comp_H (ses R j hj).toFiber i) x).symm

lemma asFiber_δ {k} (e : i+1=k) (x : Et.cohom R U i) :
    asFiber j hj (δ j hj e x) = fiber.δ _ e x :=
  (ses R j hj).toFiber_δ e x

lemma asFiber_pull (j' : V ⟶ Y) [IsOpenImmersion j'] (hj' : Set.range j' = Tᶜ)
    (a : Y ⟶ X) (b : V ⟶ U) (w : j' ≫ a = b ≫ j) (ha : a ⁻¹' S ⊆ T)
    (x : H R S i) :
    asFiber j' hj' (pull a ha x) =
      (fiber.map (Et.pull R a) (Et.pull R b)
        (by rw [← Et.pull_comp, ← Et.pull_comp, w])).H i (asFiber j hj x) := by
  change ((ses R j' hj').toFiber.H i).comp ((pullCx R a ha).H i) x =
    ((fiber.map _ _ _).H i).comp ((ses R j hj).toFiber.H i) x
  rw [← Hom.comp_H, ← Hom.comp_H]
  congr 2
  ext <;> simp
  rfl
end Fiber

/-! ### Raw sections -/

def raw (X : Scheme.{0}) : Γ(X, ⊤) →+* X.Raw :=
  RingHom.pi (fun x => X.germOs ⊤ x trivial)

lemma rawOf_eq (f : Γ(X, ⊤)) : X.rawOf ⊤ f = raw X f :=
  funext fun _ => X.rawOf_apply (U := ⊤) f trivial

lemma raw_reg (f : Γ(X, ⊤)) : X.RegOn Set.univ (raw X f) := by
  rw [← rawOf_eq]; exact X.regOn_rawOf ⊤ f

lemma raw_reg_one (f : Γ(X, ⊤)) : (1 : X.Line).Reg (raw X f) := by
  exact fun x => X.regAt_𝒪.mpr (raw_reg f x trivial)

lemma rawMap_raw (a : Y ⟶ X) (f : Γ(X, ⊤)) :
    a.rawMap (raw X f) = raw Y (a.appTop f) :=
  funext fun y => a.mapOs_germOs ⊤ y trivial f

def zeros (s : X.Raw) : Set X := (X.unitOpen s : Set X)ᶜ

lemma zeros_raw (f : Γ(X, ⊤)) : zeros (raw X f) = van f := by
  rw [← rawOf_eq, zeros, X.unitOpen_rawOf]
  rfl

lemma zeros_scale (u : X.Rawˣ) (s : X.Raw) : zeros (s * u.val) = zeros s := by
  simp [zeros]

variable {L : X.Line} {s : X.Raw}

lemma zeros_map (hs : L.Reg s) (a : Y ⟶ X) :
    zeros (a.rawMap s) = a ⁻¹' zeros s := by
  rw [zeros, ← hs.preimage_unitOpen]
  rfl

lemma zeros_eq (hs : L.Reg s) (a : Y ⟶ X) (f : Γ(Y, ⊤)) (v : Y.Rawˣ)
    (e : a.rawMap s = raw Y f * v.val) :
    van f = a ⁻¹' zeros s := by
  rw [← zeros_map hs, e, zeros_scale, zeros_raw]

lemma range_unitOpen (s : X.Raw) : Set.range (X.unitOpen s).ι = (zeros s)ᶜ := by
  simp [zeros]

/-! ### Class of a section -/

variable {n r : ℕ} (z : KummerRoot.On n X)

def regUnit (s : X.Raw) : (X.unitOpen s).toScheme.Rawˣ :=
  (show IsUnit ((X.unitOpen s).ι.rawMap s) from
    Pi.isUnit_iff.mpr fun x => ((X.unitOpen s).ι.isUnit_rawMap s x).mpr
      (Scheme.isUnit_of_mem_unitOpen x.2)).unit

def sectionClass (L : X.Line) (s : X.Raw) : H (ZMod n) (zeros s) 2 :=
  (asFiber _ (range_unitOpen s)).symm (z.c1Rel (X.unitOpen s).ι L (regUnit s))

lemma forget_sectionClass (hs : L.Reg s) :
    forget (sectionClass z L s) = z.c1 L := by
  rw [← π_asFiber _ (range_unitOpen s), sectionClass, AddEquiv.apply_symm_apply]
  exact z.π_c1Rel _ _ _ (hs.pull _)

lemma pull_sectionClass (hs : L.Reg s) (a : Y ⟶ X) (f : Γ(Y, ⊤)) (v : Y.Rawˣ)
    (hv : (a.lineMap L).Reg v.val) (e : a.rawMap s = raw Y f * v.val) :
    pull a (zeros_eq hs a f v e).ge (sectionClass z L s) =
      eqn (z.pull a) f .rfl := by
  let i := (Y.basicOpen f).ι
  let j := (X.unitOpen s).ι
  have hr : Set.range (i ≫ a) ⊆ Set.range j := by
    rintro _ ⟨x,rfl⟩
    apply (range_unitOpen s).ge
    exact fun h => (basic_range f).le ⟨x,rfl⟩ ((zeros_eq hs a f v e).ge h)
  let b := IsOpenImmersion.lift j (i ≫ a) hr
  have w : i ≫ a = b ≫ j := (IsOpenImmersion.lift_fac ..).symm
  apply (asFiber i (basic_range f)).injective
  rw [asFiber_pull _ (range_unitOpen s) _ _ _ b w, sectionClass,
    AddEquiv.apply_symm_apply, eqn, incl_refl, asFiber_δ, ← KummerRoot.pull_comp]
  apply z.pull_c1Rel j L _ (hs.pull _) i a b w v hv
  change b.rawMap (j.rawMap s) = (Y.basicOpen f).toScheme.rawOf ⊤ (i.appTop f) * i.rawMap v
  rw [rawOf_eq, ← rawMap_raw, ← map_mul, ← e, ← RingHom.comp_apply,
    ← Scheme.Hom.comp_rawMap, ← w, Scheme.Hom.comp_rawMap]
  rfl

/-! ### Several sections -/

def common (s : Fin r → X.Raw) := ⋂ i, zeros (s i)

lemma common_zero (s : Fin 0 → X.Raw) : common s = Set.univ := by simp [common]

lemma common_succ (s : Fin (r+1) → X.Raw) :
    common s = common (fun i => s i.castSucc) ∩ zeros (s (Fin.last _)) := by
  ext x
  simp only [common, Set.mem_iInter, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun _ => h _, h _⟩,
    fun h => Fin.lastCases h.2 h.1⟩

lemma common_eq {s : Fin r → X.Raw} (hs : ∀ i, L.Reg (s i))
    (a : Y ⟶ X) (f : Fin r → Γ(Y, ⊤)) (v : Y.Rawˣ)
    (e : ∀ i, a.rawMap (s i) = raw Y (f i) * v.val) :
    locus f = a ⁻¹' common s := by
  rw [common, Set.preimage_iInter]
  exact Set.iInter_congr (fun i => zeros_eq (hs i) a _ _ (e i))

def sections (L : X.Line) : {r : ℕ} → {S : Set X} → (s : Fin r → X.Raw) → common s ⊆ S →
    H (ZMod n) S (2*r)
  | 0, _, s, h =>
      full (Set.univ_subset_iff.mp ((common_zero s).ge.trans h)) (Et.constClass X 1)
  | r+1, _, s, h =>
      cup (by omega) ((common_succ s).ge.trans h)
        (sections L (fun i => s i.castSucc) .rfl) (sectionClass z L (s (Fin.last r)))

open CycleClass in
lemma forget_sections {k : Type} [CommRing k] (P : SchFT k) (z : KummerRoot.On n P.X)
    (L : P.X.Line) {s : Fin r → P.X.Raw} (hs : ∀ i, L.Reg (s i))
    {S} (h : common s ⊆ S) :
    forget (sections z L s h) = (etale k (ZMod n)).pow P (z.c1 L) r (by omega) := by
  induction r generalizing S with
  | zero =>
    rw [sections]
    erw [forget_full, Coh.pow_zero]
    rfl
  | succ r ih =>
    rw [sections, forget_cup, forget_sectionClass z (hs _),
      ih (fun _ => hs _) _, Coh.pow_succ _ _ _ _ _ (mul_comm _ _),
      (etale k (ZMod n)).comm_even P (by decide : Even (2 : ℤ))]
    rfl

lemma pull_sections {s : Fin r → X.Raw} (hs : ∀ i, L.Reg (s i))
    (a : Y ⟶ X) (f : Fin r → Γ(Y, ⊤)) (v : Y.Rawˣ)
    (hv : (a.lineMap L).Reg v.val) (e : ∀ i, a.rawMap (s i) = raw Y (f i) * v.val)
    (h : common s ⊆ S) (ha : a ⁻¹' S ⊆ T) (hl : locus f ⊆ T) :
    pull a ha (sections z L s h) = symbol (z.pull a) f hl := by
  induction r generalizing S T with
  | zero =>
    rw [sections, symbol_zero]
    erw [pull_full, Et.pullH_constClass]
  | succ r ih =>
    rw [sections, symbol_succ, pull_cup _ _ _ _
      (common_eq (s := fun i : Fin r => s i.castSucc) (fun _ => hs _) a
        (fun i => f i.castSucc) v (fun _ => e _)).ge
      (zeros_eq (hs _) a _ v (e _)).ge ((locus_succ f).ge.trans hl),
      pull_sectionClass z (hs _) a _ v hv (e _),
      ih (fun _ => hs _) (fun i => f i.castSucc) (fun _ => e _) _ _ .rfl]

/-! ### Cup identities -/

section

variable {R : Type} [CommRing R] {i j k ij jk l : ℤ} {A B C D E : Set X}

lemma cup_assoc (h : i+j=ij) (g : j+k=jk) (e : ij+k=l)
    (h₁ : A ∩ B ⊆ D) (h₂ : D ∩ C ⊆ S) (h₃ : B ∩ C ⊆ E) (h₄ : A ∩ E ⊆ S)
    (x : H R A i) (y : H R B j) (z : H R C k) :
    cup e h₂ (cup h h₁ x y) z = cup (by omega) h₄ x (cup g h₃ y z) := by
  have a : (cupCx (R := R) h₁).Assoc (cupCx h₂) (cupCx h₃) (cupCx h₄) := by
    intro _ _ _ _ _ _ p q r x y z
    exact (obj _ _).val_ext (Et.cupMul_assoc p q r x.val y.val z.val)
  exact a.H h g e x y z

lemma cup_one (h : B = Set.univ) (x : H R A i) :
    cup (add_zero _) Set.inter_subset_left x (full h (Et.constClass X 1)) = x := by
  subst h
  obtain ⟨y, hy, rfl⟩ := Cx.cl_surj x
  let z : (cochain R (Set.univ : Set X)).E 0 :=
    ⟨Et.aug X 1, fun _ hp => (hp trivial).elim⟩
  have hz : (cochain _ _).Cycle z := ((obj _ _).cycle_iff _).mpr (Et.cycle_aug _)
  have eq : full rfl (Et.constClass X 1) = (cochain _ _).cl z := by
    apply (forget_bijective _ rfl _).1
    rw [forget_full, forget, Cx.Hom.HLinear_apply, Cx.Hom.H_cl _ hz]
    exact (Et.cl_aug _).symm
  rw [eq]
  exact ((cupCx Set.inter_subset_left).H_cl (add_zero _) hy hz).trans
    (congrArg _ ((obj _ _).val_ext (Et.cupMul_dga.mul_one y.val)))

lemma cup_const (h : B = Set.univ) (x : H R A i) (a : R) :
    cup (add_zero _) Set.inter_subset_left x (full h (Et.constClass X a)) = a • x := by
  rw [show a = a * 1 from (mul_one _).symm]
  rw [← smul_eq_mul, Et.constClass_smul, map_smul, map_smul, cup_one, smul_eq_mul, mul_one]

end

variable {q : ℕ} {A B : Set X}

lemma locus_split (f : Fin (r+q) → Γ(X, ⊤)) :
    locus f = locus (fun i => f (Fin.castAdd q i)) ∩ locus (fun i => f (Fin.natAdd r i)) := by
  ext x
  simp only [locus, Set.mem_iInter, Set.mem_inter_iff]
  exact ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h => Fin.addCases h.1 h.2⟩

lemma symbol_split (f : Fin (r+q) → Γ(X, ⊤))
    (h₁ : locus (fun i => f (Fin.castAdd q i)) ⊆ A)
    (h₂ : locus (fun i => f (Fin.natAdd r i)) ⊆ B)
    (h : A ∩ B ⊆ S) (hs : locus f ⊆ S) :
    symbol z f hs = cup (by omega) h (symbol z _ h₁) (symbol z _ h₂) := by
  induction q generalizing S B with
  | zero =>
    have hb : B = Set.univ := Set.univ_subset_iff.mp ((locus_zero _).ge.trans h₂)
    have ha : A ⊆ S := fun _ hx => h ⟨hx, hb.ge trivial⟩
    rw [symbol_zero]
    have e := congrArg (incl ha) (cup_one hb (symbol z _ h₁))
    rw [incl_cup, incl_symbol] at e
    exact e.symm
  | succ q ih =>
    -- need left intermediate support larger than actual locus.

    let g : Fin (r+q) → Γ(X, ⊤) := fun i => f i.castSucc
    let D := locus (fun i => g (Fin.natAdd r i))
    let s := f (Fin.last (r+q))
    have hd : locus g ⊆ A ∩ D := (locus_split g).le.trans (Set.inter_subset_inter_left _ h₁)
    have hdb : D ∩ van s ⊆ B := (locus_succ (fun i => f (Fin.natAdd r i))).ge.trans h₂
    have has : (A ∩ D) ∩ van s ⊆ S := by
      rintro _ ⟨⟨ha,hd'⟩,hv⟩
      exact h ⟨ha,hdb ⟨hd',hv⟩⟩
    have e := pull_cup (𝟙 X) (show 2*((r+q : ℕ) : ℤ) + 2 = 2*((r+(q+1) : ℕ) : ℤ) by omega)
      ((locus_succ (r := r+q) f).ge.trans hs) (.refl S) hd (.refl (van s)) has
      (symbol z g .rfl) (eqn z s .rfl)
    rw [pull_id, pull_id, ← incl, incl_symbol, ih g h₁ (.refl D) .rfl hd,
      cup_assoc _ (show 2*(q:ℤ)+2=2*((q+1:ℕ):ℤ) by omega) _ _ _ hdb h] at e
    erw [symbol_succ (r := r+q) z f hs]
    rw [symbol_succ z _ h₂]
    exact e

lemma locus_append (f : Fin r → Γ(X, ⊤)) (g : Fin q → Γ(X, ⊤)) :
    locus (Fin.append f g) = locus f ∩ locus g := by
  rw [locus_split]
  simp only [Fin.append_left, Fin.append_right]

lemma symbol_append (f : Fin r → Γ(X, ⊤)) (g : Fin q → Γ(X, ⊤))
    (hf : locus f ⊆ A) (hg : locus g ⊆ B)
    (h : A ∩ B ⊆ S) (hs : locus (Fin.append f g) ⊆ S) :
    symbol z (Fin.append f g) hs = cup (by omega) h (symbol z f hf) (symbol z g hg) := by
  rw [symbol_split z _ _ _ h]
  · simp only [Fin.append_left, Fin.append_right]
  · simpa only [Fin.append_left]
  · simpa only [Fin.append_right]

end OAI.NumberTheory.Transcendence.PeriodRelations.EtaleSupport
