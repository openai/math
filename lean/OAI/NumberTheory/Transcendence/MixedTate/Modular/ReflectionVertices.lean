module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ReflectionKummer
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Reflection arrangement

We put an arrangement on the Kuga variety and establish its reflection
property in DA. The group acts by permuting vertices and translating
them by marked sections. We will need only that an open set avoids the
specified hyperplanes; for `m=1`, we delete also the loci where certain
translates are nonzero two-torsion.
-/

@[expose] public section
noncomputable section

open Filter Topology CategoryTheory AlgebraicGeometry UpperHalfPlane

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Vertices

open SmFT DAgm.Relative Analytic

variable {M m n : ℕ}

/-! ## Realizing maps on the cover -/

def Realized (S : Model M) (v : KCover m → ℂ) : Prop :=
  ∃ f : S.E.alg.power m ⟶ S.E.alg, ∀ w,
    f.hom.pt (S.unif w).val = (S.exp w.1 (v w)).val

variable (S : Model M)

namespace Realized

lemma proj (i : Fin m) : Realized S (fun w => w.2 i) :=
  ⟨S.E.alg.powerProj i, fun _ => S.unif_hom_proj ..⟩

lemma offset (b : ZMod M) : Realized S (fun w : KCover m => b.val * (w.1 : ℂ)) := by
  refine ⟨⟨(S.kBase m).hom ≫ S.P b, ?_⟩, fun w => ?_⟩
  · erw [Category.assoc, S.P_π, Category.comp_id]
    rfl
  · exact (Scheme.pt.pt_comp ..).trans ((congrArg _ (S.unif_hom_base w)).trans (S.P_u ..))

variable {S} {v t : KCover m → ℂ}

lemma add (hv : Realized S v) (ht : Realized S t) :
    Realized S (fun w => v w + t w) := by
  obtain ⟨f, hf⟩ := hv
  obtain ⟨g, hg⟩ := ht
  refine ⟨SFT.pair f g ≫ S.E.addHom, fun w => ?_⟩
  let y := (S.u w.1).val
  let x : (S.E.alg.power m).pt y := ⟨_, S.unif_hom_base w⟩
  suffices (SFT.pair f g ≫ S.E.addHom).pt x =
      S.E.rawEquiv y (S.exp w.1 (v w + t w)) from congrArg Subtype.val this
  have e : f.pt x = S.E.rawEquiv y (S.exp w.1 (v w)) := Subtype.ext (hf w)
  have e' : g.pt x = S.E.rawEquiv y (S.exp w.1 (t w)) := Subtype.ext (hg w)
  rw [SFT.pt_comp, SFT.pair_pt, e, e', map_add, AGp.pair_add]

lemma neg (hv : Realized S v) : Realized S (fun w => -v w) := by
  obtain ⟨f, hf⟩ := hv
  refine ⟨f ≫ ((-1 : ℤ) : S.E.End).alg, fun w => ?_⟩
  erw [SFT.comp_hom, Scheme.pt.pt_comp, hf w]
  exact (S.familyScale_pt_val (-1) (S.exp w.1 (v w))).trans (by simp)

lemma sub (hv : Realized S v) (ht : Realized S t) :
    Realized S (fun w => v w - t w) := by
  simpa only [sub_eq_add_neg] using hv.add ht.neg

lemma zero (S : Model M) : Realized S (fun _ : KCover m => 0) := by
  simpa using offset (m := m) S 0

lemma toE (hv : Realized S v) : ∃ f : S.K m ⟶ S.E',
    f ≫ S.familyBase' = S.kBase' m ∧
    ∀ w, f.cp (S.unif w) = S.expTotal (w.1, v w) :=
  let ⟨f, h⟩ := hv
  ⟨⟨f.post S.Y.π⟩, Hom.ext (SFT.Hom.ext f.over), fun w => Subtype.ext (h w)⟩

lemma toK (f : KCover m → Fin n → ℂ) (hf : ∀ i, Realized S (fun w => f w i)) :
    ∃ g : S.K m ⟶ S.K n, ∀ w, g.cp (S.unif w) = S.unif (w.1, f w) := by
  choose k hk e using fun i => (hf i).toE
  refine ⟨S.kLift' (S.kBase' m) k hk, fun w => S.kuga_pt_ext ?_ (fun i => ?_)⟩
  · rw [S.unif_base]
    exact (fac_cp (S.kLift'_kBase' _ k hk) _).trans (S.unif_base _)
  · rw [S.unif_proj]
    exact (fac_cp (S.kLift'_kProj' _ k hk i) _).trans (e i w)

end Realized

lemma unif_eq (z : ℍ) (x y : Fin m → ℂ) :
    S.unif (z, x) = S.unif (z, y) ↔ ∀ i, S.exp z (x i) = S.exp z (y i) := by
  constructor
  · intro h i
    have e := congrArg (S.kProj i).pt h
    rw [S.unif_proj, S.unif_proj] at e
    have h' := congrArg Subtype.val e
    exact AGp.pt.ext h'
  · intro h
    refine S.kuga_pt_ext (by simp) (fun i => ?_)
    rw [S.unif_proj, S.unif_proj]
    exact Subtype.ext (congrArg AGp.pt.val (h i))

/-! ## The vertex group -/

@[ext] structure G (M m : ℕ) where
  perm : Equiv.Perm (Fin (m+1))
  b : Fin (m+1) → ZMod M

namespace G

instance [NeZero M] : Finite (G M m) :=
  Finite.of_injective (fun g => (g.perm, g.b))
    (fun _ _ e => G.ext (Prod.mk.inj e).1 (Prod.mk.inj e).2)

instance [NeZero M] : Fintype (G M m) := Fintype.ofFinite _

instance : Mul (G M m) := ⟨fun g h =>
  ⟨g.perm * h.perm, fun i => g.b (h.perm i) + h.b i⟩⟩
instance : One (G M m) := ⟨⟨1, 0⟩⟩
instance : Inv (G M m) := ⟨fun g => ⟨g.perm⁻¹, fun i => -g.b (g.perm⁻¹ i)⟩⟩

@[simp] lemma perm_one : (1 : G M m).perm = 1 := rfl
@[simp] lemma b_one : (1 : G M m).b = 0 := rfl

variable (g h : G M m)

@[simp] lemma perm_mul : (g*h).perm = g.perm * h.perm := rfl
@[simp] lemma b_mul (i) : (g*h).b i = g.b (h.perm i) + h.b i := rfl
@[simp] lemma perm_inv : (g⁻¹).perm = g.perm⁻¹ := rfl
@[simp] lemma b_inv (i) : (g⁻¹).b i = -g.b (g.perm⁻¹ i) := rfl

instance : Group (G M m) where
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp [add_assoc]
  inv_mul_cancel _ := by ext <;> simp

end G

def χ (M m : ℕ) : G M m →* ℚ where
  toFun g := g.perm.sign.val
  map_one' := by simp
  map_mul' _ _ := by simp

/-- Putting back vertex 0. -/
def vt (x : Fin m → ℂ) : Fin (m+1) → ℂ := Fin.cons 0 x

@[simp] lemma vt_zero (x : Fin m → ℂ) : vt x 0 = 0 := rfl
@[simp] lemma vt_succ (x : Fin m → ℂ) (i) : vt x i.succ = x i := by simp [vt]

lemma realized_vt (i : Fin (m+1)) : Realized S (fun w => vt w.2 i) := by
  induction i using Fin.cases with
  | zero => exact Realized.zero _
  | succ i => simp only [vt_succ]; exact Realized.proj S i

def shift (g : G M m) (z : ℂ) (x : Fin m → ℂ) (i : Fin (m+1)) : ℂ :=
  vt x (g.perm i) + (g.b i).val * z

def affine (g : G M m) (z : ℂ) (x : Fin m → ℂ) (i : Fin m) : ℂ :=
  shift g z x i.succ - shift g z x 0

lemma vt_affine (g : G M m) (z x i) :
    vt (affine g z x) i = shift g z x i - shift g z x 0 := by
  induction i using Fin.cases <;> simp [affine]

def coverMap (g : G M m) (w : KCover m) : KCover m :=
  (w.1, affine g w.1 w.2)

lemma act_exists (g : G M m) :
    ∃ f : S.K m ⟶ S.K m, ∀ w, f.cp (S.unif w) = S.unif (coverMap g w) := by
  have h (i) : Realized S (fun w => shift g w.1 w.2 i) :=
    (realized_vt ..).add (Realized.offset ..)
  exact Realized.toK (fun w => affine g w.1 w.2) fun _ => (h _).sub (h _)

def act (g : G M m) : S.K m ⟶ S.K m := (act_exists S g).choose

lemma act_unif (g : G M m) (w) :
    (act S g).cp (S.unif w) = S.unif (coverMap g w) :=
  (act_exists S g).choose_spec w

lemma extK {X : SmFT ℚ} {f g : S.K m ⟶ X}
    (h : ∀ w, f.cp (S.unif w) = g.cp (S.unif w)) : f = g :=
  S.K_eq_iff.mpr h

lemma act_one (m) : act S (1 : G M m) = 𝟙 _ := by
  refine extK S fun w => ?_
  rw [act_unif, cp_id]
  refine congrArg S.unif (Prod.ext rfl (funext fun i => ?_))
  simp [coverMap, affine, shift]

def offsets (z : ℍ) : ZMod M →+ S.E.pt (S.u z).val :=
  ZMod.lift M ⟨(S.exp z).comp (zmultiplesHom ℂ z), by
    rw [AddMonoidHom.comp_apply, S.ker_exp]
    exact ⟨1, 0, by simp⟩⟩

lemma offset_int (z : ℍ) (n : ℤ) :
    offsets S z n = S.exp z (n * (z : ℂ)) := by
  rw [offsets, ZMod.lift_coe]
  simp

lemma offset_val (z : ℍ) (b : ZMod M) :
    S.exp z (b.val * (z : ℂ)) = offsets S z b := by
  have : NeZero M := ⟨by have := S.hM; omega⟩
  simpa using (offset_int S z b.val).symm

lemma affine_mul (g h : G M m) (z : ℍ) (x : Fin m → ℂ) (i) :
    S.exp z (affine (g*h) z x i) = S.exp z (affine h z (affine g z x) i) := by
  rw [affine, affine]
  simp only [shift, vt_affine, G.perm_mul, G.b_mul, Equiv.Perm.mul_apply, map_add,
    map_sub, offset_val]
  abel

lemma act_mul (g h : G M m) : act S (g*h) = act S g ≫ act S h := by
  refine extK S fun w => ?_
  rw [cp_comp, act_unif, act_unif, act_unif]
  exact (unif_eq S w.1 ..).mpr (affine_mul S g h w.1 w.2)

/-! ## A generating reflection -/

def swap (M m : ℕ) : G M (m+1) :=
  ⟨Equiv.swap 0 (Fin.last _), 0⟩

lemma sep (m : ℕ) : (0 : Fin (m+2)) ≠ Fin.last (m+1) := by
  simp

lemma swap_sq : swap M m * swap M m = 1 := by
  ext <;> simp [swap]

lemma χ_swap : χ M (m+1) (swap M m) = -1 := by
  simp [χ, swap, Equiv.Perm.sign_swap (sep m)]

lemma vt_last (x : Fin (m+1) → ℂ) : vt x (Fin.last _) = x (Fin.last _) :=
  vt_succ x (Fin.last m)

lemma affine_last (z : ℂ) (x : Fin (m+1) → ℂ) :
    affine (swap M m) z x (Fin.last _) = -x (Fin.last _) := by
  simp [affine, shift, swap, vt_last]

lemma affine_cast (z : ℂ) (x : Fin (m+1) → ℂ) (i : Fin m) :
    affine (swap M m) z x i.castSucc = x i.castSucc - x (Fin.last _) := by
  have h : Equiv.swap 0 (Fin.last _) i.castSucc.succ = i.castSucc.succ :=
    Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  simp [affine, shift, swap, h, vt_last]

lemma fixed_of_zero (z : ℍ) (x : Fin (m+1) → ℂ)
    (h : S.exp z (x (Fin.last _)) = 0) :
    (act S (swap M m)).cp (S.unif (z, x)) = S.unif (z, x) := by
  rw [act_unif]
  apply (unif_eq S z ..).mpr
  intro i
  induction i using Fin.lastCases with
  | last => rw [affine_last, map_neg, h, neg_zero]
  | cast i => rw [affine_cast, map_sub, h, sub_zero]

lemma moved (m : ℕ) : ∃ x, (act S (swap M m)).cp x ≠ x := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  let z : ℍ := .I
  have ns : ¬ Function.Surjective (fun p : ℤ × ℤ => (p.1 : ℂ) * (M * (z : ℂ)) + p.2) :=
    fun h => not_countable h.countable
  obtain ⟨v, hv⟩ := not_forall.mp ns
  let t : Fin (m+1) → ℂ := fun _ => v / 2
  refine ⟨S.unif (z, t), fun e => ?_⟩
  rw [act_unif] at e
  have h := (unif_eq S z _ _).mp e (Fin.last _)
  rw [affine_last] at h
  have h' : S.exp z v = 0 := by
    rw [show v = v/2 - -(v/2) by ring, map_sub, sub_eq_zero]
    exact h.symm
  obtain ⟨a,b,h⟩ := S.ker_exp.mp h'
  exact hv ⟨(a,b), h.symm⟩

/-- Diagonalizing coordinates for the swap. -/
def shear (x : Fin (m+1) → ℂ) : Fin (m+1) → ℂ :=
  fun i => x i + x i - x (Fin.last _)

def shearMap (w : KCover (m+1)) : KCover (m+1) := (w.1, shear w.2)

lemma iso_shear (w : KCover (m+1)) : HolIsoAt shearMap w := by
  constructor
  · unfold shearMap shear; fun_prop
  refine ⟨fun y => (y.1, fun i => (y.2 i + y.2 (Fin.last _)) * 2⁻¹), by fun_prop,
    .of_forall (fun _ => Prod.ext rfl (funext fun i => ?_)),
    .of_forall (fun _ => Prod.ext rfl (funext fun i => ?_))⟩ <;>
    simp [shearMap, shear] <;> ring

lemma shear_exists (m) :
    ∃ f : S.K (m+1) ⟶ S.K (m+1), ∀ w, f.cp (S.unif w) = S.unif (shearMap w) :=
  Realized.toK (fun w => shear w.2)
    (fun _ => ((Realized.proj ..).add (Realized.proj ..)).sub (Realized.proj ..))

lemma intertwiner (m) : ∃ f, Ét f ∧ act S (swap M m) ≫ f = f ≫ S.lastNeg m := by
  obtain ⟨f, hf⟩ := shear_exists S m
  refine ⟨f, etale_of_cp _ (fun x => ?_), extK S (fun w => ?_)⟩
  · obtain ⟨w, rfl⟩ := S.surj_unif _ x
    change ÉtAt f (S.unif w)
    rw [étAt_iff_holIsoAt, ← (S.chart_unif w).givesIso.comp_iff]
    exact (((S.chart_unif _).givesIso).comp (iso_shear w)).congr
      (.of_forall (fun _ => (hf _).symm))
  · rw [cp_comp, cp_comp, act_unif, hf, hf, Hom.cp, S.lastNeg_base, S.kScale_unif]
    refine congrArg S.unif (Prod.ext rfl (funext fun i => ?_))
    induction i using Fin.lastCases <;>
      simp [shearMap, coverMap, shear, affine_last, affine_cast]
    ring

/-! ## The arrangement -/

def initial : (m : ℕ) → (S.K m).X.Opens
  | 0 => ⊤
  | m+1 => (ZOpen.ne (act S (swap M m)) (𝟙 _)).choose

def arrangement (m) : Arrangement (G M m) (S.K m) where
  act := act S
  one := act_one S m
  mul := act_mul S
  χ := χ M m
  D := initial S m

lemma mem_initial (x : (S.K (m+1)).cp) :
    x.supp ∈ (arrangement S _).D ↔ (act S (swap M m)).cp x ≠ x := by
  have h := (ZOpen.ne (act S (swap M m)) (𝟙 _)).choose_spec x
  simp only [cp_id] at h
  exact h

lemma reflects [MixedTate.DAK.FieldFacts] (c : KummerChart S) (m) :
    (arrangement S (m+1)).Reflects (swap M m) := by
  obtain ⟨f, hf, e⟩ := intertwiner S m
  have h : Coord (fun x => (act S (swap M m)).cp x = x)
      (f ≫ S.init m) (c.valUp ∘ f.cp) :=
    (c.coordUp m).pre hf fun x hx => (comm_cp e x).symm.trans (congrArg _ hx)
  refine Arrangement.reflects _ swap_sq χ_swap (fun x => ?_) h ?_ ?_
  · rw [mem_initial, not_ne_iff]; rfl
  · change act S _ ≫ _ = _
    rw [← Category.assoc, e, Category.assoc, S.lastNeg_init]
  · intro x
    change c.valUp (f.cp ((act S _).cp x)) = _
    rw [comm_cp e, c.neg]
    rfl

lemma nonempty_initial (m) : ∃ x : (S.K m).cp, x.supp ∈ (arrangement S _).D := by
  cases m with
  | zero => exact ⟨S.unif (.I, 0), trivial⟩
  | succ m =>
    obtain ⟨x,h⟩ := moved S m
    exact ⟨x, (mem_initial ..).mpr h⟩

variable [NeZero M]

def W (m : ℕ) : SmFT ℚ := (S.K m).openSub ((arrangement S m).stage 0)

def j (m) : W S m ⟶ S.K m := (S.K m).openImm _

def action (g : G M m) : W S m ⟶ W S m :=
  (arrangement S m).onOpen g ((arrangement S m).stable_stage 0 g)

def weight (g : G M m) := (arrangement S m).weight g

lemma action_j (g : G M m) :
    action S g ≫ j S m = j S m ≫ act S g :=
  (arrangement S m).onOpen_imm g _

lemma weight_mul (g : G M m) :
    weight S g * χ M m g = (Fintype.card (G M m) : ℚ)⁻¹ :=
  (arrangement S m).weight_mul g

lemma extend [MixedTate.DAK.FieldFacts] (c : KummerChart S) (m) :
    ∃ r, mot (j S m) ≫ r = ∑ g : G M m, weight S g • mot (action S g) := by
  refine (arrangement S m).extends_projector ?_
  cases m with
  | zero => exact .inl rfl
  | succ m => exact .inr ⟨_, reflects S c m⟩

instance imm_j (m) : IsOpenImmersion (j S m).base.hom :=
  inferInstanceAs (IsOpenImmersion ((S.K m).openImm _).base.hom)

lemma qp (m) : IsQuasiProjective (W S m).π := by
  rw [← (j S m).base.over]
  have : IsQuasiProjective (j S m).base.hom := .of_isImmersion _
  infer_instance

lemma range_j (x : (S.K m).cp) :
    x ∈ Set.range (j S m).cp ↔ ∀ g : G M m, ((act S g).cp x).supp ∈ (arrangement S m).D :=
  (openImm_cp _ _).trans ((arrangement S m).mem_stage_zero _)

private lemma dense_aux {H : Type} [Group H] [Fintype H] {X : SmFT ℚ} (A : Arrangement H X)
    {T : Type} [TopologicalSpace T] (u : T → X.cp) (hc : Continuous u)
    (hd : ∀ V : X.X.Opens, (V : Set X.X).Nonempty → Dense {t | (u t).supp ∈ V})
    (h : ∃ x : X.cp, x.supp ∈ A.D) :
    Dense {t | u t ∈ Set.range (X.openImm (A.stage 0)).cp} := by
  let f := cp.supp ∘ u
  have hf : Continuous f :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).comp hc
  let V (g : H) := (A.act g).base.hom ⁻¹ᵁ A.D
  suffices Dense (⋂ g, f ⁻¹' (V g : Set _)) from
    this.mono fun t ht => (openImm_cp ..).mpr ((A.mem_stage_zero _).mpr
      (fun g => Set.mem_iInter.mp ht g))
  rw [← Set.sInter_range]
  apply (Set.finite_range _).dense_sInter
  · rintro _ ⟨g, rfl⟩; exact (V g).isOpen.preimage hf
  rintro _ ⟨g, rfl⟩
  apply hd (V g)
  obtain ⟨x,h⟩ := h
  exact ⟨A.onPt g⁻¹ x.supp, show A.onPt g _ ∈ A.D by
    rwa [← A.onPt_mul, inv_mul_cancel, A.onPt_one]⟩

lemma dense_unif (m) :
    Dense {w | S.unif w ∈ Set.range (j S m).cp} :=
  dense_aux (arrangement S m) S.unif
    (continuous_iff_continuousAt.mpr fun w => (S.chart_unif w).continuousAt)
    (fun V => S.dense_unif V.isOpen) (nonempty_initial S m)

lemma dense_j (m) : DenseRange (j S m).cp :=
  ((S.surj_unif m).denseRange.dense_image
    (continuous_iff_continuousAt.mpr fun w => (S.chart_unif w).continuousAt)
    (dense_unif S m)).mono (Set.image_preimage_subset _ _)

omit [NeZero M] in
lemma move_pair {α : Type} (p q i j : α) (h : p ≠ q) (k : i ≠ j) :
    ∃ σ : Equiv.Perm α, σ p = i ∧ σ q = j := by
  obtain ⟨σ, e⟩ := Equiv.Perm.exists_extending_pair
    (fun b : Bool => if b then p else q) (fun b => if b then i else j)
    (by rintro (_ | _) (_ | _) <;> simp [h, Ne.symm h])
    (by rintro (_ | _) (_ | _) <;> simp [k, Ne.symm k])
  exact ⟨σ, e true, e false⟩

lemma avoids (w : KCover m) (hw : S.unif w ∈ Set.range (j S m).cp)
    (i k : Fin (m+1)) (hne : i ≠ k) (b : ZMod M) :
    (S.exp w.1 (vt w.2 i - vt w.2 k)).val ≠ (S.P b).pt (S.u w.1).val := by
  cases m with
  | zero => exact False.elim (hne (by omega))
  | succ m =>
    intro e
    obtain ⟨σ, h0, hL⟩ := move_pair _ _ _ _ (sep m) hne.symm
    let g : G M (m+1) := ⟨σ, fun s => if s = 0 then b else 0⟩
    have h := (mem_initial ..).mp ((range_j ..).mp hw g)
    rw [act_unif] at h
    refine h (fixed_of_zero S w.1 (affine g w.1 w.2) ?_)
    simp only [affine, Fin.succ_last, shift, g, hL, h0, ite_eq_right (Ne.symm (sep m)),
      ite_true, ZMod.val_zero, Nat.cast_zero, zero_mul, add_zero]
    rw [← sub_sub, map_sub, sub_eq_zero]
    exact AGp.pt.ext (e.trans (S.P_u ..))

lemma avoids_support (w : KCover m) (hw : S.unif w ∈ Set.range (j S m).cp)
    (i k : Fin (m+1)) (hne : i ≠ k) (b : ZMod M) :
    (S.exp w.1 (vt w.2 i - vt w.2 k)).val.support ∉ Set.range (S.P b) := by
  intro h
  have : LocallyOfFiniteType (S.P b ≫ S.E.alg.π) := by rw [S.P_π]; infer_instance
  have : LocallyOfFiniteType (S.P b) := locallyOfFiniteType_of_comp _ S.E.alg.π
  obtain ⟨y, hy⟩ := ((S.P b).ac_mem_range _).mpr h
  have hb := congrArg (S.E.alg.π.pt) hy
  rw [← Scheme.pt.pt_comp, S.P_π, Scheme.pt.pt_id, AGp.pt.property] at hb
  subst y
  exact avoids S w hw i k hne b hy.symm

open Standard

variable {S} (D : EdgeData S)

def edgeVal (i : CycleIndex M m) (k : Fin (m+1)) (w : KCover m) : ℂ :=
  (S.exp w.1 (vt w.2 k - vt w.2 (D.tail i k))).val.eval (D.edge m (i.2 k))

lemma exists_unit (i : CycleIndex M m) (k : Fin (m+1)) :
    ∃ f : W S m ⟶ T, ∀ x w, S.unif w = (j S m).cp x →
      (valT (f.cp x) : ℂ) = edgeVal D i k w := by
  obtain ⟨d, -, hd⟩ := ((realized_vt S k).sub (realized_vt S (D.tail i k))).toE
  let u := j S m ≫ d
  let a := D.edge m (i.2 k)
  have reg (x : (W S m).cp) : S.E.alg.X.RegAt (u.cp x).supp a ∧
      IsUnit (a (u.cp x).supp) := by
    refine D.edge_unit _ _ _ ?_
    by_cases hm : m = 0
    · exact .inl hm
    obtain ⟨w, hw⟩ := S.surj_unif m ((j S m).cp x)
    unfold u
    rw [cp_comp, ← hw, hd]
    exact .inr (avoids_support S w ⟨x, hw.symm⟩ k _ (D.tail_ne hm i k).symm)
  have h : CPRegular (fun _ => True) (fun x => (u.cp x).val.eval a) :=
    CPRegular.of_eval ⟨⊤, fun _ => .rfl⟩ u.base.hom a (fun x _ => (reg x).1) (fun _ _ => rfl)
  obtain ⟨f, hf⟩ := h.torus (fun _ => trivial)
    (fun x => ((reg x).2.map (u.cp x).val.evalOs).ne_zero)
  refine ⟨f, fun x w e => (hf x).trans ?_⟩
  unfold u
  dsimp only
  rw [cp_comp, ← e, hd]
  rfl

def unit (i : CycleIndex M m) (k : Fin (m+1)) : W S m ⟶ T :=
  (exists_unit D i k).choose

lemma unit_eval (i : CycleIndex M m) (k : Fin (m+1)) (x : (W S m).cp)
    (w : KCover m) (h : S.unif w = (j S m).cp x) :
    (valT ((unit D i k).cp x) : ℂ) = edgeVal D i k w :=
  (exists_unit D i k).choose_spec x w h

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Vertices

/-! ## Coordinates and determinants -/

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Vertices

variable {M m : ℕ}

abbrev CoordV (m : ℕ) := Fin (m+1) → ℂ

def fiber (p : CoordV m) (i : Fin m) := p i.succ

lemma vt_fiber (p : CoordV m) (i) : vt (fiber p) i = vertex p i := by
  induction i using Fin.cases <;> simp [vertex, fiber]

lemma vertex_add (p q : CoordV m) (i) :
    vertex (p + q) i = vertex p i + vertex q i := by
  unfold vertex
  split <;> simp

lemma vertex_smul (z : ℂ) (p : CoordV m) (i) :
    vertex (z • p) i = z * vertex p i := by
  unfold vertex
  split <;> simp

variable (g : G M m)

def lin : CoordV m →L[ℂ] CoordV m :=
  LinearMap.toContinuousLinearMap {
    toFun p := Fin.cons (p 0) (affine g (p 0) (fiber p))
    map_add' p q := by
      funext i
      induction i using Fin.cases <;>
        simp [affine, shift, vt_fiber, vertex_add]
      ring
    map_smul' z p := by
      funext i
      induction i using Fin.cases <;>
        simp [affine, shift, vt_fiber, vertex_smul]
      ring }

@[simp] lemma lin_zero (p) : lin g p 0 = p 0 := rfl
lemma lin_succ (p) (i : Fin m) :
    lin g p i.succ = affine g (p 0) (fiber p) i := by simp [lin]

variable {ι : Type} [DecidableEq ι] [Fintype ι]

private def centered (A : Matrix ι ι ℂ) (o p : ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j => if i = o then A p j else A i j - A o j

private lemma det_centered (A : Matrix ι ι ℂ) (o p : ι) :
    (centered A o p).det = A.det := by
  have h : (centered A o o).det = A.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun i => if i = o then 0 else -1) o (by simp) fun i j => ?_
    by_cases hi : i = o <;> simp [hi, centered, sub_eq_add_neg]
  rcases eq_or_ne p o with rfl | hp
  · exact h
  refine Eq.trans ?_ h
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const
    (fun i => if i = o then 1 else 0) p (ite_eq_right hp) fun i j => ?_
  by_cases hi : i = o <;> simp [hi, centered, hp]

lemma det_lin (v : Fin (m+1) → CoordV m) :
    (Matrix.of fun i j => lin g (v j) i).det =
      (χ M m g : ℂ) * (Matrix.of fun i j => v j i).det := by
  let A := Matrix.of fun i j => vertex (v j) i + v j 0
  let C := centered (A.submatrix g.perm id) 0 (g.perm.symm 0)
  have hA : A.det = (Matrix.of fun i j => v j i).det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun i => if i = 0 then 0 else 1) 0 (by simp) fun i j => ?_
    by_cases h : i = 0 <;> simp [A, vertex, h]
  have hC : C.det = (χ M m g : ℂ) * A.det := by
    simp [C, det_centered, Matrix.det_permute, χ]
  rw [← hA, ← hC]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const
    (fun i => (g.b i).val - ((g.b 0).val : ℂ)) 0 (by simp) fun i j => ?_
  have h0 : C 0 j = v j 0 := by simp [C, centered, A, vertex]
  rw [h0]
  induction i using Fin.cases with
  | zero => simp [h0]
  | succ i =>
    simp [C, centered, A, lin_succ, affine, shift, vt_fiber]
    ring

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Vertices
