module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Complex
public import OAI.NumberTheory.Transcendence.Geo.Betti.KunB
public import OAI.NumberTheory.Transcendence.Curves.DG.Tensor

/-!
# Fixed degree concentration; Gauge lemmas

Abbreviated Betti notation at a complex embedding.
Bookkeeping for concentration in one cohomological degree and for
agreement of two gauges on cohomology. Pro-concentration criterion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry MonoidalCategory Cell Function

variable {k : Type} [Field k] (s : k →+* ℂ)
variable {A B C : Cell (SchFT k)} {i j n : ℤ}

/-- We always work over a field, with a fixed complex embedding and complex coefficients. -/
abbrev H (A : Cell (SchFT k)) (i : ℤ) := A.HB (Sp.pt s) ℂ i
abbrev res (i : ℤ) (f : A ⟶ B) : H s B i →ₗ[ℂ] H s A i :=
  pullB (Sp.pt s) ℂ i f
abbrev isoH (i : ℤ) (e : A ≅ B) : H s B i ≃ₗ[ℂ] H s A i :=
  pullBIso (Sp.pt s) ℂ i e
abbrev shiftH (A : Cell (SchFT k)) (h : n+j=i) : H s (A.shift n) i ≃ₗ[ℂ] H s A j :=
  A.shiftB (Sp.pt s) ℂ h
abbrev bd (f : A ⟶ B) (h : i+1=j) : H s A i →ₗ[ℂ] H s (cone f) j :=
  δB (Sp.pt s) ℂ f h
abbrev cross (h : i+j=n) : H s A i →ₗ[ℂ] H s B j →ₗ[ℂ] H s (A ⊗ B) n :=
  crossB (Sp.pt s) ℂ h

lemma res_id (x : H s A i) : res s i (𝟙 A) x = x :=
  by unfold res pullB; rw [pullS_id]; rfl

lemma res_comp (f : A ⟶ B) (g : B ⟶ C) (x) :
    res s i (f ≫ g) x = res s i f (res s i g x) :=
  pullS_comp_apply ..

lemma isoH_apply (e : A ≅ B) (x) : isoH s i e x = res s i e.hom x := rfl

lemma res_sum {ι : Type*} (t : Finset ι) (f : ι → (A ⟶ B)) (x) :
    res s i (∑ z ∈ t, f z) x = ∑ z ∈ t, res s i (f z) x := by
  unfold res pullB
  rw [pullS_sum, LinearMap.sum_apply]

lemma exact_bd_in (f : A ⟶ B) (h : i+1=j) :
    Exact (bd s f h) (res s j (inCone f)) :=
  exact_δS_pullS _ _ _ _

lemma exact_in_res (f : A ⟶ B) (i : ℤ) :
    Exact (res s i (inCone f)) (res s i f) :=
  exact_pullS_pullS _ _ _ _

lemma exact_res_bd (f : A ⟶ B) (h : i+1=j) :
    Exact (res s i f) (bd s f h) :=
  exact_pullS_δS _ _ _ _

lemma shiftH_res (f : A ⟶ B) (h : n+j=i) (x) :
    shiftH s A h (res s i (shiftMap f n) x) = res s j f (shiftH s B h x) :=
  shiftS_pullS ..

lemma bd_res {D : Cell (SchFT k)} (f : A ⟶ B) (g : C ⟶ D) (a : A ⟶ C) (b : B ⟶ D)
    (w : a ≫ g = f ≫ b) (h : i+1=j) (x) :
    bd s f h (res s i a x) = res s j (coneMap f g a b w) (bd s g h x) :=
  δS_pullS ..

section
variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module ℂ M] [Module ℂ N] [Module ℂ P]
variable {f : M →ₗ[ℂ] N} {g : N →ₗ[ℂ] P}

lemma injEx (e : Exact f g) (h : Subsingleton M) : Injective g :=
  Cx.inj_of_exact_zero (f := f.toAddMonoidHom) (g := g.toAddMonoidHom) e h

lemma surjEx (e : Exact f g) (h : Subsingleton P) : Surjective f :=
  Cx.surj_of_exact_zero (f := f.toAddMonoidHom) (g := g.toAddMonoidHom) e h

lemma zeroEx (e : Exact f g) (h : Subsingleton M) (k : Subsingleton P) : Subsingleton N :=
  Cx.zero_of_exact_zero (f := f.toAddMonoidHom) (g := g.toAddMonoidHom) e h k
end

def Null (A : Cell (SchFT k)) : Prop := ∀ i, Subsingleton (H s A i)

lemma null_cone (f : A ⟶ B) : Null s (cone f) ↔ ∀ i, Bijective (res s i f) :=
  (coneLES (Betti.via (SFT.anFunctor (Sp.pt s)) ℂ) f).bijective_g_iff.symm

lemma Null.iso {s} (e : A ≅ B) (h : Null s B) : Null s A := fun i =>
  (isoH s i e).toEquiv.subsingleton_congr.mp (h i)

lemma van_tensor [KunB]
    (h : ∀ i j, i+j=n → Subsingleton (H s A i) ∨ Subsingleton (H s B j)) :
    Subsingleton (H s (A ⊗ B) n) := by
  refine kunB_subsingleton _ _ _ _ fun i j e => ?_
  rcases h i j e with h | h <;> infer_instance

lemma Null.tensor [KunB] {s} (h : Null s A) (B : Cell (SchFT k)) : Null s (A ⊗ B) :=
  fun _ => van_tensor _ fun _ _ _ => .inl (h _)

variable {D E : Type*} [Category* D] [Category* E]
variable {ι : Type*} [Fintype ι]

def SumId {X : Cell D} {Y : ι → Cell D} (p : ∀ i, X ⟶ Y i) (q : ∀ i, Y i ⟶ X) : Prop :=
  ∑ i, p i ≫ q i = 𝟙 X

lemma SumId.map {X : Cell D} {Y : ι → Cell D} {p : ∀ i, X ⟶ Y i} {q : ∀ i, Y i ⟶ X}
    (h : SumId p q) (d : DGF D E) :
    SumId (fun i => d.mapHom (p i)) (fun i => d.mapHom (q i)) := by
  let f : (X ⟶ X) →+ (d.obj X ⟶ d.obj X) :=
    ⟨⟨d.mapHom,d.mapHom_zero⟩,d.mapHom_add⟩
  have e := map_sum f (fun i => p i ≫ q i) Finset.univ
  unfold SumId at *
  rw [h] at e
  simp only [← d.mapHom_comp]
  exact e.symm.trans (d.mapHom_id _)

lemma SumId.detect {Y : ι → Cell (SchFT k)} {p : ∀ i, A ⟶ Y i} {q : ∀ i, Y i ⟶ A}
    (h : SumId p q) (x y : H s A n)
    (e : ∀ i, res s n (q i) x = res s n (q i) y) : x = y := by
  rw [← res_id s x, ← res_id s y, ← h, res_sum, res_sum]
  simp only [res_comp, e]

def Pure (n : ℤ) (A : Cell (SchFT k)) : Prop :=
  ∀ ⦃i⦄, i ≠ n → Subsingleton (H s A i)

lemma pure_unit : Pure s 0 (𝟙_ _) := by
  intro i hi
  have : Nonempty ((SFT.base _).pt (Sp.pt s)) := ⟨SFT.basePt _⟩
  exact (singleB _ _ i (SFT.base _)).toEquiv.subsingleton_congr.mpr
    (Betti.cohom_subsingleton_contractible hi)

variable {s}

lemma Null.pure (h : Null s A) : Pure s n A := fun _ _ => h _

namespace Pure

lemma iso (e : A ≅ B) (h : Pure s n B) : Pure s n A := fun i hi =>
  (isoH s i e).toEquiv.subsingleton_congr.mp (h hi)

lemma shift (h : Pure s n A) (t : ℤ) : Pure s (n+t) (A.shift t) := fun i hi =>
  (shiftH s A (add_sub_cancel t i)).toEquiv.subsingleton_congr.mpr (h (by omega))

lemma tensor [KunB] (h : Pure s i A) (k : Pure s j B) : Pure s (i+j) (A ⊗ B) :=
  fun _ hi => van_tensor _ fun a _ _ => by
    by_cases e : a = i
    · exact .inr (k (by omega))
    · exact .inl (h e)

lemma span {Y : ι → Cell (SchFT k)} {p : ∀ i, A ⟶ Y i} {q : ∀ i, Y i ⟶ A}
    (u : SumId p q) (h : ∀ i, Pure s n (Y i)) : Pure s n A :=
  fun _ hi => ⟨fun _ _ => u.detect s _ _ (fun i => (h i hi).elim ..)⟩

lemma cone (f : A ⟶ B) (a : Pure s (n-1) A) (b : Pure s n B) :
    Pure s n (cone f) := fun i hi =>
  zeroEx (exact_bd_in s f (sub_add_cancel i 1)) (a (by omega)) (b hi)

lemma target (f : A ⟶ B) (a : Pure s n A) (c : Pure s n (Cell.cone f)) :
    Pure s n B := fun _ hi =>
  zeroEx (exact_in_res s f _) (c hi) (a hi)

lemma source (f : A ⟶ B) (b : Pure s n B) (c : Pure s (n+1) (Cell.cone f)) :
    Pure s n A := fun _ hi =>
  zeroEx (exact_res_bd s f rfl) (b hi) (c (by omega))

end Pure

section

variable [HBFinite] (g : Gauge s)

abbrev act (A : Cell (SchFT k)) (i : ℤ) : Module.End ℂ (H s A i) :=
  g.actB A i

lemma act_res (f : A ⟶ B) (x) :
    act g _ _ (res s i f x) = res s i f (act g _ _ x) :=
  g.actB_pull ..

lemma act_shiftH (e : n+j=i) (x) :
    act g _ _ (shiftH s A e x) = shiftH s A e (act g _ _ x) :=
  g.actB_shift ..

lemma act_bd (f : A ⟶ B) (e : i+1=j) (x) :
    act g _ _ (bd s f e x) = bd s f e (act g _ _ x) :=
  g.actB_δ ..

lemma act_cross (e : i+j=n) (x : H s A i) (y : H s B j) :
    act g _ _ (cross s e x y) = cross s e (act g _ _ x) (act g _ _ y) :=
  g.actB_cross ..

lemma act_one (x : H s A i) : act (s := s) 1 A i x = x := by simp [act]

variable {g} {h : Gauge s}

lemma act_invlt (hg : g * g = 1) (x : H s A i) :
    act g A i (act g A i x) = x := by
  have e : act (g*g) A i x = x := by rw [hg, act_one]
  simpa [act] using e

def Agree (g h : Gauge s) (A : Cell (SchFT k)) : Prop :=
  ∀ i x, act g A i x = act h A i x

abbrev Fixed (g : Gauge s) (A : Cell (SchFT k)) := Agree g 1 A

lemma Fixed.on (t : Fixed g A) (x : H s A i) : act g A i x = x :=
  (t i x).trans (act_one _)

lemma Fixed.mk (t : ∀ i x, act g A i x = x) : Fixed g A :=
  fun _ _ => (t _ _).trans (act_one _).symm

lemma Fixed.both (a : Fixed g A) (b : Fixed h A) : Agree g h A :=
  fun _ _ => (a _ _).trans (b _ _).symm

lemma Null.agree (a : Null s A) : Agree g h A := fun i _ => (a i).elim ..

namespace Agree

lemma inj (f : A ⟶ B) (hf : ∀ i, Injective (res s i f)) (a : Agree g h A) :
    Agree g h B := by
  intro i x
  apply hf i
  rw [← act_res, ← act_res, a]

lemma iso (e : A ≅ B) (b : Agree g h B) : Agree g h A :=
  inj e.inv (fun _ => (isoH s _ e.symm).injective) b

lemma span {Y : ι → Cell (SchFT k)} {p : ∀ i, A ⟶ Y i} {q : ∀ i, Y i ⟶ A}
    (u : SumId p q) (a : ∀ i, Agree g h (Y i)) : Agree g h A := by
  intro i x
  apply u.detect s
  intro j
  rw [← act_res, ← act_res, a]

lemma shift (t : ℤ) (a : Agree g h A) : Agree g h (A.shift t) := by
  intro i x
  apply (shiftH s A (add_sub_cancel t i)).injective
  rw [← act_shiftH, ← act_shiftH, a]

lemma tensor [KunB] (a : Agree g h A) (b : Agree g h B) : Agree g h (A ⊗ B) := by
  intro i x
  induction x using crossB_induction with
  | zero => simp
  | cross i j e x y =>
    change act g _ _ (cross s e x y) = act h _ _ (cross s e x y)
    rw [act_cross, act_cross, a, b]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Agree

namespace Fixed

lemma unit : Fixed g (𝟙_ _) := by
  refine mk fun i x => ?_
  by_cases hi : i = 0
  · subst i
    unfold act
    rw [g.actB_unit]; rfl
  · exact (pure_unit s hi).elim ..

/-- Extensions fixed on both pieces are fixed (involutive gauge). -/
lemma middle (hg : g*g = 1) {f : H s A i →ₗ[ℂ] H s B j} {p : H s B j →ₗ[ℂ] H s C n}
    (ex : Exact f p) (ef : ∀ x, act g _ _ (f x) = f (act g _ _ x))
    (ep : ∀ x, act g _ _ (p x) = p (act g _ _ x))
    (a : Fixed g A) (c : Fixed g C) (x : H s B j) : act g _ _ x = x := by
  obtain ⟨z,hz⟩ := (ex (act g _ _ x - x)).mp (by rw [map_sub, ← ep, c.on, sub_self])
  have e := ef z
  rw [a.on, hz, map_sub, act_invlt hg] at e
  rw [sub_eq_sub_iff_add_eq_add, ← two_smul ℂ, ← two_smul ℂ] at e
  exact smul_right_injective _ (two_ne_zero' ℂ) e.symm

lemma source (hg : g*g = 1) (f : A ⟶ B) (b : Fixed g B) (c : Fixed g (cone f)) :
    Fixed g A :=
  mk fun _ => middle hg (exact_res_bd s f rfl) (act_res g _) (act_bd g _ _) b c

lemma target (hg : g*g = 1) (f : A ⟶ B) (a : Fixed g A) (c : Fixed g (cone f)) :
    Fixed g B :=
  mk fun _ => middle hg (exact_in_res s f _) (act_res g _) (act_res g _) c a

lemma cone (hg : g*g = 1) (f : A ⟶ B) (a : Fixed g A) (b : Fixed g B) :
    Fixed g (cone f) :=
  mk fun _ => middle hg (exact_bd_in s f (sub_add_cancel _ 1)) (act_bd g _ _) (act_res g _) a b

end Fixed

end

variable (s)

lemma res_cross {D : Cell (SchFT k)} (f : A ⟶ C) (g : B ⟶ D)
    (e : i+j=n) (x) (y) :
    res s n (f ⊗ₘ g) (cross s e x y) = cross s e (res s i f x) (res s j g y) :=
  pullS_crossS ..

/-! ## Fixed-degree exactness and DG functors -/

lemma bd_eq (f : A ⟶ B) (h : i+1=j) (x) :
    bd s f h x = - res s j (πCone f) ((shiftH s A ((add_comm ..).trans h)).symm x) :=
  δS_eq ..

section

variable (d : DGF D (SchFT k)) {X Y : Cell D}

abbrev DH (X : Cell D) (i : ℤ) := H s (d.obj X) i

abbrev DRes (i : ℤ) (f : X ⟶ Y) : DH s d Y i →ₗ[ℂ] DH s d X i :=
  res s i (d.mapHom f)

/-- Shift, oriented into the shifted object. -/
def enter (X : Cell D) (h : n+j=i) : DH s d X j ≃ₗ[ℂ] DH s d (X.shift n) i :=
  (shiftH s _ h).symm ≪≫ₗ isoH s _ (d.shiftIso X n)

lemma enter_apply (X : Cell D) (h : n+j=i) (x) :
    enter s d X h x =
      res s i (d.shiftIso X n).hom ((shiftH s _ h).symm x) := rfl

lemma enter_res (f : X ⟶ Y) (h : n+j=i) (x) :
    enter s d X h (DRes s d j f x) =
      DRes s d i (shiftMap f n) (enter s d Y h x) := by
  rw [enter_apply, enter_apply]
  unfold DRes
  rw [← res_comp, d.shiftIso_naturality, res_comp]
  refine congrArg _ ((shiftH s _ h).injective ?_)
  rw [shiftH_res, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

lemma enter_nat {d' : DGF D (SchFT k)} {a : ∀ X, d'.obj X ⟶ d.obj X}
    (w : d'.Natural d a) (X : Cell D) (h : n+j=i) (x) :
    enter s d' X h (res s j (a X) x) =
      res s i (a _) (enter s d X h x) := by
  rw [enter_apply, enter_apply, ← res_comp, w.shift, res_comp]
  refine congrArg _ ((shiftH s _ h).injective ?_)
  rw [shiftH_res, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

variable (f : X ⟶ Y) (t : ℤ)

lemma from_isoCone (x) :
    DRes s d t (inCone f) (isoH s _ (d.coneIso f) x) =
      res s t (inCone (d.mapHom f)) x := by
  rw [DRes, isoH_apply, ← res_comp, d.inCone_coneIso]

private def desusp (X : Cell D) : DH s d X (t-1) ≃ₗ[ℂ] DH s d (X.shift 1) t :=
  enter s d X (add_sub_cancel ..) ≪≫ₗ LinearEquiv.neg _

private lemma desusp_sq (x) :
    DRes s d t (πCone f) (desusp s d t X x) =
      isoH s t (d.coneIso f) (bd s (d.mapHom f) (sub_add_cancel t 1) x) := by
  rw [bd_eq, isoH_apply, map_neg, ← res_comp, d.coneIso_πCone, res_comp]
  unfold desusp
  rw [LinearEquiv.trans_apply, LinearEquiv.neg_apply, enter_apply, map_neg]

lemma exact_left :
    Exact (DRes s d t (shiftMap f 1)) (DRes s d t (πCone f)) := by
  refine Exact.of_ladder_linearEquiv_of_exact
    (e₁ := desusp s d t Y) (e₂ := desusp s d t X) (e₃ := isoH s _ (d.coneIso f))
    ?_ (LinearMap.ext (desusp_sq s d f t)) (exact_res_bd s _ _)
  refine LinearMap.ext fun x => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, desusp, LinearEquiv.trans_apply,
    LinearEquiv.neg_apply, map_neg, ← enter_res]

lemma exact_center :
    Exact (DRes s d t (πCone f)) (DRes s d t (inCone f)) :=
  Exact.of_ladder_linearEquiv_of_exact
    (e₁ := desusp s d t X) (e₂ := isoH s _ (d.coneIso f)) (e₃ := LinearEquiv.refl _ _)
    (LinearMap.ext (desusp_sq s d f t)) (LinearMap.ext (from_isoCone s d f t))
    (exact_bd_in s _ _)

lemma exact_right :
    Exact (DRes s d t (inCone f)) (DRes s d t f) :=
  Exact.of_ladder_linearEquiv_of_exact
    (e₁ := isoH s _ (d.coneIso f)) (e₂ := LinearEquiv.refl _ _) (e₃ := LinearEquiv.refl _ _)
    (LinearMap.ext (from_isoCone s d f t)) rfl (exact_in_res s _ _)
end

/-! ## Concentration in the colimit -/

structure ProDG (D : Type*) [Category* D] (k : Type) [Field k] where
  obj : ℕ → DGF D (SchFT k)
  π {u v} : u ≤ v → ∀ X, (obj v).obj X ⟶ (obj u).obj X
  trans {u v w} (h : u ≤ v) (k : v ≤ w) (X) :
    π (h.trans k) X = π k X ≫ π h X
  nat {u v} (h : u ≤ v) : (obj v).Natural (obj u) (π h)

namespace ProDG

variable (d : ProDG D k) {X Y Z : Cell D}
variable {u v w : ℕ}

lemma natural (h : u ≤ v) (f : X ⟶ Y) (x) :
    res s i (d.π h X) (DRes s (d.obj u) i f x) =
      DRes s (d.obj v) i f (res s i (d.π h Y) x) := by
  unfold DRes
  rw [← res_comp, ← DGF.Natural.comm (d.nat h) f, res_comp]

/-- Every stage dies in the given degree after enough transitions. -/
def Dies (X : Cell D) (i : ℤ) : Prop :=
  ∀ u, ∃ v, ∃ h : u ≤ v, ∀ x, res s i (d.π h X) x = 0

def Concentrated (n : ℤ) (X : Cell D) : Prop :=
  ∀ ⦃i⦄, i ≠ n → d.Dies s X i

variable {s d}

lemma Dies.of_zero (h : ∀ u, Subsingleton (DH s (d.obj u) X i)) :
    d.Dies s X i := fun u => ⟨u,le_rfl,fun _ => (h _).elim ..⟩

lemma dies_shift (e : n+j=i) :
    d.Dies s (X.shift n) i ↔ d.Dies s X j := by
  constructor
  · intro h u
    obtain ⟨v,hv,k⟩ := h u
    refine ⟨v,hv,fun x => (enter s (d.obj v) X e).injective ?_⟩
    rw [enter_nat s _ (d.nat hv), k, map_zero]
  · intro h u
    obtain ⟨v,hv,k⟩ := h u
    refine ⟨v,hv,fun x => ?_⟩
    obtain ⟨x,rfl⟩ := (enter s (d.obj u) X e).surjective x
    rw [← enter_nat s _ (d.nat hv), k, map_zero]

lemma Dies.middle (f : X ⟶ Y) (g : Y ⟶ Z)
    (ex : ∀ u, Exact (DRes s (d.obj u) i g) (DRes s (d.obj u) i f))
    (hz : d.Dies s Z i) (hx : d.Dies s X i) :
    d.Dies s Y i := by
  intro u
  obtain ⟨v,hv,kv⟩ := hx u
  obtain ⟨w,hw,kw⟩ := hz v
  refine ⟨w,hv.trans hw,fun x => ?_⟩
  obtain ⟨z,hz⟩ := (ex v (res s i (d.π hv Y) x)).mp (by rw [← natural, kv])
  rw [d.trans hv hw Y, res_comp, ← hz, natural, kw, map_zero]

lemma Dies.span {Y : ι → Cell D} {p : ∀ i, X ⟶ Y i} {q : ∀ i, Y i ⟶ X}
    (e : SumId p q) (h : ∀ a, d.Dies s (Y a) i) : d.Dies s X i := by
  intro u
  choose v hv kv using fun a => h a u
  let w := max u (Finset.univ.sup v)
  have hw (a) : v a ≤ w :=
    (Finset.le_sup (f := v) (Finset.mem_univ a)).trans (le_max_right ..)
  refine ⟨w,le_max_left ..,fun x => ?_⟩
  apply (e.map (d.obj w)).detect s
  intro a
  rw [map_zero]
  change DRes s (d.obj w) i (q a) _ = _
  rw [← natural, d.trans (hv a) (hw a), res_comp, kv, map_zero]

namespace Concentrated

lemma shift (t : ℤ) (h : d.Concentrated s n X) :
    d.Concentrated s (n+t) (X.shift t) :=
  fun i hi => (dies_shift (add_sub_cancel ..)).mpr (h (by omega))

lemma span {Y : ι → Cell D} {p : ∀ i, X ⟶ Y i} {q : ∀ i, Y i ⟶ X}
    (e : SumId p q) (h : ∀ a, d.Concentrated s n (Y a)) :
    d.Concentrated s n X := fun _ hi => Dies.span e (fun a => h a hi)

lemma source (f : X ⟶ Y) (y : d.Concentrated s n Y)
    (z : d.Concentrated s (n+1) (cone f)) : d.Concentrated s n X :=
  fun i hi => (dies_shift (n := 1) rfl).mp
    (Dies.middle _ _ (fun _ => exact_left s _ f _)
      (y.shift 1 (by omega)) (z (by omega)))

lemma target (f : X ⟶ Y) (x : d.Concentrated s n X)
    (z : d.Concentrated s n (cone f)) : d.Concentrated s n Y :=
  fun _ hi => Dies.middle _ _ (fun _ => exact_right s _ f _) (z hi) (x hi)

lemma conical (f : X ⟶ Y) (x : d.Concentrated s (n-1) X)
    (y : d.Concentrated s n Y) : d.Concentrated s n (cone f) :=
  fun _ hi => Dies.middle _ _ (fun _ => exact_center s _ f _) (x.shift 1 (by omega)) (y hi)

lemma tensor [KunB]
    (e : ∀ u, (d.obj u).obj X ≅ A ⊗ (d.obj u).obj Y)
    (w : ∀ {u v} (h : u ≤ v), d.π h X ≫ (e u).hom = (e v).hom ≫ (𝟙 A ⊗ₘ d.π h Y))
    (y : d.Concentrated s i Y) (a : Pure s j A) :
    d.Concentrated s (i+j) X := by
  intro n hn u
  obtain ⟨v,h,k⟩ := y (i := n-j) (by omega) u
  refine ⟨v,h,fun x => ?_⟩
  obtain ⟨x,rfl⟩ := (isoH s _ (e u)).surjective x
  rw [isoH_apply, ← res_comp, w h, res_comp]
  suffices res s n (𝟙 A ⊗ₘ d.π h Y) x = 0 by rw [this, map_zero]
  induction x using crossB_induction with
  | zero => rw [map_zero]
  | add _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | cross p q e x z =>
    change res _ _ _ (cross s e x z) = _
    rw [res_cross, res_id]
    by_cases hp : p = j
    · have hq : q = n-j := by omega
      subst q
      rw [k, map_zero]
    · rw [(a hp).elim x 0, map_zero, LinearMap.zero_apply]

end Concentrated

end ProDG

/-! ## A two-filtration criterion for extending Gauge agreement

For the cellular filtration, think of
* `t`: total
* `p`: fibre
* `r`: total relative fibre.

To extend agreement of two involutions on total through a
cellular step, use both
* vertical exactness (the step is a cone), and
* horizontal exactness (`r → t → p` on cohomology).

No compatibility between these exact sequences required.
-/

variable (p t r : DGF D (SchFT k)) {X Y : Cell D}

def Row (X : Cell D) : Prop :=
  ∃ (a : p.obj X ⟶ t.obj X) (b : t.obj X ⟶ r.obj X),
    ∀ i, Exact (res s i b) (res s i a)

lemma row_of_cone (a : p.obj X ⟶ t.obj X) (e : cone a ≅ r.obj X) :
    Row s p t r X := by
  refine ⟨a, inCone a ≫ e.hom, fun i x => (exact_in_res s a i x).trans ?_⟩
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨z,rfl⟩ := (isoH s i e).surjective z
    exact ⟨z,res_comp ..⟩
  · rintro ⟨z,rfl⟩
    exact ⟨_,(res_comp ..).symm⟩

variable [HBFinite] {s}

structure State (g h : Gauge s) (n : ℤ) (X : Cell D) : Prop where
  pf : Fixed h (p.obj X)
  ptop : ∀ i, n < i → Subsingleton (DH s p X i)
  ra : Agree g h (r.obj X)
  rtop : ∀ i, n+1 < i → Subsingleton (DH s r X i)
  agree : Agree g h (t.obj X)

namespace State

variable {p t r} {g h : Gauge s}

lemma zero (P : Null s (p.obj X)) (T : Null s (t.obj X)) (R : Null s (r.obj X)) :
    State p t r g h n X :=
  ⟨P.agree, fun _ _ => P _, R.agree, fun _ _ => R _, T.agree⟩

lemma replace (f : X ⟶ Y) (x : State p t r g h n X)
    (P : Null s (p.obj (cone f))) (T : Null s (t.obj (cone f))) (R : Null s (r.obj (cone f))) :
    State p t r g h n Y := by
  have inj (d : DGF D (SchFT k)) (h : Null s (d.obj (cone f))) (i) :
      Injective (res s i (d.mapHom f)) := injEx (exact_right s d f i) (h i)
  exact
    { pf := Agree.inj _ (inj _ P) x.pf
      ptop := fun i hi => ⟨fun _ _ => inj _ P i ((x.ptop i hi).elim ..)⟩
      ra := Agree.inj _ (inj _ R) x.ra
      rtop := fun i hi => ⟨fun _ _ => inj _ R i ((x.rtop i hi).elim ..)⟩
      agree := Agree.inj _ (inj _ T) x.agree }

/-- If the two involutions have discrepancy landing in the plus part for
`g` and vanishing on differences `h x - x`, they agree. -/
private lemma trick (hg : g*g = 1) (hh : h*h = 1) (x : H s A i)
    (fixed : act g _ _ (act g _ _ x - act h _ _ x) = act g _ _ x - act h _ _ x)
    (kills : act g _ _ (act h _ _ x - x) = act h _ _ (act h _ _ x - x)) :
    act g _ _ x = act h _ _ x := by
  rw [map_sub, act_invlt hg] at fixed
  rw [map_sub, map_sub, act_invlt hh, sub_eq_sub_iff_sub_eq_sub, ← neg_sub x, fixed,
      neg_sub, sub_eq_sub_iff_add_eq_add, ← two_smul ℂ, ← two_smul ℂ] at kills
  exact smul_right_injective _ (two_ne_zero' ℂ) kills.symm

lemma step (hg : g*g = 1) (hh : h*h = 1)
    (row : ∀ X, Row s p t r X)
    (f : X ⟶ Y) (x : State p t r g h (n-1) X)
    (pureP : Pure s n (p.obj (cone f)))
    (fixp : Fixed g (p.obj (cone f))) (fixp' : Fixed h (p.obj (cone f)))
    (pureR : Pure s (n+1) (r.obj (cone f))) (agr : Agree g h (r.obj (cone f))) :
    State p t r g h n Y := by
  -- Fibre.
  have fixY : Fixed h (p.obj Y) :=
    Fixed.target hh (p.mapHom f) x.pf (Agree.iso (p.coneIso f).symm fixp')
  have topY i (hi : n < i) : Subsingleton (DH s p Y i) :=
    zeroEx (exact_right s p f i) (pureP hi.ne') (x.ptop i (by omega))
  -- Relative. The two adjacent terms have disjoint support.
  have agrY : Agree g h (r.obj Y) := by
    intro i y
    by_cases hi : i = n+1
    · obtain ⟨z,hz⟩ := surjEx (exact_right s r f i) (x.rtop i (by omega)) y
      rw [← hz, DRes, act_res, act_res, agr]
    · apply injEx (exact_right s r f i) (pureR hi)
      rw [DRes, ← act_res, ← act_res, x.ra]
  refine ⟨fixY, topY, agrY,
    fun i hi => zeroEx (exact_right s r f i) (pureR hi.ne') (x.rtop i (by omega)), ?_⟩
  -- Total.
  obtain ⟨a,b,w⟩ := row Y
  intro i y
  have key (z : DH s t Y i) (hz : res s i a z = 0) : act g _ _ z = act h _ _ z := by
    obtain ⟨u,rfl⟩ := (w i z).mp hz
    rw [act_res, act_res, agrY]
  by_cases hi : i = n+1
  · exact key y ((topY i (by omega)).elim ..)
  apply trick hg hh y
  · -- The discrepancy lifts vertically to the cone of this step.
    obtain ⟨z,hz⟩ := (exact_right s t f i (act g _ _ y - act h _ _ y)).mp
      (by rw [DRes, map_sub, ← act_res, ← act_res, x.agree, sub_self])
    obtain ⟨c,d,v⟩ := row (cone f)
    have e : act g _ _ z = z := by
      -- At degree i, cone-total injects into cone-fibre.
      apply injEx (v i) (pureR hi)
      rw [← act_res, fixp.on]
    rw [← hz, DRes, act_res, e]
  · -- h-differences come horizontally from the relative.
    apply key
    rw [map_sub, ← act_res, fixY.on, sub_self]

end State

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
