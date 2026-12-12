module

public import OAI.NumberTheory.Transcendence.Geo.Cx.BCSum
public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact

/-!
# Flat scalar extension and long exact sequences

Five lemma and stability properties for cohomological base change (`Hom.HBC`).
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence

variable {R S : Type*} [CommRing R] [CommRing S]
  {σ : R →+* S}

namespace IsBC

variable {M M' N N' : Type*}
  [AddCommMonoid M] [AddCommMonoid M'] [AddCommMonoid N] [AddCommMonoid N']
  [Module R M] [Module R M'] [Module S N] [Module S N']
  {f : M → N} {g : M' → N'}

lemma of_equiv_square (hf : IsBC σ f)
    (a : M ≃ₗ[R] M') (b : N ≃ₗ[S] N')
    (h : ∀ x, b (f x) = g (a x)) :
    IsBC σ g :=
  ((of_linearEquiv b).comp (hf.comp (of_linearEquiv a.symm))).congr
    (by simp) (fun y => by simp [h])

lemma iff_equiv_square (a : M ≃ₗ[R] M') (b : N ≃ₗ[S] N')
    (h : ∀ x, b (f x) = g (a x)) :
    IsBC σ f ↔ IsBC σ g :=
  ⟨fun hf => hf.of_equiv_square a b h,
    fun hg => hg.of_equiv_square a.symm b.symm (fun y => by apply b.injective; simp [h])⟩

lemma iff_bijective_square (a : M →ₗ[R] M') (b : N →ₗ[S] N')
    (h : ∀ x, b (f x) = g (a x))
    (ha : Function.Bijective a) (hb : Function.Bijective b) :
    IsBC σ f ↔ IsBC σ g :=
  iff_equiv_square (.ofBijective a ha) (.ofBijective b hb) h

end IsBC

namespace Cx

namespace Hom

variable {X : Cx} {X' : Cx} {Y : Cx} {Y' : Cx}
  [X.Scalar R] [X'.Scalar R] [Y.Scalar S] [Y'.Scalar S]
  {f : X ⟶ₖ Y} {g : X' ⟶ₖ Y'}

variable {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'}

lemma isBC_iff_square (ha : a.Linear R) (hb : b.Linear S)
    (qa : a.Qiso) (qb : b.Qiso) (w : b.comp f = g.comp a) (i : ℤ) :
    IsBC σ (f.H i) ↔ IsBC σ (g.H i) := by
  refine IsBC.iff_bijective_square (a.HLinear ha i) (b.HLinear hb i) ?_ (qa i) (qb i)
  have h := congrArg (fun k => k.H i) w
  rw [comp_H, comp_H] at h
  exact DFunLike.congr_fun h

lemma HBC.of_square (hf : f.HBC σ) (hg : g.Semilinear σ)
    (ha : a.Linear R) (hb : b.Linear S) (qa : a.Qiso) (qb : b.Qiso)
    (w : b.comp f = g.comp a) :
    g.HBC σ :=
  ⟨hg, fun i => (isBC_iff_square ha hb qa qb w i).mp (hf.isBC i)⟩

lemma hbc_iff_square (hf : f.Semilinear σ) (hg : g.Semilinear σ)
    (ha : a.Linear R) (hb : b.Linear S) (qa : a.Qiso) (qb : b.Qiso)
    (w : b.comp f = g.comp a) :
    f.HBC σ ↔ g.HBC σ :=
  ⟨fun h => h.of_square hg ha hb qa qb w,
    fun h => ⟨hf, fun i => (isBC_iff_square ha hb qa qb w i).mpr (h.isBC i)⟩⟩

lemma hbc_iff_bij_square
    (ha : a.Linear R) (hb : b.Linear S)
    (ha' : ∀ i, Function.Bijective (a.f i)) (hb' : ∀ i, Function.Bijective (b.f i))
    (w : b.comp f = g.comp a) :
    f.HBC σ ↔ g.HBC σ := by
  have semi : f.Semilinear σ ↔ g.Semilinear σ := by
    have h (i : ℤ) (x : X.E i) : b.f i (f.f i x) = g.f i (a.f i x) :=
      congrArg (fun k => k.f i x) w
    constructor
    · intro hf i r x
      obtain ⟨y,rfl⟩ := (ha' i).2 x
      rw [← ha.map_smul, ← h, ← h, hf.map_smul, hb.map_smul]
    · intro hg i r x
      apply (hb' i).1
      rw [hb.map_smul, h, h, ha.map_smul, hg.map_smul]
  have iffBC := isBC_iff_square (σ := σ) ha hb
    (qiso_of_bijective _ ha') (qiso_of_bijective _ hb') w
  exact ⟨fun h => ⟨semi.mp h.semi, fun i => (iffBC i).mp (h.isBC i)⟩,
    fun h => ⟨semi.mpr h.semi, fun i => (iffBC i).mpr (h.isBC i)⟩⟩

lemma isBC_shift_iff (f : X ⟶ₖ Y) {i j n : ℤ} (h : i + n = j) :
    IsBC σ ((f.shift n).H i) ↔ IsBC σ (f.H j) :=
  IsBC.iff_equiv_square
    { shift.HEquiv X h with map_smul' := shift.HEquiv_smul h }
    { shift.HEquiv Y h with map_smul' := shift.HEquiv_smul h }
    (HEquiv_shift f h)

lemma HBC.shift (hf : f.HBC σ) (n : ℤ) :
    (f.shift n).HBC σ :=
  ⟨hf.semi.shift n, fun _ => (isBC_shift_iff f rfl).mpr (hf.isBC _)⟩

lemma hbc_of_acyclic (hf : f.Semilinear σ) (hx : X.Acyclic) (hy : Y.Acyclic) :
    f.HBC σ := by
  refine ⟨hf, fun i => ?_⟩
  have := hx i
  have := hy i
  exact IsBC.of_subsingleton ..

end Hom

universe u v

lemma Hom.hbc_iff_iso_square {X X' : Cx.{u}} {Y Y' : Cx.{v}}
    [X.Scalar R] [X'.Scalar R] [Y.Scalar S] [Y'.Scalar S]
    {f : X ⟶ₖ Y} {g : X' ⟶ₖ Y'}
    (a : X ≅ X') (b : Y ≅ Y') (ha : a.hom.Linear R) (hb : b.hom.Linear S)
    (w : b.hom.comp f = g.comp a.hom) :
    f.HBC σ ↔ g.HBC σ :=
  Hom.hbc_iff_bij_square ha hb (iso_bijective a) (iso_bijective b) w

/-! ## Long exact sequences -/

namespace LES

variable {A B C : ℤ → Type*}
  [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
  {f : ∀ i, A i →+ B i} {g : ∀ i, B i →+ C i}
  {δ : ∀ ⦃i j⦄, i+1=j → C i →+ A j} {e : LES f g δ}

structure Linear (_e : LES f g δ) (R : Type*) [Ring R]
    [∀ i, Module R (A i)] [∀ i, Module R (B i)] [∀ i, Module R (C i)] : Prop where
  f_smul (i : ℤ) (r : R) (x : A i) : f i (r • x) = r • f i x
  g_smul (i : ℤ) (r : R) (x : B i) : g i (r • x) = r • g i x
  δ_smul ⦃i j : ℤ⦄ (h : i+1=j) (r : R) (x : C i) : δ h (r • x) = r • δ h x

variable [∀ i, Module R (A i)] [∀ i, Module R (B i)] [∀ i, Module R (C i)]

private def Linear.linF (L : e.Linear R) (i : ℤ) : A i →ₗ[R] B i where
  __ := f i
  map_smul' := L.f_smul i

private def Linear.linG (L : e.Linear R) (i : ℤ) : B i →ₗ[R] C i where
  __ := g i
  map_smul' := L.g_smul i

private def Linear.linδ (L : e.Linear R) ⦃i j : ℤ⦄ (h : i+1=j) : C i →ₗ[R] A j where
  __ := δ h
  map_smul' := L.δ_smul h

namespace Maps

variable {A' B' C' : ℤ → Type*}
  [∀ i, AddCommGroup (A' i)] [∀ i, AddCommGroup (B' i)] [∀ i, AddCommGroup (C' i)]
  {f' : ∀ i, A' i →+ B' i} {g' : ∀ i, B' i →+ C' i}
  {δ' : ∀ ⦃i j⦄, i+1=j → C' i →+ A' j} {e' : LES f' g' δ'}
variable [∀ i, Module S (A' i)] [∀ i, Module S (B' i)] [∀ i, Module S (C' i)]

variable {a : ∀ i, A i →+ A' i} {b : ∀ i, B i →+ B' i} {c : ∀ i, C i →+ C' i}

lemma left_isBC (m : e.Maps e' a b c)
    (flat : σ.Flat) (L : e.Linear R) (L' : e'.Linear S)
    (hb : ∀ i, IsBC σ (b i)) (hc : ∀ i, IsBC σ (c i))
    (i) (ha : ∀ (r : R) x, a i (r • x) = σ r • a i x) :
    IsBC σ (a i) :=
  let h := sub_add_cancel i 1
  IsBC.five
    (L.linG _) (L.linδ h) (L.linF i) (L.linG i)
    (L'.linG _) (L'.linδ h) (L'.linF i) (L'.linG i)
    (hb _).linearMap (hc _).linearMap { a i with map_smul' := ha }
    (hb i).linearMap (hc i).linearMap flat
    (DFunLike.congr_fun (m.comm_g _)) (DFunLike.congr_fun (m.comm_δ h))
    (DFunLike.congr_fun (m.comm_f i)) (DFunLike.congr_fun (m.comm_g i))
    (e.right h) (e.left h) (e.mid i) (e'.right h) (e'.left h) (e'.mid i)
    (hb _) (hc _) (hb i) (hc i)

lemma mid_isBC (m : e.Maps e' a b c)
    (flat : σ.Flat) (L : e.Linear R) (L' : e'.Linear S)
    (ha : ∀ i, IsBC σ (a i)) (hc : ∀ i, IsBC σ (c i))
    (i) (hb : ∀ (r : R) x, b i (r • x) = σ r • b i x) :
    IsBC σ (b i) :=
  let h := sub_add_cancel i 1
  IsBC.five
    (L.linδ h) (L.linF i) (L.linG i) (L.linδ rfl)
    (L'.linδ h) (L'.linF i) (L'.linG i) (L'.linδ rfl)
    (hc _).linearMap (ha i).linearMap { b i with map_smul' := hb }
    (hc i).linearMap (ha _).linearMap flat
    (DFunLike.congr_fun (m.comm_δ h)) (DFunLike.congr_fun (m.comm_f i))
    (DFunLike.congr_fun (m.comm_g i)) (DFunLike.congr_fun (m.comm_δ rfl))
    (e.left h) (e.mid i) (e.right rfl) (e'.left h) (e'.mid i) (e'.right rfl)
    (hc _) (ha i) (hc i) (ha _)

lemma right_isBC (m : e.Maps e' a b c)
    (flat : σ.Flat) (L : e.Linear R) (L' : e'.Linear S)
    (ha : ∀ i, IsBC σ (a i)) (hb : ∀ i, IsBC σ (b i))
    (i) (hc : ∀ (r : R) x, c i (r • x) = σ r • c i x) :
    IsBC σ (c i) :=
  IsBC.five
    (L.linF i) (L.linG i) (L.linδ rfl) (L.linF _)
    (L'.linF i) (L'.linG i) (L'.linδ rfl) (L'.linF _)
    (ha i).linearMap (hb i).linearMap { c i with map_smul' := hc }
    (ha _).linearMap (hb _).linearMap flat
    (DFunLike.congr_fun (m.comm_f i)) (DFunLike.congr_fun (m.comm_g i))
    (DFunLike.congr_fun (m.comm_δ rfl)) (DFunLike.congr_fun (m.comm_f _))
    (e.mid i) (e.right rfl) (e.left rfl) (e'.mid i) (e'.right rfl) (e'.left rfl)
    (ha i) (hb i) (ha _) (hb _)

end Maps
end LES

variable {X : Cx} {Y : Cx} {Z : Cx}
  [X.Scalar R] [Y.Scalar R] [Z.Scalar R]
  {X' : Cx} {Y' : Cx} {Z' : Cx}
  [X'.Scalar S] [Y'.Scalar S] [Z'.Scalar S]
  {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'} {c : Z ⟶ₖ Z'}

namespace LES.Maps

variable {f : ∀ i, X.H i →+ Y.H i} {g : ∀ i, Y.H i →+ Z.H i}
  {δ : ∀ ⦃i j⦄, i+1=j → Z.H i →+ X.H j} {e : LES f g δ}
variable {f' : ∀ i, X'.H i →+ Y'.H i} {g' : ∀ i, Y'.H i →+ Z'.H i}
  {δ' : ∀ ⦃i j⦄, i+1=j → Z'.H i →+ X'.H j} {e' : LES f' g' δ'}

lemma left_hbc (m : e.Maps e' a.H b.H c.H)
    (flat : σ.Flat) (L : e.Linear R) (L' : e'.Linear S)
    (ha : a.Semilinear σ) (hb : b.HBC σ) (hc : c.HBC σ) :
    a.HBC σ :=
  ⟨ha, fun i => m.left_isBC flat L L' hb.isBC hc.isBC i ha.H_smul⟩

lemma mid_hbc (m : e.Maps e' a.H b.H c.H)
    (flat : σ.Flat) (L : e.Linear R) (L' : e'.Linear S)
    (ha : a.HBC σ) (hb : b.Semilinear σ) (hc : c.HBC σ) :
    b.HBC σ :=
  ⟨hb, fun i => m.mid_isBC flat L L' ha.isBC hc.isBC i hb.H_smul⟩

lemma right_hbc (m : e.Maps e' a.H b.H c.H)
    (flat : σ.Flat) (L : e.Linear R) (L' : e'.Linear S)
    (ha : a.HBC σ) (hb : b.HBC σ) (hc : c.Semilinear σ) :
    c.HBC σ :=
  ⟨hc, fun i => m.right_isBC flat L L' ha.isBC hb.isBC i hc.H_smul⟩

end LES.Maps

namespace ShortExact

variable {f : X ⟶ₖ Y} {g : Y ⟶ₖ Z} {f' : X' ⟶ₖ Y'} {g' : Y' ⟶ₖ Z'}

lemma linear_les (e : ShortExact f g) (hf : f.Linear R) (hg : g.Linear R) :
    e.les.Linear R :=
  ⟨fun _ => hf.H_smul, fun _ => hg.H_smul, fun _ _ => e.δ_smul hf hg⟩

lemma left_hbc (e : ShortExact f g) (e' : ShortExact f' g')
    (flat : σ.Flat)
    (hf : f.Linear R) (hg : g.Linear R) (hf' : f'.Linear S) (hg' : g'.Linear S)
    (u : f'.comp a = b.comp f) (v : g'.comp b = c.comp g)
    (ha : a.Semilinear σ) (hb : b.HBC σ) (hc : c.HBC σ) :
    a.HBC σ :=
  (e.maps e' a b c u v).left_hbc flat (e.linear_les hf hg) (e'.linear_les hf' hg') ha hb hc

lemma mid_hbc (e : ShortExact f g) (e' : ShortExact f' g')
    (flat : σ.Flat)
    (hf : f.Linear R) (hg : g.Linear R) (hf' : f'.Linear S) (hg' : g'.Linear S)
    (u : f'.comp a = b.comp f) (v : g'.comp b = c.comp g)
    (ha : a.HBC σ) (hb : b.Semilinear σ) (hc : c.HBC σ) :
    b.HBC σ :=
  (e.maps e' a b c u v).mid_hbc flat (e.linear_les hf hg) (e'.linear_les hf' hg') ha hb hc

lemma right_hbc (e : ShortExact f g) (e' : ShortExact f' g')
    (flat : σ.Flat)
    (hf : f.Linear R) (hg : g.Linear R) (hf' : f'.Linear S) (hg' : g'.Linear S)
    (u : f'.comp a = b.comp f) (v : g'.comp b = c.comp g)
    (ha : a.HBC σ) (hb : b.HBC σ) (hc : c.Semilinear σ) :
    c.HBC σ :=
  (e.maps e' a b c u v).right_hbc flat (e.linear_les hf hg) (e'.linear_les hf' hg') ha hb hc

end ShortExact

namespace fiber

variable {f : X ⟶ₖ Y} {g : X' ⟶ₖ Y'} [Fact (f.Linear R)] [Fact (g.Linear S)]

lemma linear_les : (les f).Linear R :=
  ⟨fun _ => linear_π.H_smul, fun _ => (Fact.out : f.Linear R).H_smul, fun _ _ => δ_smul⟩

lemma hbc_map (w : g.comp a = b.comp f) (flat : σ.Flat)
    (ha : a.HBC σ) (hb : b.HBC σ) :
    (map a b w).HBC σ :=
  (maps a b w).left_hbc flat linear_les linear_les
    (semilinear_map _ _ _ ha.semi hb.semi) ha hb

end fiber
end Cx
end OAI.NumberTheory.Transcendence
