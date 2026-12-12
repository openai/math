module

public import OAI.NumberTheory.Transcendence.Geo.QC.Push

/-!
# Stalk calculations for pushforward from a puncture

Near a point where the open complement is given by `t ≠ 0`,
stalk elements in a pushed module are detected after restriction,
and multiplication by `t` is bijective. A QC model for the module
supplies all stalk elements up to denominators.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology Function

namespace OAI.NumberTheory.Transcendence.ModSh

variable {X Y : Scheme.{0}} {M N : ModSh X.𝒪} {L : ModSh Y.𝒪}

structure Punctured (N : ModSh X.𝒪) (x : X) (t : X.𝒪.Raw) : Prop where
  sep {a b} : N.RegAt x a → N.RegAt x b →
    (∀ᶠ y in 𝓝 x, IsUnit (t y) → a y = b y) → a x = b x
  bijective : Bijective (fun a : N x => t x • a)

structure Puncture (u : M.Hom N) (x : X) (t : X.𝒪.Raw) : Prop where
  reg : X.𝒪.RegAt x t
  iso : ∀ᶠ y in 𝓝 x, IsUnit (t y) → Bijective (u y)
  target : N.Punctured x t

variable {x : X} {t : X.𝒪.Raw}

private lemma lift_regOn {W : Set X} (ho : IsOpen W) (l : ∀ y, M y → N y)
    (hl : ∀ y ∈ W, ∀ ⦃a⦄, M.RegAt y a → N.RegAt y (fun p => l p (a p)))
    (hi : ∀ y ∈ W, Bijective (l y)) {b} (hb : N.RegOn W b) :
    ∃ a, M.RegOn W a ∧ ∀ y ∈ W, l y (a y) = b y := by
  classical
  choose! a ha using (fun y hy => (hi y hy).2 (b y))
  refine ⟨a, fun y hy => ?_, ha⟩
  refine Sheets.regAt_reflect (hl y hy) (mem_of_superset (ho.mem_nhds hy)
    (fun z hz => (hi z hz).1)) ?_
  exact (hb hy).congr (mem_of_superset (ho.mem_nhds hy) (fun z hz => (ha z hz).symm))

section

variable {f : Y ⟶ X} {v : Map f.map𝒪 N L} (h : v.IsPush)
    (ht : X.𝒪.RegAt x t)
    (hn : ∀ᶠ y in 𝓝 x, y ∈ Set.range f → IsUnit (t y))

include h hn

include ht

lemma Map.IsPush.punctured : N.Punctured x t := by
  have sep : ∀ ⦃a b⦄, N.RegAt x a → N.RegAt x b →
    (∀ᶠ y in 𝓝 x, IsUnit (t y) → a y = b y) → a x = b x := by
    intro a b ha hb e
    obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp (ha.eventually.and
      (hb.eventually.and (hn.and e)))
    exact h.eq_raw ho (fun _ hy => (hW hy).1) (fun _ hy => (hW hy).2.1)
      (fun y hy => congrArg (v y) ((hW hy).2.2.2 ((hW hy).2.2.1 ⟨y,rfl⟩))) x hx
  refine ⟨@sep, ?inj, ?surj⟩
  case inj =>
    intro a b e
    obtain ⟨a,ha,rfl⟩ := N.exists_regAt a
    obtain ⟨b,hb,rfl⟩ := N.exists_regAt b
    exact sep ha hb (((ht.smul ha).eventuallyEq (ht.smul hb) e).mono
      (fun y ey ty => ty.smul_bijective.1 ey))
  case surj =>
    intro a
    obtain ⟨a,ha,rfl⟩ := N.exists_regAt a
    obtain ⟨W,hW,ho,hx⟩ := mem_nhds_iff.mp (ha.eventually.and (ht.eventually.and hn))
    have ra : N.RegOn W a := fun _ hy => (hW hy).1
    have rt : X.𝒪.RegOn W t := fun _ hy => (hW hy).2.1
    obtain ⟨b,hb,e⟩ := lift_regOn (ho.preimage f.continuous)
      (M := L) (fun y => (f.map𝒪.rawMap t y • ·))
      (fun y hy _ r => (f.map𝒪.regOn rt hy).smul r)
      (fun y hy => (((hW hy).2.2 ⟨y,rfl⟩).map (f.map𝒪 y)).smul_bijective)
      (v.regOn ra)
    obtain ⟨c,hc,ec⟩ := h.surj_raw ho hb
    refine ⟨c x, h.eq_raw ho (rt.smul hc) ra (fun y hy => ?_) x hx⟩
    change v y (t (f y) • c (f y)) = _
    rw [LinearMap.map_smulₛₗ, ← e y hy, ← ec y hy]
    rfl

end

namespace Puncture

variable {u : M.Hom N} (h : Puncture u x t) (q : M.QCAt x)

include h q

private lemma exists_extends {P : X → Prop} (hp : ∀ᶠ y in 𝓝 x, P y) :
    ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ (∀ y ∈ W, P y) ∧ M.Extends W t := by
  obtain ⟨V,hV,ho,hx⟩ := mem_nhds_iff.mp (hp.and (h.reg.eventually.and q.eventually))
  obtain ⟨W,ha,hx,i⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨V,ho⟩) hx
  exact ⟨W,W.isOpen,hx,fun _ hy => (hV (i hy)).1, extends_of_qcAt W.isOpen
    ha.isCompact ha.isQuasiSeparated (fun _ hy => (hV (i hy)).2.2)
    (fun _ hy => (hV (i hy)).2.1)⟩

lemma kill (a : M x) (e : u x a = 0) :
    ∃ n : ℕ, (t x)^n • a = 0 := by
  obtain ⟨a,ra,rfl⟩ := M.exists_regAt a
  obtain ⟨W,-,hx,r,ext⟩ := h.exists_extends q (ra.eventually.and
    (h.iso.and ((u.regAt ra).eventuallyEq (N.regAt_zero x) e)))
  obtain ⟨n,hn⟩ := ext.kill (fun y hy => (r y hy).1)
    (fun y hy tu => ((r y hy).2.1 tu).1 ((r y hy).2.2.trans (map_zero _).symm))
  exact ⟨n,hn x hx⟩

lemma extend (b : N x) :
    ∃ (n : ℕ) (a : M x), u x a = (t x)^n • b := by
  obtain ⟨b,rb,rfl⟩ := N.exists_regAt b
  obtain ⟨W,ho,hx,r,ext⟩ := h.exists_extends q (rb.eventually.and
    (h.iso.and h.reg.eventually))
  have o : IsOpen {y ∈ W | IsUnit (t y)} :=
    isOpen_iff_mem_nhds.mpr fun y hy => inter_mem (ho.mem_nhds hy.1)
      ((r y hy.1).2.2.eventually_isUnit hy.2)
  obtain ⟨a,ra,e⟩ := lift_regOn o (fun y => u y) (fun _ _ _ => u.regAt)
    (fun y hy => (r y hy.1).2.1 hy.2) (fun y hy => (r y hy.1).1)
  obtain ⟨n,c,rc,ec⟩ := ext.extend ra
  refine ⟨n,c x,h.target.sep (u.regAt (rc hx)) ((h.reg.pow n).smul rb) ?_⟩
  filter_upwards [ho.mem_nhds hx] with y hy tu
  change u y (c y) = _
  rw [ec y hy tu, map_smul, e y ⟨hy,tu⟩]
  rfl

end Puncture

lemma Punctured.pow_bijective (h : N.Punctured x t) (n : ℕ) :
    Bijective (fun a : N x => (t x)^n • a) := by
  induction n with
  | zero => simp only [pow_zero, one_smul]; exact bijective_id
  | succ n ih =>
    simp only [pow_succ, mul_smul]
    exact ih.comp h.bijective

lemma Map.puncture {f : Y ⟶ X} [IsOpenImmersion f] (w : Map f.map𝒪 M L)
    (hw : ∀ y, Bijective (w y)) (ht : X.𝒪.RegAt x t)
    (hn : ∀ᶠ p in 𝓝 x, p ∈ Set.range f ↔ IsUnit (t p)) :
    Puncture w.transpose x t := by
  have h := f.map𝒪.isPush_counitMod L
  refine ⟨ht, ?_, h.punctured ht (hn.mono fun _ e => e.mp)⟩
  filter_upwards [hn] with p e tu
  obtain ⟨y,rfl⟩ := e.mpr tu
  apply ((h.bijective_of_isInducing f.isOpenEmbedding.isInducing y).of_comp_iff' _).mp
  exact (congrArg Bijective (funext (w.counitMod_transpose y))).mpr (hw y)

end OAI.NumberTheory.Transcendence.ModSh
