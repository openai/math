module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dispatch.Fountain

/-!
Bottling wells.

The compatible larger crown makes the truncated well-reading fee
available. Scale it enough that the probe can be within payment
distance of its top only if we can reach the wing.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dispatch

open Wall
attribute [local instance 2000] Rise.sceneSMul

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {q : Nat.Primes}
  {l : S.Scope q}

private def sweet (c x : ℝ) := max (2 * x / c - 1) 0

private lemma sweet_self {c : ℝ} (hc : 0 < c) : sweet c c = 1 := by
  unfold sweet
  rw [mul_div_cancel_right₀ _ hc.ne']
  norm_num

private lemma sweet_lt {x c : ℝ} (hc : 0 < c) (hx : x < c) : sweet c x < 1 := by
  refine max_lt ?_ one_pos
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hc]
  linarith

private lemma sweet_mono {c : ℝ} (hc : 0 < c) : Monotone (sweet c) := by
  intro x y h
  unfold sweet
  gcongr

variable {g : Rise l Unit} {z : g.Tags}
  {w : Wing (g.solo z)}
  {D : Diadem g} {k : Crown D}
  {c : Census}
  {allows : Province l → Prop}

private def stocked (z : g.Tags) (D : Diadem g) (c : Census)
    (allows : Province l → Prop) : Prop :=
  ∀ D' : Diadem g, ∀ k' : Crown D', c.accept k' → D'.Fits z →
    D'.stamp.Funded → D.floor = D'.floor → allows k'.province

variable (u v : ℕ) (d : S.clock.Panel → ℝ)

private lemma grows (z : g.Tags) {D' : Diadem g} {k' : Crown D'}
    (h : k.Unfurls k') :
    Worth.Grows ⟨g.solo z, u, v, d⟩ k.province k'.province := by
  intro y f hf
  obtain ⟨f',hf',agree⟩ := h g.one hf
  refine ⟨f',hf',?_⟩
  funext x
  change f' (k'.province.site (g.solo z) x) = f (k.province.site _ x)
  rw [k'.province_site, k.province_site]
  exact (agree ..).symm

variable [BrineAPI l]

private lemma bottled (hc : c.Basic) (hk : c.accept k)
    (ho : g.Ordinary) (hz : D.Fits z) (hf : D.stamp.Funded)
    (ha : stocked z D c allows)
    {a : ℝ} {W : Water g z} (ht : Water.Tall w a W)
    {M : ℝ} (hM : 0 ≤ M) :
    Worth.Salty ⟨g.solo z, u, v, d⟩ k.province allows
      (fun x => M * sweet W.cap (Water.reward W x)) := by
  obtain ⟨D',hz',hf',e,-,k',hk',h,hW⟩ :=
    k.salting hc hk ho hz hf {W} (by
      intro V hV
      rw [Finset.mem_singleton.mp hV]
      exact ⟨ht.valid, ht.unit⟩)
  obtain ⟨f,hf,read⟩ := hW W (by simp)
  refine ⟨_, ha D' k' hk' hz' hf' e, grows _ _ _ z h, _, hf.smul hM, ?_⟩
  funext x
  exact congrArg (M * ·) (read x).symm

private lemma pour (hc : c.Basic) (hk : c.accept k)
    (ho : g.Ordinary) (hz : D.Fits z) (hf : D.stamp.Funded)
    (ha : stocked z D c allows)
    {a : ℝ} {W : Water g z} (ht : Water.Tall w a W)
    {p : ℝ} (hp : 0 < p) :
    ∃ j : Spot (g.solo z),
      Spot.InFocus (Bay.Slide _)
        (Worth.Salty ⟨g.solo z, u, v, d⟩ k.province allows) w a p j ∧
      ∀ x, Water.reward W x = W.cap → j.fee x = j.top := by
  have pos := ht.valid.cap_pos
  let M := max p (p / (1 - sweet W.cap a))
  have lb : p ≤ M := le_max_left ..
  have posM : 0 ≤ M := hp.le.trans lb
  have key : M * sweet W.cap a ≤ M - p := by
    have := (div_le_iff₀ (sub_pos.mpr (sweet_lt pos ht.high))).mp
      (show p / _ ≤ M from le_max_right ..)
    linarith
  refine ⟨⟨_, M⟩,
    ⟨bottled u v d hc hk ho hz hf ha ht posM, lb, ?_, ?_⟩, ?_⟩
  · intro x
    exact mul_le_of_le_one_right posM
      ((sweet_mono pos (ht.valid.height_le _ _)).trans_eq (sweet_self pos))
  · intro x hx
    apply ht.reach
    by_contra! low
    exact hx.not_ge ((mul_le_mul_of_nonneg_left (sweet_mono pos low) posM).trans key)
  · intro x e
    simp only [e, sweet_self pos, mul_one]

theorem cellar (ff : Fountain l)
    (invariant : ∀ {g : Rise l Unit} {z : g.Tags}
      {D : Diadem g} (k : Crown D) (_ : D.Fits z)
      (x y : (g.solo z).Pair) (_ : Bay.Slide _ x y),
      k.province.site _ x = k.province.site _ y) :
    Spicy l := by
  classical
  constructor
  intro s g z D k allows c hc hk ho hz hf hs ha
  obtain ⟨q,u,v,d⟩ := s
  change q = _ at hs
  subst q
  refine ⟨⟨?_, ?_⟩, fun g _ x y h => congrArg g (invariant k hz x y h)⟩
  · exact ⟨_, ha _ _ hk hz hf rfl, Worth.grows_refl _ _, 0, .zero, rfl⟩
  · intro w a b p ha₀ hb hp
    obtain ⟨L,hL,full⟩ := ff.flight w ha₀ hb
    choose pour focus top using fun W : ↥L =>
      pour u v d hc hk ho hz hf ha (hL W W.2) hp
    refine ⟨L.attach.image pour, ?_, ?_⟩
    · intro _ hj
      obtain ⟨W,-,rfl⟩ := Finset.mem_image.mp hj
      exact focus W
    · intro x hx
      obtain ⟨W,hW,e⟩ := full x hx
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach L ⟨W,hW⟩), top _ x e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Dispatch
