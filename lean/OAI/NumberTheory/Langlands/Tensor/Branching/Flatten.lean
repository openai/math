module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Cone
public import OAI.NumberTheory.Langlands.Tensor.CurvatureAPI
public import OAI.NumberTheory.Langlands.Tensor.CurvatureExtensionAPI
public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
public import OAI.NumberTheory.Langlands.Tensor.WidthAPI
public import OAI.NumberTheory.Langlands.Tensor.TopologyCompact
public import OAI.NumberTheory.Langlands.Tensor.CalculusChange
public import OAI.NumberTheory.Langlands.Tensor.Diag

/-!
# Flattening for capacity

A Euclidean patch together with finitely many further sites.
We can flatten them into a larger Euclidean space, decreasing
distances and widths.

Choose a minimal price with patch distances fixed. Contracting
toward any patch site and renormalizing cannot increase prices,
hence must give equality. In particular distances scale exactly,
so we can cone the patch to one new site. Iterate.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open Filter Price

variable {X Y K : Type} [Field K]

public theorem width_le {p q : Price X K} {τ}
    (hp : p.WeakLaw τ) (hq : q.WeakLaw τ) (h : p ≤ q) (s) :
    p.width τ s ≤ q.width τ s := by
  by_cases hs : s.Nonempty
  · have k := le_iff.mp h (.diag s hs) (fun _ : Bool => 1)
    rw [hp.diag_one,hq.diag_one,WithBot.coe_le_coe] at k
    exact le_of_add_le_add_right ((mul_le_mul_iff_left₀ (Real.log_pos (by simp))).mp k)
  · simp [width,hs]

public theorem scale_gap_trivial (p : Price X K) {c : ℝ} (hc : 0 < c) (x y) :
    (p.scale c).gap .trivial x y = c * p.gap .trivial x y := by
  simpa [gap,width,Tariff.times_side] using p.scale_gap .trivial c hc x y

public theorem radial_le [PlacementAPI] {q : Price Y K} (hq : q.Law .trivial)
    (f g : X → Y) (o : Y) {t : ℝ} (ht : t ∈ Set.Ioc 0 1)
    (h₀ : ∀ x, q.gap .trivial o (g x) = t * q.gap .trivial o (f x))
    (h₁ : ∀ x, q.gap .trivial (g x) (f x) = (1-t) * q.gap .trivial o (f x)) :
    (q.along g).scale t⁻¹ ≤ q.along f := by
  have th := ht.1
  rw [le_iff]
  intro α _ A v
  by_cases hv : v = 0
  · rw [((hq.along g).scale_trivial (inv_pos.mpr th)).bot_iff.mpr hv]; exact bot_le
  rw [scale_eval,along_eval,along_eval]
  have h := hq.eval_convex rfl A v (fun _ => o) f g
    (sub_nonneg.mpr ht.2) th.le (sub_add_cancel _ _) h₀ h₁
  rw [Format.map_const,hq.single,Tariff.vec_trivial hv,mul_zero,zero_add] at h
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp (mt (hq.bot_iff (A:=A.map f)).mp hv)
  obtain ⟨b,hb⟩ := WithBot.ne_bot_iff_exists.mp (mt (hq.bot_iff (A:=A.map g)).mp hv)
  rw [←ha,←hb,←WithBot.coe_mul,WithBot.coe_le_coe] at h ⊢
  exact (inv_mul_le_iff₀ th).mpr h


public theorem minimal_price {s : Set (Price X K)} (hs : IsClosed s) {p} (hp : p ∈ s) :
    ∃ q, q ≤ p ∧ Minimal (· ∈ s) q := by
  suffices h : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ u ∈ s, ∀ z ∈ c, u ≤ z from
    zorn_le_nonempty₀ (α := (Price X K)ᵒᵈ) s h p hp
  intro c sub chain y hy
  let : Nonempty c := ⟨⟨y,hy⟩⟩
  let a (i : c) := s ∩ Set.Iic i.val
  have cl (i) : IsClosed (a i) := hs.inter isClosed_Iic
  have d : Directed (· ⊇ ·) a := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    obtain ⟨k,hk,hki,hkj⟩ := chain.directedOn i hi j hj
    exact ⟨⟨k,hk⟩, fun _ h => ⟨h.1, le_trans h.2 hki⟩, fun _ h => ⟨h.1, le_trans h.2 hkj⟩⟩
  obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed a d
    (fun i => ⟨_,sub i.property,le_refl i.val⟩)
    (fun i => compact_of_bounded (cl i) (fun t => ⟨_,fun _ h => h.2 t⟩)) cl
  rw [Set.mem_iInter] at hu
  exact ⟨u,(hu ⟨y,hy⟩).1, fun z hz => (hu ⟨z,hz⟩).2⟩


public theorem cat [CurvatureAPI] {Z : Type} [MetricSpace Z]
    (hg : HasSegments Z) {q : Price Z K} {τ} (hq : q.MetricLaw τ) (hn : τ.side = 0) :
    CAT Z where
  exists_between x y t ht := by
    obtain ⟨z,l,r⟩ := hg x y (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    exact ⟨_,ht,l,r⟩
  sq {x y z t} h w := by
    simpa only [hq.gap_eq] using hq.gap_sq hn (sub_nonneg.mpr h.ht.2)
      h.ht.1 (sub_add_cancel _ _) (by rw [hq.gap_eq,hq.gap_eq]; exact h.left)
      (by rw [hq.gap_eq,hq.gap_eq]; exact h.right) w

variable [CurvatureAPI] [ExtensionAPI] [PlacementAPI]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {p : Price X K} {B : Set E} {f : E → X}

private def patch (B : Set E) (f : E → X) : Set (Price X K) :=
  {p | p.Law .trivial ∧ ∀ x ∈ B, ∀ y ∈ B, p.gap .trivial (f x) (f y) = dist x y}

private theorem step (cv : Convex ℝ B) (b0 : (0:E) ∈ B)
    (hp : p ∈ patch B f) (r : X) :
    ∃ (Z : Type) (g : X → Z) (q : Price Z K)
      (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F)
      (j : E →ₗᵢ[ℝ] F) (S : Set F) (h : F → Z),
    q.along g ≤ p ∧ q ∈ patch S h ∧ Convex ℝ S ∧
    (∀ x ∈ B, j x ∈ S ∧ h (j x) = g (f x)) ∧ g r ∈ h '' S := by
  let : Nonempty X := ⟨r⟩
  have cl : IsClosed (patch (K:=K) B f) := by
    apply closed_limits
    intro l _ q tend h
    have ql := Law.limit tend (h.mono fun _ h => h.1)
    refine ⟨ql, fun x hx y hy => ?_⟩
    exact tendsto_nhds_unique_of_eventuallyEq
      (tendsto_gap tend ql.toWeakLaw _ _) tendsto_const_nhds
      (h.mono fun _ h => h.2 x hx y hy)
  obtain ⟨p',pp,⟨pl,iso⟩,mini⟩ := minimal_price cl hp
  obtain ⟨Z,m,-,hg,q,hq,g,rfl⟩ := pl.extension rfl
  have : CAT Z := cat hg hq rfl
  simp only [along_gap,hq.gap_eq] at iso
  suffices h : ∀ x ∈ B, ∀ z ∈ B, ∀ u v t,
      Between (g (f x)) (g (f z)) u t → Between (g (f x)) (g r) v t →
      dist u v = t * dist (g (f z)) (g r) by
    obtain ⟨F,_,_,_,j,S,h,c',inc,yr,iso'⟩ := enlarge (y:=g r) b0 cv
      (f:=g ∘ f) iso h
    exact ⟨Z,g,q,F,inferInstance,inferInstance,inferInstance,j,S,h,
      pp,⟨hq.toLaw,by simpa only [hq.gap_eq]⟩,c',inc,yr⟩
  intro x hx z hz u v t hu hv
  rcases hu.ht.1.eq_or_lt with rfl | th
  · have ux := dist_eq_zero.mp (hu.left.trans (zero_mul _))
    have vx := dist_eq_zero.mp (hv.left.trans (zero_mul _))
    rw [←ux,←vx,dist_self,zero_mul]
  choose k hk using fun y => CAT.exists_between (g (f x)) (g y) hu.ht
  have bm y (hy : y ∈ B) : mix x y t ∈ B :=
    cv hx hy (sub_nonneg.mpr hu.ht.2) th.le (sub_add_cancel _ _)
  have km y (hy : y ∈ B) : k (f y) = g (f (mix x y t)) := by
    apply (hk _).unique
    refine ⟨hu.ht,?_,?_⟩
    · rw [iso x hx _ (bm y hy),iso x hx y hy]
      exact (mix_between _ _ hu.ht).left
    · rw [iso _ (bm y hy) y hy,iso x hx y hy]
      exact (mix_between _ _ hu.ht).right
  have th' := inv_pos.mpr th
  have le := radial_le hq.toLaw g k _ ⟨th,hu.ht.2⟩
    (fun y => by rw [hq.gap_eq,hq.gap_eq]; exact (hk y).left)
    (fun y => by rw [hq.gap_eq,hq.gap_eq]; exact (hk y).right)
  have eq : (q.along k).scale t⁻¹ = q.along g := by
    refine le.antisymm (mini ⟨(hq.along k).scale_trivial th',?_⟩ le)
    intro a ha b hb
    rw [scale_gap_trivial _ th',along_gap,hq.gap_eq,km a ha,km b hb,
      iso _ (bm a ha) _ (bm b hb), mix,mix,dist_add_left,
      dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg th.le,
      inv_mul_cancel_left₀ th.ne',dist_eq_norm]
  have e := congrArg (fun s => gap s .trivial (f z) r) eq
  rw [scale_gap_trivial _ th',along_gap,along_gap,hq.gap_eq,hq.gap_eq] at e
  rw [hu.unique (hk _), hv.unique (hk _)]
  exact (inv_mul_eq_iff_eq_mul₀ th.ne').mp e

open Classical

private theorem iter [WidthAPI] {ι : Type} [Fintype ι]
    (s : Finset ι) (cv : Convex ℝ B) (b0 : (0:E) ∈ B) (hp : p ∈ patch B f)
    (y : ι → X) (hy : ∀ i ∉ s, y i ∈ f '' B) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (j : E →ₗᵢ[ℝ] F) (z : ι → F),
    (∀ x ∈ B, ∀ i, dist (j x) (z i) ≤ p.gap .trivial (f x) (y i)) ∧
    meanWidth (Finset.univ.image z) ≤ p.width .trivial (Finset.univ.image y) := by
  induction s using Finset.induction_on generalizing X E with
  | empty =>
    choose z hz eq using fun i => hy i (by simp)
    refine ⟨E,inferInstance,inferInstance,inferInstance,.id,z,?_,?_⟩
    · intro x hx i
      rw [←eq i,hp.2 x hx _ (hz i)]
      exact le_rfl
    rw [←hp.1.width_eq_patch rfl f cv hp.2,Finset.image_image,
      show f ∘ z = y from funext eq]
    intro x hx
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hx
    exact hz i
  | @insert i s _ ih =>
    obtain ⟨Z,g,q,F,_,_,_,j,S,h,le,qm,c',inc,yi⟩ := step cv b0 hp (y i)
    have s0 : (0:F) ∈ S := by simpa using (inc _ b0).1
    have hy' (a) (ha : a ∉ s) : g (y a) ∈ h '' S := by
      by_cases e : a = i
      · exact e ▸ yi
      obtain ⟨x,hx,xe⟩ := hy a (by simp [ha,e])
      rw [←xe]
      exact ⟨_,inc x hx⟩
    obtain ⟨G,_,_,_,k,z,b,w⟩ := ih c' s0 qm (g ∘ y) hy'
    have l := width_le (qm.1.along g).toWeakLaw hp.1.toWeakLaw le
    refine ⟨G,inferInstance,inferInstance,inferInstance,k.comp j,z,?_,?_⟩
    · intro x hx a
      refine (b _ (inc _ hx).1 a).trans ?_
      rw [(inc x hx).2,Function.comp_apply,←along_gap]
      exact l _
    · refine le_trans ?_ (l _)
      rw [along_width,Finset.image_image]
      exact w

/-- Flatten finitely many sites, with control of their width and
distances to the Euclidean patch. -/
public theorem flatten [WidthAPI] {ι : Type} [Fintype ι]
    (cv : Convex ℝ B) (b0 : (0:E) ∈ B) (hp : p.Law .trivial)
    (hf : ∀ x ∈ B, ∀ z ∈ B, p.gap .trivial (f x) (f z) = dist x z)
    (y : ι → X) :
    ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
      (_ : FiniteDimensional ℝ F) (j : E →ₗᵢ[ℝ] F) (z : ι → F),
    (∀ x ∈ B, ∀ i, dist (j x) (z i) ≤ p.gap .trivial (f x) (y i)) ∧
    meanWidth (Finset.univ.image z) ≤ p.width .trivial (Finset.univ.image y) :=
  iter Finset.univ cv b0 ⟨hp,hf⟩ y (by simp)

end OAI.NumberTheory.Langlands.Tensor.Branching
