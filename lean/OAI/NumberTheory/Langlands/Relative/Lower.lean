module

public import OAI.NumberTheory.Langlands.Relative.Trace
public import OAI.NumberTheory.Langlands.CFT.CohomologyCyclic
public import OAI.NumberTheory.Langlands.CFT.IsInflation.Inflation

/-!
# Relative classes on lowering the level

Given a projection `G → G'` with kernel `H`, compare the relative
classes at `G` and `G'`. The norm on `H` has the same effect on
`H²(G,A)` as multiplication by `|H|`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Relative

open GroupTheory.Langlands

open CFT

section Norm

variable {G A : Type} [Group G] [CommGroup A]
  (ρ : Act G A) (H : Subgroup G) [H.Normal] [Fintype H]

theorem equiv_subNorm : Equivariant ρ ρ (.id _) (coeffNorm (ρ.comp H.subtype)) := by
  intro g a
  change (∏ h : H, ρ h (ρ g a)) = ρ g (∏ h : H, ρ h a)
  rw [map_prod]
  refine Fintype.prod_equiv (MulAut.conjNormal g⁻¹).toEquiv _ _ fun h => ?_
  change _ = ρ g (ρ (MulAut.conjNormal g⁻¹ h) a)
  rw [← act_mul, ← act_mul, MulAut.conjNormal_apply, inv_inv, mul_assoc, mul_inv_cancel_left]

private theorem square {a b c d e f g i j k : A}
    (h₁ : a * b = c * d) (h₂ : e * b = f * g) (h₃ : i * j = k * g) :
    a / e * (f / k) = c / i * (d / j) := by
  rw [div_mul_div_comm, div_mul_div_comm, ← h₁, h₃, div_eq_div_iff_mul_eq_mul]
  calc
    _ = a * (f * g) * k := by ac_rfl
    _ = _ := by rw [← h₂]; ac_rfl

private theorem slide (z : Z2 ρ) {x y h i j : G}
    (hi : x * i = h * x) (hj : y * j = i * y) :
    z.val h x / z.val x i * ρ x (z.val i y / z.val y j) =
      ρ h (z.val x y) / z.val x y * (z.val h (x * y) / z.val (x * y) j) := by
  have e := z.prop x i y
  rw [hi, ← hj] at e
  rw [map_div]
  exact square (z.prop h x y) e (z.prop x y j)

/- A correction cochain: for each h ∈ H,
compare the two ways across the square h·x = x·h', and take the product. -/
private theorem section_delta (z : Z2 ρ) :
    ∃ b : G → A, ∀ x y, b x * ρ x (b y) =
      coeffNorm (ρ.comp H.subtype) (z.val x y) / z.val x y ^ Fintype.card H * b (x * y) := by
  let r (x : G) : MulAut H := MulAut.conjNormal x⁻¹
  have twist (x : G) (h : H) : x * ↑(r x h) = h * x := by
    unfold r
    rw [MulAut.conjNormal_apply, inv_inv, mul_assoc, mul_inv_cancel_left]
  let c x (h : H) := z.val h x / z.val x (r x h)
  refine ⟨fun x => ∏ h, c x h, fun x y => ?_⟩
  dsimp only
  rw [← (r x).toEquiv.prod_comp (c y), map_prod]
  change _ = (∏ h : H, ρ h (z.val x y)) / _ * _
  rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_div_distrib,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun h _ => ?_
  have mul : r (x * y) h = r y (r x h) := by
    rw [show r (x * y) = r y * r x by unfold r; rw [mul_inv_rev, map_mul]]
    rfl
  dsimp only [c]
  rw [mul]
  exact slide ρ z (twist x h) (twist y _)

theorem map_subNorm (u : H2 ρ) :
    H2.map ρ ρ _ _ (equiv_subNorm ρ H) u = u ^ Nat.card H := by
  obtain ⟨z, rfl⟩ := H2.mk_surjective ρ u
  obtain ⟨b, hb⟩ := section_delta ρ H z
  rw [H2.map_mk, Nat.card_eq_fintype_card, ← map_pow, ← div_eq_one, ← map_div, H2.mk_eq_one]
  refine ⟨b, Subtype.ext ?_⟩
  funext x y
  rw [delta_apply, hb, mul_div_cancel_right]
  rfl

end Norm

variable {E G A : Type} [Group E] [Group G] [CommGroup A]
  {p : E →* G} {ρ : Act G A} (R : Relative p ρ)
variable {E' G' A' : Type} [Group E'] [Group G'] [CommGroup A']
  {p' : E' →* G'} {ρ' : Act G' A'} (R' : Relative p' ρ')

/-- Comparing classes across a norm. -/
theorem cls_norm (f : G →* G') (φ : E →* E') (i : A' →* A)
    (hi : Equivariant ρ' ρ f i) [Fintype f.ker]
    (hp : ∀ x, p' (φ x) = f (p x))
    (hc : ∀ x, p x = 1 → coeffNorm (ρ.comp f.ker.subtype) (R.ψ x) = i (R'.ψ (φ x))) :
    H2.map ρ' ρ f i hi R'.cls = R.cls ^ Nat.card f.ker := by
  rw [← R.cls_natural R' f φ ρ _ i (equiv_subNorm ρ f.ker) hi hp hc, map_subNorm]

theorem trace_conj (H : Subgroup G) [H.Normal] [Finite H]
    (x : E) (y : H.comap p) :
    (R.res H).trace (MulAut.conjNormal x y) =
      ρ (p x) ((R.res H).trace y) := by
  refine (R.res H).trace_iso (R.res H)
    (MulAut.conjNormal (p x)).toMonoidHom (MulAut.conjNormal x).toMonoidHom (ρ (p x))
    (MulAut.conjNormal (p x)).bijective ?_ ?_ y
  · intro z
    apply Subtype.ext
    change p (x * z * x⁻¹) = p x * p z * (p x)⁻¹
    rw [map_mul, map_mul, map_inv]
  · intro z hz
    rw [res_psi, res_psi]
    change R.ψ (x * z * x⁻¹) = _
    rw [← div_eq_mul_inv]
    exact R.conj x ((sub_eq_one_iff H _).mp hz)

variable (f : G →* G') (i : A' →* A)

/-- Relative data obtained by lowering, using transfer. -/
@[expose] def Lowers (S : Relative (f.comp p) ρ') : Prop :=
  ∀ x : f.ker.comap p, i (S.ψ x) = (R.res f.ker).trace x

theorem exists_lower [Finite f.ker] (h : IsInflation ρ' ρ f i) :
    ∃ S : Relative (f.comp p) ρ', R.Lowers f i S := by
  have ex (x : E) : ∃ a, ∀ hx, i a = (R.res f.ker).trace ⟨x, hx⟩ := by
    by_cases hx : x ∈ f.ker.comap p
    · obtain ⟨a, ha⟩ := h.invariants ((R.res f.ker).trace ⟨x, hx⟩)
        (fun g hg => (R.res f.ker).trace_fixed _ ⟨g, hg⟩)
      exact ⟨a, fun _ => ha⟩
    · exact ⟨1, fun h' => (hx h').elim⟩
  choose b hb using ex
  have key (x : f.ker.comap p) : i (b x) = (R.res f.ker).trace x := hb x x.prop
  refine ⟨⟨h.surjective.comp R.surj, b, ?_, ?_⟩, key⟩
  · intro x y hx hy
    apply h.injective
    rw [map_mul, hb x hx, hb y hy, ← map_mul]
    rw [← key]; rfl
  · intro x y hy
    apply h.injective
    rw [MonoidHom.comp_apply, h.equivariant, hb y hy, ← trace_conj, div_eq_mul_inv]
    rw [← key]; rfl

variable {R f i} {S : Relative (f.comp p) ρ'}

theorem Lowers.psi (h : R.Lowers f i S) [Fintype f.ker] (x) (hx : p x = 1) :
    i (S.ψ x) = coeffNorm (ρ.comp f.ker.subtype) (R.ψ x) := by
  let y : f.ker.comap p := ⟨x, show f (p x) = 1 by rw [hx, map_one]⟩
  refine (h y).trans ?_
  rw [(R.res f.ker).trace_ker y ((sub_eq_one_iff f.ker y).mpr hx), res_psi]
  rfl

theorem Lowers.cls (h : R.Lowers f i S) (hi : Equivariant ρ' ρ f i) [Finite f.ker] :
    H2.map ρ' ρ f i hi S.cls = R.cls ^ Nat.card f.ker := by
  let := Fintype.ofFinite f.ker
  exact R.cls_norm S f (.id _) i hi (fun _ => rfl) (fun x hx => (h.psi x hx).symm)

theorem Lowers.trace (h : R.Lowers f i S) [Finite G] (x) :
    i (S.trace x) = R.trace x := by
  have e : i.comp S.kerHom = (R.res f.ker).trace := MonoidHom.ext h
  rw [R.trace_ver_res f.ker, Relative.trace, map_ver, e]
  rfl

theorem fixed_iff (h : IsInflation ρ' ρ f i) (x : A') :
    (∀ g, ρ g (i x) = i x) ↔ ∀ g, ρ' g x = x := by
  simp_rw [← h.equivariant _ _, h.injective.eq_iff]
  symm
  exact h.surjective.forall

theorem vanH1_lower (h : IsInflation ρ' ρ f i) (hv : VanH1 ρ) : VanH1 ρ' := by
  intro c hc
  obtain ⟨a, ha⟩ := hv (fun g => i (c (f g))) (by
    intro g g'
    dsimp only
    rw [map_mul, hc, map_mul, h.equivariant])
  have hj : i (c 1) = 1 := by
    have e := ha 1
    rwa [map_one, act_one, div_self'] at e
  obtain ⟨x, rfl⟩ := h.invariants a fun g hg => by rw [← div_eq_one, ← ha, show f g = 1 from hg, hj]
  refine ⟨x, fun g => ?_⟩
  obtain ⟨g, rfl⟩ := h.surjective g
  apply h.injective
  rw [map_div, h.equivariant]
  exact ha g

variable (ρ f)

theorem exists_descent (hf : Function.Surjective f) :
    ∃ B : Subgroup A, ∃ τ : Act G' B, IsInflation τ ρ f B.subtype := by
  let B : Subgroup A := {
    carrier := {a | ∀ g, f g = 1 → ρ g a = a}
    one_mem' := fun _ _ => map_one _
    mul_mem' := fun hx hy g hg => by rw [map_mul, hx g hg, hy g hg]
    inv_mem' := fun hx g hg => by rw [map_inv, hx g hg] }
  choose s hs using fun g => hf g
  let m (g : G') : Monoid.End B :=
    ((ρ (s g)).comp B.subtype).codRestrict _ fun a k hk => by
      change ρ k (ρ (s g) a) = ρ (s g) a
      apply act_injective ρ (s g)⁻¹
      rw [act_inv_act, ← act_mul, ← act_mul]
      exact a.prop _ (by simp [hk])
  have eq (g) (a : B) : (m (f g) a : A) = ρ g a := by
    change ρ (s (f g)) a = _
    apply act_injective ρ g⁻¹
    rw [act_inv_act, ← act_mul]
    exact a.prop _ (by simp [hs])
  refine ⟨B, ⟨⟨m, ?_⟩, ?_⟩, eq, hf, Subtype.val_injective,
    fun a ha => ⟨⟨a, ha⟩, rfl⟩⟩
  · refine MonoidHom.ext fun a => Subtype.ext ?_
    change (m 1 a : A) = a
    rw [← map_one f, eq, act_one]
  · intro x y
    obtain ⟨x, rfl⟩ := hf x
    obtain ⟨y, rfl⟩ := hf y
    refine MonoidHom.ext fun a => Subtype.ext ?_
    change (m (f x * f y) a : A) = m (f x) (m (f y) a)
    rw [← map_mul, eq, eq, eq, act_mul]

end OAI.NumberTheory.Langlands.Relative
