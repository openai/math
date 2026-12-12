module

import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.Algebra.Algebra.Hom.Rat

public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Blocks
public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Origin

/-!
# Restriction of scalars models

Join conjugate representations to produce a rational one. Its
system can be given a de Rham basis normalized compatibly with
the coefficient action. This realizes restriction of scalars,
also exhibiting its universal property.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Companions

open Matrix Groups
open Function (Injective Surjective Bijective)

variable {K k : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

open Module Arith Arith.Local Deep Filter
variable {E : IntermediateField ℚ ℂ}
variable {d : Type} [DecidableEq d] [Fintype d]

variable {geo : Pred K}
variable {U : Fam (Tag K) n}

lemma extends_embedding [NumberField E] (l : E →+* ℂ) :
    ∃ σ : GalC, ∀ x : E, σ (x : ℂ) = l x := by
  obtain ⟨σ,h⟩ := Fields.exists_extend l.toRatAlgHom
    (.inl ((trdeg_eq_zero_iff.mpr inferInstance).trans_lt Cardinal.aleph0_pos))
  exact ⟨σ.toRingEquiv,h⟩

section Conjugate

variable {Y : Sys K m}

lemma Presents.conjugate [NumberField E] {f} (hf : Presents E Y U f)
    (l : E →+* ℂ) :
    ∃ g : Y.group →* GL n ℂ, Regular g ∧ ∀ σ : GalC, (∀ e : E, σ (e : ℂ) = l e) →
      ∀ x y : Y.group, twist σ x.val = y.val → twist σ (f x) = g y := by
  obtain ⟨τ,hτ⟩ := extends_embedding l
  let t : Y.group →* Y.group := {
    toFun := fun y => ⟨twist τ.symm y.val, Y.definedOver_group _ (.rat _) y.property⟩
    map_one' := Subtype.ext (twist_one _)
    map_mul' := fun _ _ => Subtype.ext (twist_mul ..) }
  refine ⟨{
    toFun := fun y => twist τ (f (t y))
    map_one' := by simp
    map_mul' := by simp
  }, hf.reg.conjugate_on τ (Y.definedOver_group _ (.rat _)), ?_⟩
  intro σ hσ x y hy
  have hfix : Fixes (σ.trans τ.symm) E := by
    intro e
    change τ.symm (σ (e : ℂ)) = (e : ℂ)
    rw [hσ, ← hτ, τ.symm_apply_apply]

  have h : twist (σ.trans τ.symm) (f x) = f (t y) :=
    hf.rat.twist_eq hfix (by rw [twist_trans, hy]; rfl)
  change _ = twist τ (f (t y))
  rw [← h, twist_trans, twist_twist_symm]

variable (b : Basis d ℚ E)

lemma Presents.expand [NumberField E] {f} (hf : Presents E Y U f) :
    ∃ g : Y.group →* GL (n × d) ℂ,
      Regular g ∧ RationalOn (⊥ : IntermediateField ℚ ℂ) g ∧
      (∀ x, Respects b (g x).val) ∧
      (code Y g).Inter U (pick b n (algebraMap E ℂ)) := by
  choose F r t using hf.conjugate
  let g := gatherHom b F
  refine ⟨g, ?_, ?_, fun x => respects_gatherHom b F x, ?_⟩
  · apply regular_units_hom
    change Regular (fun x => gatherBlocks b fun l => (F l x).val)
    exact regular_finsetSum _ fun l _ =>
      (regular_const.matrix_mul (r l).units_val).matrix_mul regular_const
  · apply rationalOn_iff.mpr
    intro σ _ x y hy
    apply Units.ext
    apply picks_ext b
    intro l
    obtain ⟨τ,hτ⟩ := extends_embedding l
    let z : Y.group := ⟨twist τ.symm y.val, Y.definedOver_group _ (.rat _) y.property⟩
    let l' := σ.symm.toRingHom.comp l
    have hz : twist τ z.val = y.val := twist_twist_symm ..
    have he : twist σ (F l' x) = F l y := by
      rw [← t l τ hτ z y hz,
          ← t l' (τ.trans σ.symm) (fun e => congrArg σ.symm (hτ e)) z x,
          twist_trans, twist_twist_symm]
      rw [twist_trans, hz, ← hy, twist_symm_twist]
    have e : (F l' x).val.map σ.toRingHom = (F l y).val := congrArg Units.val he
    have p := congrArg (·.map σ.toRingHom) (pick_gatherHom b F l' x)
    rw [Matrix.map_mul, Matrix.map_mul, map_pick,
        show σ.toRingHom.comp l' = l from RingHom.ext fun _ => σ.apply_symm_apply _, e] at p
    exact p.trans (pick_gatherHom b F l y).symm
  · intro i
    let x := tagPt Y i
    have e := t (algebraMap E ℂ) (.refl _) (fun _ => rfl) x x (twist_refl _)
    rw [twist_refl] at e
    rw [← hf.eq]
    change _ = (f x).val * pick b n (algebraMap E ℂ)
    rw [e]
    exact pick_gatherHom b F _ x

end Conjugate

section Rational

lemma span_subset_zClosure_of_add {W : Type} [AddCommMonoid W] [Module ℂ W]
    [Preaffine W] [RegularAdd W] [RegularSMul ℂ W]
    (s : Set W) (h0 : 0 ∈ s) (ha : ∀ x ∈ s, ∀ y ∈ s, x + y ∈ s) :
    (Submodule.span ℂ s : Set W) ⊆ zClosure s := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx => exact subset_zClosure hx
  | zero => exact subset_zClosure h0
  | add x y _ _ hx hy =>
    have m : Set.MapsTo (fun xy => xy.1 + xy.2) (s ×ˢ s) s :=
      fun _ h => ha _ h.1 _ h.2
    exact regular_add.mapsTo_zClosure m (x:=(x,y)) (by rw [zClosure_prod]; exact ⟨hx,hy⟩)
  | smul c x _ hx =>
    let N := Set.range (Nat.cast : ℕ → ℂ)
    have hN : zClosure N = Set.univ :=
      zClosure_eq_univ_of_infinite (Set.infinite_range_of_injective Nat.cast_injective)
    have m : Set.MapsTo (fun xy => xy.1 • xy.2) (N ×ˢ s) s := by
      rintro ⟨a,y⟩ ⟨⟨k,rfl⟩,hy⟩
      change (k : ℂ) • y ∈ s
      change y ∈ s at hy
      induction k with
      | zero => simpa
      | succ k ih =>
        rw [Nat.cast_succ, add_smul, one_smul]
        exact ha _ ih _ hy
    exact regular_smul.mapsTo_zClosure m (x:=(c,x)) (by rw [zClosure_prod, hN]; exact ⟨trivial,hx⟩)

lemma exists_invertible_rat {T : Submodule ℂ (Matrix n n ℂ)}
    (ht : DefinedOver K (T : Set (Matrix n n ℂ))) (g : GL n ℂ) (h : g.val ∈ T) :
    ∃ a : GL n ℂ, a.val ∈ T ∧ IsRationalPoint K a := by
  let s := {x | x ∈ T ∧ IsRationalPoint K x}
  have hg : g.val ∈ zClosure s :=
    span_subset_zClosure_of_add s ⟨T.zero_mem, fun _ _ => twist_zero _⟩
      (fun _ hx _ hy => ⟨T.add_mem hx.1 hy.1, hx.2.add hy.2⟩)
      (show g.val ∈ Submodule.span ℂ s by rw [show _ = T from ht.span_rat_matrix]; exact h)
  by_contra hn
  have hx : s ⊆ Matrix.det ⁻¹' {0} := by
    intro x hx
    change x.det = 0
    by_contra ne
    obtain ⟨a,rfl⟩ := (Matrix.isUnit_iff_isUnit_det x).mpr (isUnit_iff_ne_zero.mpr ne)
    exact hn ⟨a,hx.1,isRationalPoint_gl_iff.mpr hx.2⟩
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit))
    (zClosure_minimal hx (zClosed_singleton.preimage regular_id.matrix_det) hg)

variable (b : Basis d ℚ E)

omit [Fintype n] [DecidableEq d] [Fintype d] in
lemma rat_sco (K : IntermediateField ℚ ℂ) (e : E) :
    IsRationalPoint K (sco b n ℂ e) :=
  fun σ _ => map_sco b σ.toRingHom e

lemma normalize (ctx : Context geo) {X : Sys K (n × d)} (hx : geo X)
    (s : ∀ i, Respects b (tags X i).val)
    (p : (tags X).Inter U (pick b n (algebraMap E ℂ))) :
    ∃ Z, IsRes b geo U Z := by
  let a := sco b n ℂ
  have m (e) : (tags X).IsHom ⊥ (tags X) (a e) := ⟨rat_sco b ⊥ e, fun i => s i e⟩
  let T : Submodule ℂ (Matrix (n × d) (n × d) ℂ) := {
    carrier := {x | ∀ e, x * X.dR X (a e) = a e * x}
    zero_mem' := fun _ => by rw [zero_mul, mul_zero]
    add_mem' := fun hx hy e => by rw [add_mul, mul_add, hx e, hy e]
    smul_mem' := fun c _ hx e => by rw [Matrix.smul_mul, Matrix.mul_smul, hx e] }
  have t : DefinedOver K (T : Set (Matrix (n × d) (n × d) ℂ)) := by
    intro σ hσ x h e
    have ea : twist σ (a e) = a e := rat_sco b K e σ hσ
    have := congrArg (twist σ) (h e)
    rwa [twist_mul, twist_mul, ea, ((ctx.morphism hx hx _).mp (m e)).rat_dR σ hσ] at this
  have ht : (X.P⁻¹).val ∈ T := by
    intro e
    rw [RSys.dR, ← mul_assoc, ← mul_assoc, Units.inv_mul, one_mul]
  obtain ⟨D,dt,dr⟩ := exists_invertible_rat t X.P⁻¹ ht
  let Z := X.changeFrames 1 D
  have dz : X.IsHom Z 1 := RSys.isHom_changeFrames (fun _ _ => twist_one _) dr
  have hz : geo Z := ctx.closed.subquotient hx (.of_epi dz (fun v => ⟨v, one_mulVec v⟩))
  have te := (Fam.inter_one_iff.mp ((ctx.morphism hx hz _).mpr dz).inter).symm
  refine ⟨Z,hz, fun e => (ctx.morphism hz hz _).mp (by rw [te]; exact m e),
    ?_, te.symm ▸ p⟩
  intro e
  rw [RSys.dR_eq_iff]
  have zp : Z.P.val = D.val * X.P.val := by simp [Z]
  rw [zp, ← mul_assoc, ← dt e, mul_assoc,
    (X.dR_eq_iff X).mp (Eq.refl (X.dR X (a e))), ← mul_assoc]

end Rational

variable [NumberField E]

lemma Obj.exists_res (b : Basis d ℚ E) (ctx : Context geo)
    (hu : Obj geo E U) : ∃ X, IsRes b geo U X := by
  obtain ⟨i,Y,hy,f,hf⟩ := hu
  obtain ⟨g,r,t,s,p⟩ := hf.expand b
  have hg : Presents ⊥ Y (code Y g) g := ⟨r,t,rfl⟩
  obtain ⟨X,hx,-,he⟩ := hg.exists_tags ctx hy
  exact normalize b ctx hx (by rw [he]; exact fun _ => s _) (he.symm ▸ p)

namespace IsRes

variable {b : Basis d ℚ E} {X : Sys K (n × d)}

omit [NumberField E] in
lemma counit (hx : IsRes b geo U X) :
    (tags X).IsHom E U (pick b n (algebraMap E ℂ)) := by
  refine ⟨fun σ hσ => ?_, hx.projects⟩
  change (pick b n (algebraMap E ℂ)).map σ.toRingHom = _
  rw [map_pick]
  exact congrArg _ (RingHom.ext hσ)

lemma obj (hx : IsRes b geo U X) (ctx : Context geo) : Obj geo E U := by
  refine (ctx.obj hx.geometric _).of_quot ctx hx.counit fun v => ⟨
    slot b n (algebraMap E ℂ) *ᵥ v, ?_⟩
  rw [mulVec_mulVec, pick_slot, one_mulVec]

omit [NumberField E] [DecidableEq m] [Fintype m] [DecidableEq d] in
private lemma expands (b : Basis d ℚ E) {a : Matrix n m ℂ} (ha : IsRationalPoint E a) :
    ∃ x : Matrix (n × d) m ℂ,
      IsRationalPoint (⊥ : IntermediateField ℚ ℂ) x ∧
      pick b n (algebraMap E ℂ) * x = a := by
  choose y hy using fun i j =>
    isRationalPoint_iff.mp (isRationalPoint_matrix_iff.mp ha i j)
  refine ⟨.of (fun i j => (b.repr (y i.1 j) i.2 : ℂ)),
    fun σ _ => Matrix.ext fun _ _ => map_ratCast σ _, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [pick, of_apply, ite_mul, zero_mul, ← Finset.ite_sum_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← hy]
  conv_rhs => rw [← b.sum_repr (y i j), map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Algebra.smul_def, map_mul, compat_rat, mul_comm]
  rfl

omit [DecidableEq m] [Fintype m] in
private lemma twisted_ext (b : Basis d ℚ E) {a a' : Matrix (n × d) m ℂ}
    (h : ∀ σ, pick b n (algebraMap E ℂ) * twist σ a =
      pick b n (algebraMap E ℂ) * twist σ a') :
    a = a' := by
  apply picks_ext b
  intro l
  obtain ⟨τ,hτ⟩ := extends_embedding l
  have t : twist τ (pick b n (algebraMap E ℂ)) = pick b n l :=
    (map_pick b τ.toRingHom (algebraMap E ℂ)).trans
      (congrArg _ (RingHom.ext hτ))
  have := congrArg (twist τ) (h τ.symm)
  rwa [twist_matrix_mul, twist_matrix_mul, twist_twist_symm, twist_twist_symm, t] at this

lemma universal (ctx : Context geo) (hx : IsRes b geo U X)
    {Y : Sys K m} (hy : geo Y) :
    Set.BijOn (fun f => pick b n (algebraMap E ℂ) * f)
      {f | (tags Y).IsHom ⊥ (tags X) f} {f | (tags Y).IsHom E U f} := by
  refine ⟨fun _ hf => hx.counit.comp (Fam.IsHom.mono hf bot_le),
    fun _ hf _ hg e => twisted_ext b fun σ => ?_, fun a ha => ?_⟩
  · rwa [hf.rat σ (.bot _), hg.rat σ (.bot _)]
  · obtain ⟨x,r,e⟩ := expands b ha.rat
    obtain ⟨j⟩ := idn_nonempty ⟨2,Nat.prime_two⟩
    refine ⟨x,⟨r,(Obj.inter_realize ctx (ctx.obj hy E) (ctx.obj hx.geometric E) j x).mp
      (fun g => twisted_ext b fun σ => ?_)⟩,e⟩
    rw [twist_matrix_mul, twist_matrix_mul, r σ (.bot _)]
    let i : Tag K := .gal (p := ⟨2,Nat.prime_two⟩) (j.trans σ) g
    rw [← Matrix.mul_assoc, e, ← Matrix.mul_assoc]
    change a * (tags Y i).val = (pick b n (algebraMap E ℂ) * (tags X i).val) * x
    rw [hx.projects, Matrix.mul_assoc, e, ha.inter]

end IsRes

lemma Context.resAdequacy (ctx : Context geo) : ResAdequacy (E:=E) geo where
  exists_iff b _ := ⟨Obj.exists_res b ctx, fun ⟨_,h⟩ => h.obj ctx⟩
  universal _ := fun h _ hy => h.universal ctx hy

variable {p : Nat.Primes}

lemma V_tags (Y : Sys K n) (j : Idn p) (g) :
    V (tags Y) j g = (Y.rhoAdic p g).val.map (algebraMap ℚ_[p] _) :=
  congrArg Units.val (realize_tags_map j g)

variable {b : Basis d ℚ E} {X : Sys K (n × d)}

lemma IsRes.cut_realize (hx : IsRes b geo U X) (i) :
    cut b (algebraMap E ℂ) (tags X i).val = (U i).val :=
  cut_eq b (hx.projects i)

lemma IsRes.cut_V (hx : IsRes b geo U X) (j : Idn p) (g) :
    cut b (j.coeff E) ((X.rhoAdic p g).val.map (algebraMap ℚ_[p] _)) = V U j g := by
  rw [← V_tags X j g]
  exact (map_cut b j.symm.toRingHom (algebraMap E ℂ)
    (tags X (.gal j g)).val).symm.trans (by rw [hx.cut_realize]; rfl)

omit [NumberField E] in
lemma IsRes.respects_rho (hx : IsRes b geo U X) (et : X.Etale) (g) :
    Respects b (X.rhoAdic p g).val := by
  refine Respects.of_map (stdEmb p) (stdEmb p).injective ?_
  have t : (X.rhoAdic p g).val.map (stdEmb p) = (X.rho p g).val :=
    congrArg Units.val (et.map_rhoAdic p g)
  rw [t]
  exact fun e => (hx.hom e).rho_comm p g

end OAI.NumberTheory.Transcendence.MumfordTate.Companions
