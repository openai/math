module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Spec

/-! Fee reflection, induced maps on subbundles and quotients. -/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle
open Stage Stage.Obj Tower

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable (A B : W.Bundle)

variable {A B} {C : W.Bundle} {f : A.obj ⟶ₒ B.obj} {k : ℝ}

theorem Integral.map_eq_of_mass (h : A.Integral B f)
    (hi : Function.Injective f) (he : B.deg f.range ≤ A.deg ⊤) (X) :
    B.deg (f.map X) = A.deg X := by
  apply le_antisymm _ (h.map_inj hi X)
  have t := h.grade ⊤ (f.map X)
  rw [top_inf_eq, Obj.Hom.comap_map_of_injective hi, Obj.Hom.map_top,
    sup_eq_left.mpr (f.map_le_range X)] at t
  apply (WithBot.add_le_add_iff_left A.good_top).mp
  exact t.trans ((add_le_add_right he _).trans (add_comm ..).le)

theorem fee_of_post_mono {i : B.obj ⟶ₒ C.obj}
    (h : B.Integral C i) (hi : Function.Injective i)
    (he : C.deg i.range ≤ B.deg ⊤)
    (hf : A.Fee C (i.comp f) k) : A.Fee B f k := by
  let u := A.obj.id.prodMap i
  have hu : Function.Injective u :=
    fun _ _ e => Prod.ext (without_expected_type congrArg Prod.fst e) (hi (without_expected_type congrArg Prod.snd e))
  have ur : u.range = (⊤ : A.obj.Cut).prod i.range := by
    ext ⟨x,y⟩
    rw [Obj.Hom.mem_range,Cut.mem_prod,Obj.Hom.mem_range]
    constructor
    · rintro ⟨⟨x,y⟩,h⟩; cases h
      exact ⟨trivial,y,rfl⟩
    · rintro ⟨_,z,rfl⟩; exact ⟨(x,z),rfl⟩

  have um : u.map f.graph = (i.comp f).graph := by
    ext ⟨x,y⟩
    rw [Obj.Hom.mem_map]
    change _ ↔ i (f x) = y
    constructor
    · rintro ⟨⟨x,z⟩,h,e⟩; cases e
      exact congrArg i h
    · rintro rfl; exact ⟨_,f.graph_mem x,rfl⟩
  have ue : (A.prod C).deg u.range ≤ (A.prod B).deg ⊤ := by
    rw [ur, deg_prod, ← Cut.prod_top_top (X := A.obj) (Y := B.obj), deg_prod]
    exact add_le_add_right he _
  rw [Fee, ← (A.integral_id.prodMap h).map_eq_of_mass hu ue, um]
  exact hf

theorem fee_of_pre_epi {p : C.obj ⟶ₒ A.obj}
    (h : C.Integral A p) (hs : Function.Surjective p)
    (he : C.deg p.ker + A.deg ⊤ ≤ C.deg ⊤)
    (hf : C.Fee B (f.comp p) k) : A.Fee B f k := by
  let u := p.prodMap B.obj.id
  have um : u.map (f.comp p).graph = f.graph := by
    ext ⟨x,y⟩
    rw [Obj.Hom.mem_map]
    constructor
    · rintro ⟨⟨x,z⟩,h,e⟩; cases e; exact h
    · obtain ⟨x,rfl⟩ := hs x
      exact fun h => ⟨(x,y),h,rfl⟩
  have ker : (f.comp p).graph ⊓ u.ker = p.ker.prod ⊥ := by
    ext ⟨x,y⟩
    change (f (p x) = y ∧ (p x,y) = (0,0)) ↔ p x = 0 ∧ y = 0
    simp +contextual

  have t := (h.prodMap B.integral_id).map (f.comp p).graph
  rw [ker,um,deg_prod,deg_bot,add_zero] at t
  apply (WithBot.add_le_add_iff_left h.rational.ker).mp
  rw [← add_assoc]
  exact he.trans (le_trans hf (add_le_add_left t _))

theorem fee_incl_iff {U : B.obj.Cut} {f : A.obj ⟶ₒ U.sub} (h : B.Good U) :
    A.Fee (B.sub U h) f k ↔ A.Fee B (U.incl.comp f) k := by
  have hi := B.integral_incl U h
  constructor
  · intro hf
    exact hi.comp_fee hf
  intro hf
  refine fee_of_post_mono (B := B.sub U h) (f := f) hi U.incl_injective ?_ hf
  rw [deg_sub,Obj.Hom.map_top]

theorem fee_proj_iff {U : A.obj.Cut} {f : U.quot ⟶ₒ B.obj} (h : A.Good U) :
    (A.quot U h).Fee B f k ↔ A.Fee B (f.comp U.proj) k := by
  have hp := A.integral_proj U h
  constructor
  · intro hf
    exact hf.comp_integral hp
  intro hf
  refine fee_of_pre_epi (A := A.quot U h) (f := f) hp U.proj_surjective ?_ hf
  rw [Cut.ker_proj,h.price,deg_top,deg_top,mass_quot,← WithBot.coe_add,add_sub_cancel]


theorem integral_inclWith (A : W.Bundle) (U R e h) :
    (A.subWith U R e h).Integral A U.incl := by
  obtain rfl := funext e
  exact A.integral_incl U h

theorem spec_inclWith (A : W.Bundle) (U R e h v) :
    (A.subWith U R e h).Spec A U.incl v (R v).incl := by
  obtain rfl := funext e
  exact A.spec_incl U h v

theorem fee_inclWith_iff {U : B.obj.Cut} {R e h} {f : A.obj ⟶ₒ U.sub} :
    A.Fee (B.subWith U R e h) f k ↔ A.Fee B (U.incl.comp f) k := by
  obtain rfl := funext e
  exact fee_incl_iff h

section
variable (U : A.obj.Cut) (X : B.obj.Cut) (hu : A.Good U) (hx : B.Good X)
variable {v : V} {g : A.loc v ⟶ₜ B.loc v}

theorem Fee.subMapWith (h : A.Fee B f k) (hl : f.map U ≤ X) {R r S s} :
    (A.subWith U R r hu).Fee (B.subWith X S s hx) (f.subMap U X hl) k :=
  fee_inclWith_iff.mpr (h.comp_integral (A.integral_inclWith U R r hu))


theorem Fee.subMap (h : A.Fee B f k) (hl : f.map U ≤ X) :
    (A.sub U hu).Fee (B.sub X hx) (f.subMap U X hl) k :=
  h.subMapWith U X hu hx hl

theorem Fee.quotMap (h : A.Fee B f k) (hl : f.map U ≤ X) :
    (A.quot U hu).Fee (B.quot X hx) (f.quotMap U X hl) k :=
  (fee_proj_iff _).mpr ((B.integral_proj X hx).comp_fee h)

theorem Sync.subMapWith (h : A.Sync B f v g) (hl : f.map U ≤ X)
    {R r S s} (hc : g.Carries (R v) (S v)) :
    (A.subWith U R r hu).Sync (B.subWith X S s hx) (f.subMap U X hl) v
      (g.subMap _ _ hc) :=
  (B.spec_inclWith X S s hx v).sync.of_comp_injective Subtype.val_injective
    (h.comp (A.spec_inclWith U R r hu v).sync)

theorem Sync.subMap (h : A.Sync B f v g) (hl : f.map U ≤ X) :
    (A.sub U hu).Sync (B.sub X hx) (f.subMap U X hl) v
      (g.subMap _ _ (h.carries hl)) :=
  h.subMapWith U X hu hx hl _

theorem Sync.quotMap (h : A.Sync B f v g) (hl : f.map U ≤ X) :
    (A.quot U hu).Sync (B.quot X hx) (f.quotMap U X hl) v
      (g.quotMap _ _ (h.carries hl)) :=
  (A.spec_proj U hu v).sync.of_comp_surjective (A.red v U).proj_surjective
    ((B.spec_proj X hx v).sync.comp h)


theorem Integral.subMap (h : A.Integral B f) (hl : f.map U ≤ X) :
    (A.sub U hu).Integral (B.sub X hx) (f.subMap U X hl) :=
  Fee.subMap U X hu hx h hl

theorem Spec.subMap (h : A.Spec B f v g) (hl : f.map U ≤ X) :
    (A.sub U hu).Spec (B.sub X hx) (f.subMap U X hl) v
      (g.subMap _ _ (h.carries hl)) :=
  ⟨h.sync.subMap U X hu hx hl,h.sends.subMap _⟩

theorem Integral.quotMap (h : A.Integral B f) (hl : f.map U ≤ X) :
    (A.quot U hu).Integral (B.quot X hx) (f.quotMap U X hl) :=
  Fee.quotMap U X hu hx h hl

theorem Spec.quotMap (h : A.Spec B f v g) (hl : f.map U ≤ X) :
    (A.quot U hu).Spec (B.quot X hx) (f.quotMap U X hl) v
      (g.quotMap _ _ (h.carries hl)) :=
  ⟨h.sync.quotMap U X hu hx hl,h.sends.quotMap _⟩

end
end OAI.NumberTheory.ShaFiniteness.WC.Bundle
