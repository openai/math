module

public import OAI.Yamabe.Cohomology.CochainComplex

namespace OAI

/-! The connecting homomorphism and long exact sequence. -/

set_option autoImplicit false
public section
noncomputable section

namespace Yamabe.Cohomology.AlexanderSpanier.RationalComplex

variable {X : RationalComplex} {Y : RationalComplex} {Z : RationalComplex}

/-- Short exact sequence of total complexes. -/
structure ShortExact (f : X.Hom Y) (g : Y.Hom Z) : Prop where
  inj : Function.Injective f
  surj : Function.Surjective g
  middle (y) : g y = 0 ↔ ∃ x, f x = y

namespace ShortExact

variable {f : X.Hom Y} {g : Y.Hom Z} (hs : ShortExact f g)
include hs

theorem zero (x : X) : g (f x) = 0 := (hs.middle _).mpr ⟨_,rfl⟩

theorem zero_h (a : X.H) : g.onCohomology (f.onCohomology a) = 0 := by
  obtain ⟨x,hx,rfl⟩ := X.cl_surjective a
  rw [f.h_cl hx, g.h_cl (f.dx hx), hs.zero, map_zero]

theorem lift (c : Z.H) :
    ∃ (y : Y) (x : X), Y.d y = f x ∧ c = Z.cl (g y) := by
  obtain ⟨y,hy⟩ := hs.surj (Z.representative c)
  have gy : g (Y.d y) = 0 := by rw [← g.d, hy, Z.dr]
  obtain ⟨x,hx⟩ := (hs.middle _).mp gy
  exact ⟨y,x,hx.symm,by rw [hy, Z.clr]⟩

theorem dgy {y : Y} {x : X} (h : Y.d y = f x) : Z.d (g y) = 0 := by
  rw [g.d, h, hs.zero]

theorem dx {y : Y} {x : X} (h : Y.d y = f x) : X.d x = 0 := by
  apply hs.inj
  rw [map_zero, ← f.d, ← h, Y.d_comp_d]

private theorem δ_kernel {y : Y} {x : X} (h : Y.d y = f x)
    (hz : Z.cl (g y) = 0) :
    ∃ (t : X) (s : Y), X.d t = x ∧ f t = y - Y.d s := by
  obtain ⟨z,ez⟩ := (Z.cl_zero (hs.dgy h)).mp hz
  obtain ⟨s,rfl⟩ := hs.surj z
  have : g (y - Y.d s) = 0 := by rw [map_sub, ← g.d, ez, sub_self]
  obtain ⟨t,ht⟩ := (hs.middle _).mp this
  refine ⟨t,s,hs.inj ?_,ht⟩
  rw [← f.d,ht,map_sub,h,Y.d_comp_d,sub_zero]

theorem unique {y y' : Y} {x x' : X} (h : Y.d y = f x)
    (h' : Y.d y' = f x') (e : Z.cl (g y) = Z.cl (g y')) :
    X.cl x = X.cl x' := by
  obtain ⟨t,s,ht,_⟩ := hs.δ_kernel (y:=y-y') (x:=x-x')
    (by rw [map_sub,h,h',map_sub]) (by rw [map_sub,map_sub,e,sub_self])
  rw [← sub_eq_zero, ← map_sub, ← ht, X.cl_d]

private theorem exists_delta :
    ∃ F : Z.H →ₗ[ℚ] X.H, ∀ y x, Y.d y = f x → F (Z.cl (g y)) = X.cl x := by
  choose y x H E using hs.lift
  have eq (c : Z.H) (y') (x') (h : Y.d y' = f x') (e : c = Z.cl (g y')) :
      X.cl (x c) = X.cl x' := hs.unique (H c) h ((E c).symm.trans e)
  refine ⟨⟨⟨fun c => X.cl (x c), ?_⟩, ?_⟩, fun _ _ h => eq _ _ _ h rfl⟩
  · intro a b
    rw [← map_add]
    exact eq _ (y a + y b) _ (by rw [map_add,H,H,map_add])
      (by rw [map_add,map_add,← E,← E])
  · intro r a
    change X.cl (x (r • a)) = r • X.cl (x a)
    rw [← map_smul]
    exact eq _ (r • y a) _ (by rw [map_smul,H,map_smul])
      (by rw [map_smul,map_smul,← E])

/-- Connecting homomorphism on total cohomology, with convention
`δ [g y] = [x]` if `d y = f x`. -/
def δ (hs : ShortExact f g) : Z.H →ₗ[ℚ] X.H := hs.exists_delta.choose

theorem δ_eq {y : Y} {x : X} (h : Y.d y = f x) :
    hs.δ (Z.cl (g y)) = X.cl x :=
  hs.exists_delta.choose_spec _ _ h

theorem δπ (n : ℤ) (c : Z.H) : hs.δ (Z.π n c) = X.π (n+1) (hs.δ c) := by
  obtain ⟨y,x,h,rfl⟩ := hs.lift c
  rw [Z.π_cl n (hs.dgy h), g.p, hs.δ_eq h, X.π_cl (n+1) (hs.dx h)]
  exact hs.δ_eq (by rw [Y.d_project,h,f.p])

theorem πδ (n : ℤ) (c : Z.H) : X.π n (hs.δ c) = hs.δ (Z.π (n-1) c) := by
  rw [hs.δπ,sub_add_cancel]

theorem maps_classHasDegree {n : ℤ} {c : Z.H} (hc : Z.ClassHasDegree n c) :
    X.ClassHasDegree (n+1) (hs.δ c) := by rw [ClassHasDegree, ← hs.δπ, hc.eq]

theorem atX (a : X.H) : f.onCohomology a = 0 ↔ ∃ c, hs.δ c = a := by
  constructor
  · obtain ⟨x,hx,rfl⟩ := X.cl_surjective a
    rw [f.h_cl hx]
    intro he
    obtain ⟨y,hy⟩ := (Y.cl_zero (f.dx hx)).mp he
    exact ⟨_, hs.δ_eq hy⟩
  · rintro ⟨c,rfl⟩
    obtain ⟨y,x,h,rfl⟩ := hs.lift c
    rw [hs.δ_eq h, f.h_cl (hs.dx h), ← h, Y.cl_d]

theorem atY (b : Y.H) : g.onCohomology b = 0 ↔ ∃ a, f.onCohomology a = b := by
  constructor
  · obtain ⟨y,hy,rfl⟩ := Y.cl_surjective b
    rw [g.h_cl hy]
    intro he
    obtain ⟨x,s,hx,h⟩ := hs.δ_kernel (x:=0) (by rw [hy,map_zero]) he
    exact ⟨X.cl x, by rw [f.h_cl hx,h,map_sub,Y.cl_d,sub_zero]⟩
  · rintro ⟨a,rfl⟩
    exact hs.zero_h _

theorem atZ (c : Z.H) : hs.δ c = 0 ↔ ∃ b, g.onCohomology b = c := by
  constructor
  · obtain ⟨y,x,h,rfl⟩ := hs.lift c
    rw [hs.δ_eq h]
    intro he
    obtain ⟨t,rfl⟩ := (X.cl_zero (hs.dx h)).mp he
    have hy : Y.d (y - f t) = 0 := by rw [map_sub,f.d,h,sub_self]
    exact ⟨_, (g.h_cl hy).trans (by rw [map_sub,hs.zero,sub_zero])⟩
  · rintro ⟨b,rfl⟩
    obtain ⟨y,hy,rfl⟩ := Y.cl_surjective b
    rw [g.h_cl hy, hs.δ_eq (x:=0) (by rw [hy,map_zero]), map_zero]

variable {n : ℤ}

theorem atX_classHasDegree {a : X.H} (ha : X.ClassHasDegree n a) :
    f.onCohomology a = 0 ↔ ∃ c, Z.ClassHasDegree (n-1) c ∧ hs.δ c = a := by
  rw [hs.atX]
  constructor
  · rintro ⟨c,rfl⟩
    exact ⟨_, Z.classHasDegree_π (n-1) c, by rw [← hs.πδ, ha.eq]⟩
  · rintro ⟨c,_,e⟩; exact ⟨c,e⟩

theorem atY_classHasDegree {b : Y.H} (hb : Y.ClassHasDegree n b) :
    g.onCohomology b = 0 ↔ ∃ a, X.ClassHasDegree n a ∧ f.onCohomology a = b := by
  rw [hs.atY]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨_, X.classHasDegree_π n a, by rw [← f.π, hb.eq]⟩
  · rintro ⟨a,_,e⟩; exact ⟨a,e⟩

theorem atZ_classHasDegree {c : Z.H} (hc : Z.ClassHasDegree n c) :
    hs.δ c = 0 ↔ ∃ b, Y.ClassHasDegree n b ∧ g.onCohomology b = c := by
  rw [hs.atZ]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨_, Y.classHasDegree_π n b, by rw [← g.π, hc.eq]⟩
  · rintro ⟨b,_,e⟩; exact ⟨b,e⟩

theorem natural {X' : RationalComplex} {Y' : RationalComplex} {Z' : RationalComplex}
    {f' : X'.Hom Y'} {g' : Y'.Hom Z'} (hs' : ShortExact f' g')
    (i : X.Hom X') (j : Y.Hom Y') (k : Z.Hom Z')
    (hf : ∀ x, j (f x) = f' (i x)) (hg : ∀ y, k (g y) = g' (j y))
    (c : Z.H) :
    i.onCohomology (hs.δ c) = hs'.δ (k.onCohomology c) := by
  obtain ⟨y,x,h,rfl⟩ := hs.lift c
  rw [hs.δ_eq h, i.h_cl (hs.dx h), k.h_cl (hs.dgy h), hg,
    hs'.δ_eq (by rw [j.d, h, hf])]

theorem injective_f (hz : Z.Vanishes (n-1)) : f.InjectiveAt n := by
  intro a ha h
  obtain ⟨c,hc,rfl⟩ := (hs.atX_classHasDegree ha).mp h
  rw [hz c hc,map_zero]

theorem surjective_f (hz : Z.Vanishes n) : f.SurjectiveAt n := by
  intro b hb
  exact (hs.atY_classHasDegree hb).mp (hz _ (g.maps_classHasDegree hb))

theorem injective_g (hx : X.Vanishes n) : g.InjectiveAt n := by
  intro b hb h
  obtain ⟨a,ha,rfl⟩ := (hs.atY_classHasDegree hb).mp h
  rw [hx a ha,map_zero]

theorem surjective_g (hx : X.Vanishes (n+1)) : g.SurjectiveAt n := by
  intro c hc
  exact (hs.atZ_classHasDegree hc).mp (hx _ (hs.maps_classHasDegree hc))

theorem zX (hy : Y.Vanishes n) (hz : Z.Vanishes (n-1)) : X.Vanishes n :=
  fun _ ha => hs.injective_f hz _ ha (hy _ (f.maps_classHasDegree ha))

theorem zY (hx : X.Vanishes n) (hz : Z.Vanishes n) : Y.Vanishes n :=
  fun _ hb => hs.injective_g hx _ hb (hz _ (g.maps_classHasDegree hb))

theorem zZ (hx : X.Vanishes (n+1)) (hy : Y.Vanishes n) : Z.Vanishes n := by
  intro c hc
  obtain ⟨b,hb,rfl⟩ := hs.surjective_g hx c hc
  rw [hy b hb,map_zero]

theorem iso_f_iff : f.QuasiIso ↔ ∀ i, Z.Vanishes i := by
  constructor
  · intro h i c hc
    have hδ : hs.δ c = 0 :=
      h.inj _ _ (hs.maps_classHasDegree hc) ((hs.atX _).mpr ⟨_,rfl⟩)
    obtain ⟨b,hb,rfl⟩ := (hs.atZ_classHasDegree hc).mp hδ
    obtain ⟨a,_,rfl⟩ := h.surj _ b hb
    exact hs.zero_h _
  · exact fun h i => ⟨hs.injective_f (h _), hs.surjective_f (h _)⟩

theorem iso_g_iff : g.QuasiIso ↔ ∀ i, X.Vanishes i := by
  constructor
  · intro h i a ha
    have e : f.onCohomology a = 0 :=
      h.inj _ _ (f.maps_classHasDegree ha) (hs.zero_h _)
    obtain ⟨c,hc,rfl⟩ := (hs.atX_classHasDegree ha).mp e
    obtain ⟨b,_,rfl⟩ := h.surj _ c hc
    exact (hs.atZ _).mpr ⟨_,rfl⟩
  · exact fun h i => ⟨hs.injective_g (h _), hs.surjective_g (h _)⟩

end ShortExact
end Yamabe.Cohomology.AlexanderSpanier.RationalComplex

end

end

end OAI
