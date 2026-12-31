module

public import OAI.NumberTheory.Langlands.Price.Highland.Ridge
public import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect
public import OAI.NumberTheory.Langlands.Price.Complete
public import OAI.NumberTheory.Langlands.DG.FullStable
public import OAI.NumberTheory.Langlands.Price.Regular

/-!
# Rigid part closed, complete; displays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price.Highland.Alpine
open Complex (I)
open Filter Topology Set
open DG CategoryTheory

variable {C : DGCat.{0}} [Stable C] {ι : Type} {U : UFrame ι}
  {K : BUP U (fun _ => C)} {p : Zoom K}

lemma iso {X Y} (r : p.Rigid X) (e : X ≅ Y) : p.Rigid Y :=
  let ⟨_,b⟩ := r
  ⟨_,fun t a => ((p.price (alt t)).mass_iso e).ge.trans (b t a)⟩

private lemma triangle {X Y Z} (x : p.Rigid X) (y : p.Rigid Y)
    (h : ∀ P : Price K.cat.triCat, P.mass Z ≤ P.mass X + P.mass Y) : p.Rigid Z :=
  let ⟨_,a⟩ := x
  let ⟨_,b⟩ := y
  ⟨_,fun t z => (h _).trans (add_le_add (a t z) (b t z))⟩

lemma stable (S) (e : ∀ X, S X ↔ p.Rigid X) : Stable (K.cat.full S) := by
  have eq : S = p.Rigid := funext fun _ => propext (e _)
  subst S
  apply DGCat.stable_full
  exact {
    zero := ⟨0,fun _ _ => (mass_zero _).le⟩
    left := fun t x y => triangle x y fun P => P.mass_triangle_left t
    mid := fun t x y => triangle x y fun P => P.mass_triangle t
    right := fun t x y => triangle x y fun P => P.mass_triangle_right t
  }

variable [BUP.Law] [U.CI] (h : Alpine p)
  {E : TriCat.{0}} {H : Price E} {G : E ⥤ K.cat.Obj}
include h

omit h [BUP.Law] in
lemma i0 : I ∈ uhp := above zero_lt_one

lemma regular (x : p.Source H G) : H.Regular :=
  x.base.regular (h.complete i0).regular

lemma display (x : p.Source H G) (v : ℂ) (a : v ∈ uhp) : H.Display (p.price v) G where
  exact := x.base.exact
  charge X := by
    obtain ⟨_,⟨e⟩⟩ := h.rep (G.obj X)
    rw [← x.base.charge, (h.trail e).rigid_charge (x.rigid X) a,
      (h.trail e).rigid_charge (x.rigid X) i0]
  high _ _ r :=
    (h.cut (x.rigid _) i0 a ((p.price I).cut_high (x.base.high r))).high
  low _ _ r :=
    (h.cut (x.rigid _) i0 a ((p.price I).cut_low (x.base.low r))).low

private lemma closed {X : ℕ → K.cat.Obj} {Y} (r : ∀ n, p.Rigid (X n))
    (t : ∀ v ∈ uhp, (p.price v).Converges X atTop Y) : p.Rigid Y :=
  ⟨_, fun _ a => (tendsto_nhds_unique
    ((t _ (above a)).mass.congr fun n => h.cost (r n) (above a)) (t _ i0).mass).le⟩

private lemma source_complete (x : p.Source H G) [G.Full] [G.Faithful]
    (onto : ∀ Y, p.Rigid Y → G.essImage Y) : H.Complete where
  direct X f s := by
    obtain ⟨Y,g,k,t⟩ := (h.complete i0).direct (s.map x.base.exact x.base.mapBounded)
    obtain ⟨_,⟨e⟩⟩ := onto Y (h.closed (fun n => x.rigid (X n)) fun _ a =>
      converges_direct ((h.close a).choose_spec.mapBounded.tendsto_cost K.cat.triCat.exact_id t))
    refine ⟨_, (fun i => G.preimage (g i ≫ e.inv)), (fun i => G.map_injective ?_), ?_⟩
    · rw [G.map_comp, G.map_preimage, G.map_preimage, ← Category.assoc, k]
    · simpa only [← x.base.cost, G.map_preimage, (p.price I).cost_comp_iso]
  inverse X f s := by
    obtain ⟨Y,g,k,t⟩ := (h.complete i0).inverse (s.map x.base.exact x.base.mapBounded)
    obtain ⟨_,⟨e⟩⟩ := onto Y (h.closed (fun n => x.rigid (X n)) fun _ a =>
      converges_inverse ((h.close a).choose_spec.mapBounded.tendsto_cost K.cat.triCat.exact_id t))
    refine ⟨_, (fun i => G.preimage (e.hom ≫ g i)), (fun i => G.map_injective ?_), ?_⟩
    · rw [G.map_comp, G.map_preimage, G.map_preimage, Category.assoc, k]
    · simpa only [← x.base.cost, G.map_preimage, (p.price I).cost_iso_comp]

lemma full (S : K.cat.Obj → Prop) [Stable (K.cat.full S)]
    (r : ∀ X, S X ↔ p.Rigid X) :
    ∃ H : Price (K.cat.full S).triCat, p.Source H (K.cat.ι S).h ∧ H.Complete := by
  have onto : ∀ Y, p.Rigid Y → (K.cat.ι S).h.essImage Y :=
    fun Y y => ⟨⟨Y,(r _).mpr y⟩,⟨Iso.refl Y⟩⟩
  have rid (X) : p.Rigid ((K.cat.ι S).h.obj X) := (r _).mp X.2
  have := (K.cat.ι_qff S).full
  have := (K.cat.ι_qff S).faithful
  have rs : (p.price I).Restricts (C := (K.cat.full S).triCat) (K.cat.ι S).h :=
    restricts_of_upper (C := (K.cat.full S).triCat) (Q := p.price I)
      (F := (K.cat.ι S).h) (K.cat.ι S).exact fun _ X =>
      onto _ (h.parts (rid X) ((p.price I).cut _ _)).1
  exact ⟨_,⟨rs.display,rid⟩,h.source_complete ⟨rs.display,rid⟩ onto⟩

omit [BUP.Law] [U.CI] in
private lemma slide {t} (a : 0 < t) : Tendsto (fun i => p.δ i*t) U.f (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (h.delta.mono_right nhdsWithin_le_nhds).mul_const t,
     (pos h).mono fun _ z => mul_pos z a⟩

lemma seed (X : C.Obj) (b : ℝ)
    (m : ∀ᶠ t in 𝓝[>] 0, (p.P (alt t)).mass X ≤ b * t^p.d) :
    ∃ w : K.Bulk (fun _ => X), p.Rigid (K.ob ⟨_,w⟩) := by
  have bd t (a : 0 < t) : ∀ᶠ i in U.f, (p.comp (alt t) i).mass X ≤ b := by
    filter_upwards [(h.slide a).eventually m, pos h] with i hi z
    rw [mul_comm b, alt_mass (d := p.d) a z] at hi
    exact le_of_mul_le_mul_left hi (by positivity)
  have w : K.Bulk (fun _ => X) := by
    obtain ⟨c,d,f⟩ := (p.P I).bounded X
    refine h.base.bulk.mpr ⟨⟨c-2*p.D,d+2*p.D,(pos h).mono fun i z => ?_⟩, ⟨b, bd 1 zero_lt_one⟩⟩
    exact (coarse h.drop z i0 i0).symm.ioc f
  let x : K.pre.Obj := ⟨_,w⟩
  exact ⟨w,b,fun t a => le_of_tendsto ((h.trail (Iso.refl (K.ob x))).costs (above a)) (bd t a)⟩

lemma switch {q : Zoom K} (d : q.d = p.d) (δ : q.δ = p.δ)
    (drop : Drop q.P q.F q.D q.d q.Y q.A)
    (w : ∃ c, ∀ᶠ t in 𝓝[>] 0, (p.P (alt t)).Close (q.P (alt t)) c) :
    q.Valid ∧ q.Rigid = p.Rigid := by
  obtain ⟨c,w⟩ := w
  have b t (a : 0 < t) :
      ∀ᶠ i in U.f, (p.comp (alt t) i).Close (q.comp (alt t) i) c := by
    filter_upwards [(h.slide a).eventually w,pos h] with i hi z
    unfold Zoom.comp zoom
    rw [δ,d, scale_alt,norm_alt a]
    exact hi.scale (by positivity) _
  have g : Alpine q := ⟨drop,δ ▸ h.delta,h.base.of_close (b _ zero_lt_one)⟩
  refine ⟨g, funext fun X => propext ?_⟩
  have e t (a : 0 < t) : (p.price (alt t)).Close (q.price (alt t)) c :=
    (h.matching (above a)).fare_close (g.matching (above a)) (b _ a)
  constructor
  · rintro ⟨_,m⟩
    exact ⟨_, fun t a =>
      ((e _ a).symm.mass X).trans (mul_le_mul_of_nonneg_left (m t a) (Real.exp_pos _).le)⟩
  · rintro ⟨_,m⟩
    exact ⟨_, fun t a =>
      ((e _ a).mass X).trans (mul_le_mul_of_nonneg_left (m t a) (Real.exp_pos _).le)⟩

end OAI.NumberTheory.Langlands.Price.Highland.Alpine
