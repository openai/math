module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clearance
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
public import OAI.NumberTheory.Langlands.MeadowIso
public import OAI.NumberTheory.Langlands.AG.PerfectionPoint
public import OAI.NumberTheory.Langlands.AG.Space.Lift
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
public import OAI.NumberTheory.Langlands.AG.Section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill

/-! ## Thick -/

@[expose] public noncomputable section

open AG Space Wall _root_.CategoryTheory

variable (G : Ground) (σ : Type)

abbrev paper := CommAlgCat.of G.k (MvPolynomial σ G.k)

def curl : Spec (paper G σ) ⟶ G.unitFlat σ where
  app f := ((),fun i => (show paper G σ ⟶ _ from f) (MvPolynomial.X i))
  naturality _ _ := rfl

instance : IsIso (curl G σ) := by
  rw [Space.isIso_iff_bijective]
  intro A
  constructor
  · intro f g e
    change paper G σ ⟶ A at f g
    apply CommAlgCat.hom_ext
    exact MvPolynomial.algHom_ext (fun i => congrFun (congrArg Prod.snd e) i)
  · intro x
    exact ⟨CommAlgCat.ofHom (MvPolynomial.aeval x.2),
      Prod.ext rfl (funext fun i => MvPolynomial.aeval_X _ _)⟩

variable [Finite σ] [ChartedAPI G.k] [Clearance G] [MeadowQP G]

lemma thick {X : Space G.k} (hx : Charted X) {f : X ⟶ Spec (paper G σ)}
    {x : pt G.k ⟶ X} (hf : IsolatedAt f x)
    (a : X.Pt) (ha : a ⤳ bpt x) :
    dimCl a ≤ Order.coheight (ptSpec _ (ptMap f a)) := by
  have := hx.isPerfect G.p
  let v := G.meadowPerf σ
  let j := perfection.proj G.p (G.unitFlat σ)
  let p := perfection.homLift G.p (f ≫ curl G σ) ≫ inv v
  have he : p ≫ v ≫ j = f ≫ curl G σ := by
    dsimp [p]
    rw [Category.assoc, IsIso.inv_hom_id_assoc]
    exact perfection.homLift_proj ..
  have hp : IsolatedAt p x := by
    have hs : p ≫ (v ≫ j) ≫ inv (curl G σ) = f := by
      rw [← Category.assoc, he, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    exact IsolatedAt.of_comp (hs.symm ▸ hf)
  have hy := (MeadowQP.pqp (G := G) σ).charted
  obtain ⟨s,ho,hx,w⟩ := Clearance.qf hx hy hp
  have wa := w hy (IsPullback.id_horiz p) a (by rw [ptMap_id]; exact ha.mem_open ho hx)
  rw [← dimCl_spec]
  calc
    dimCl a ≤ dimCl (ptMap p a) := wa
    _ = dimCl (ptMap v (ptMap p a)) :=
      (dimCl_of_homeo (ptHomeo (asIso v)) _).symm
    _ = dimCl (ptMap j (ptMap v (ptMap p a))) :=
      (dimCl_of_homeo (IsHomeomorph.homeomorph _ (PerfectEquiv.proj G.p _).isHomeomorph) _).symm
    _ = dimCl (ptMap f a) := by
      rw [← ptMap_comp, ← ptMap_comp, he, ptMap_comp]
      exact dimCl_of_homeo (ptHomeo (asIso (curl G σ))) _

omit [ChartedAPI G.k] [Clearance G] [MeadowQP G] in
lemma bottom_only (a : PrimeSpectrum (MvPolynomial σ G.k))
    (h : Nat.card σ ≤ Order.coheight a) : a = ⊥ := by
  have bound (b : PrimeSpectrum (MvPolynomial σ G.k)) : Order.coheight b ≤ Nat.card σ := by
    have h : (Order.coheight b : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial σ G.k) :=
      Order.coheight_le_krullDim _
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field, zero_add, ENat.card_eq_coe_natCard] at h
    exact_mod_cast h
  by_contra ne
  have hlt := Order.coheight_strictAnti (bot_lt_iff_ne_bot.mpr ne)
    ((bound a).trans_lt (by simp))
  exact hlt.not_ge ((bound _).trans h)

end

/-! ## Rosy -/

@[expose] public noncomputable section

open AG Space Wall _root_.CategoryTheory Bulb

variable {G : Ground} {σ ρ : Type} {D : Raw G σ ρ}
  (P : Relay D) (H : Geometry D)

lemma black (hc : D.Centered) (w : P.Works) (i) : D.x (P.coords i) = 0 := by
  rcases i with _|(i|i)
  · apply eq_zero_of_pow_eq_zero (n := P.q)
    change (D.x P.t)^_ = _
    rw [← map_pow, w.pow_t, hc.1]
  · apply eq_zero_of_pow_eq_zero (n := P.q)
    change (D.x (P.w i))^_ = _
    rw [← map_pow, w.pow_w, hc.2.1]
  · change D.x (D.S i + _) = _
    rw [map_add, map_mul, hc.1, zero_mul, hc.2.2.2, add_zero]

def ink := (P.F.map P.base.toRingHom).eval P.h

lemma ink_eval {A : Type} [CommRing A] [Algebra G.k A] (y : D.R →ₐ[G.k] A) :
    (P.F.map (y.comp P.base).toRingHom).eval (y P.h) = y (ink P) := by
  change (P.F.map (y.toRingHom.comp _)).eval (y.toRingHom _) = _
  rw [← Polynomial.map_map, Polynomial.eval_map_apply]
  rfl

lemma ink_means (hc : D.Centered) (w : P.Works)
    (h : ink P ∈ (ptSpec _ (bpt D.site)).asIdeal) :
    0 < P.cost := by
  have hb : D.x.comp P.base = MvPolynomial.aeval (fun _ => 0) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, Relay.base, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact black P hc w i
  unfold Relay.cost
  rw [← hb, Polynomial.rootMultiplicity_pos (w.F_monic.map _).ne_zero,
    Polynomial.IsRoot.def, ← w.center, ink_eval]
  rw [w.center]
  unfold bpt basePt at h
  erw [ptMap_point, ptSpec_point] at h
  exact h

def graticule : paper G (J σ ρ) ⟶ D.R :=
  CommAlgCat.ofHom (MvPolynomial.aeval (P.coords <| some ·))

def raiseBack : Spec (paper G (J σ ρ)) ⟶ G.unitFlat (J σ ρ) where
  app f := ((),fun i => (show paper G _ ⟶ _ from f) ((MvPolynomial.X i)^Sum.elim
    (fun _ => P.q) (fun _ => 1) i))
  naturality _ _ := rfl

def meridian : H.Y ⟶ Spec (paper G (J σ ρ)) := H.i ≫ Spec.map (graticule P)

variable [ChartedAPI G.k]

lemma vertical {A} (x : H.Y A) :
    (show D.R ⟶ A from H.i.app x) D.t = 0 := by
  have e : (D.ts.pull H.i).zeroSet = Set.univ := by
    rw [QC.Sec.zeroSet_pull, ← H.range]
    exact Set.preimage_range _
  have z := QC.Line.zero_of_dense_zeroSet ⟨_,QC.unit_isLine _⟩ (D.ts.pull H.i)
    H.special.charted.reduced (e.symm ▸ dense_univ)
  exact congrArg (fun s => s.eval x) z

lemma meridian_iso (w : P.Works) : IsolatedAt (meridian P H) H.y := by
  suffices meridian P H ≫ raiseBack P = H.i ≫ D.cut from
    (show IsolatedAt (_ ≫ _) H.y from this.symm ▸ H.iso).of_comp
  refine hom_ext fun A x => Prod.ext rfl (funext fun i => ?_)
  let v : D.R ⟶ A := H.i.app x
  change v ((MvPolynomial.aeval (P.coords <| some ·)) (_ ^ _)) = _
  rw [map_pow, MvPolynomial.aeval_X]
  cases i with
  | inl i => exact congrArg v (w.pow_w i)
  | inr i =>
    change v ((D.S i + D.t * P.z i)^1) = v (D.S i)
    rw [pow_one, map_add, map_mul, show v D.t = 0 from vertical H x, zero_mul, add_zero]

variable [Finite σ] [Finite ρ] [Clearance G] [MeadowQP G]

lemma rosy (w : P.Works)
    (a : H.Y.Pt) (ha : a ⤳ bpt H.y)
    (hd : Nat.card (J σ ρ) ≤ dimCl a)
    (hs : ptMap H.i a ∈ D.sel) :
    0 < P.cost := by
  have hn : ptMap H.i a ⤳ bpt D.site := by
    rw [← H.lift, bpt_comp]
    exact ha.map (continuous_ptMap _)
  have hi : ptSpec _ (ptMap H.i a) ≤ ptSpec _ (bpt D.site) :=
    (PrimeSpectrum.le_iff_specializes ..).mpr (hn.map (ptSpec _).continuous)
  apply ink_means P H.centered w
  apply hi
  have hb := bottom_only G (J σ ρ) _ (hd.trans
    (thick G _ H.special.charted (meridian_iso P H w) a ha))
  clear ha hd hi
  induction a using Pt.inductionField with
  | point K x =>
    let y : D.R →ₐ[G.k] K := (show D.R ⟶ _ from H.i.app x).hom
    rw [ptMap_point, ptSpec_point] at hb ⊢
    rw [ptMap_point] at hs hn
    change y (ink P) = 0
    rw [← ink_eval]
    have zy : y P.t = 0 := by
      apply eq_zero_of_pow_eq_zero (n := P.q)
      rw [← map_pow, w.pow_t]
      exact vertical H x
    refine (w.selected y hn zy ?_).1.mpr hs
    rw [algebraicIndependent_iff]
    have e : MvPolynomial.aeval (fun i => y (P.coords (some i))) =
        y.comp (MvPolynomial.aeval (P.coords <| some ·)) := by
      apply MvPolynomial.algHom_ext; simp
    rw [e]
    intro p hp
    exact hb.le hp

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bill
