module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Skeleton
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Decay
public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketAppend
public import OAI.NumberTheory.Transcendence.Deep.Relative.VGood

/-!
# Measurement of vertical periods

First extend the absolute spot-check flag and T-block compatibility to
_all_ paths to the tested fiber. This is because paths inducing the same
embedding differ by a geometric loop, hence with identity T-block.

Then descend vertical comparison to the flag quotient using detection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Matrix Module MeasureET Deep Rel Arith.Local Betti Groups B

variable {pp : PP} {t : Sys ⊥ Unit}

variable [StiffGeometry]

namespace Setup.RoutePack

variable {S : Setup} {τ : ℂ} {r : S.Capsule τ} {p : Nat.Primes}
  (g : RoutePack r p) {X : Sys ⊥ S.T}

variable {x : Qpbar p}

lemma closed_pre (pp : PP) (hx : S.On x) (a : g.K.Arrow (closedPt x hx)) (k : g.K.Γ) :
    closedMatrix pp g.T r.e x hx a =
      (g.T.rhoC k).val.map ((algebraMap _ _).comp (qPr p)) *
      closedMatrix pp g.T r.e x hx (g.K.pre a k) := by
  let b := g.T.basis p a
  let b' := g.T.basis p (g.K.pre a k)
  have hb : b.toMatrix b' = (g.T.rhoC k).val.map (qPr p) := g.T.basis_pre p a k
  have he : (b.baseChange (BDPlus p)).toMatrix (b'.baseChange _) =
      (g.T.rhoC k).val.map ((algebraMap _ _).comp (qPr p)) := by
    change _ = ((g.T.rhoC k).val.map (qPr p)).map (algebraMap _ _)
    rw [← hb]
    ext
    rw [Basis.toMatrix_apply, Basis.baseChange_apply, Basis.baseChange_repr_tmul,
      Algebra.smul_def,mul_one]
    rfl
  rw [← he]
  exact (Basis.toMatrix_mul_toMatrix ..).symm

abbrev sky {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) :=
  (pEmbed p ι).comp (BD.inc p).toRingHom

omit [StiffGeometry] in
lemma sky_inj (ι : qbar →+* Qpbar p) : Function.Injective (sky ι) :=
  (pEmbed p ι).injective.comp (BD.inj p)

variable {g}

theorem Spots.closed (h : g.Spots pp t X)
    (hu : UnramRoot p x) (hx : S.On x) (a : g.K.Arrow (closedPt x hx)) :
    IsFlag (closedMatrix pp g.T r.e x hx a) ∧
    (tblock (closedMatrix pp g.T r.e x hx a)).map (sky (g.K.inc a)) =
      (X.pp p (g.K.inc a)).valᵀ := by
  have halg : IsAlgebraic ℚ x := by
    obtain ⟨n,hn,-,he⟩ := hu
    exact .of_pow (Nat.pos_of_ne_zero hn) (he.symm ▸ isAlgebraic_one)
  obtain ⟨b,hinc,-,hb⟩ := h p (g.K.inc a) x halg hx
  obtain ⟨k,rfl⟩ := (g.K.bijective_pre a).surjective b
  have hk : g.K.gal k = 1 := by
    ext z : 1
    apply (g.K.inc a).injective
    rw [← g.K.inc_pre, hinc]
    rfl
  rw [g.closed_pre pp hx a k]
  have hfb : IsFlag (closedMatrix pp g.T r.e x hx (g.K.pre a k)) :=
    .of_map _ (sky_inj (g.K.inc a)) hb.flag
  refine ⟨((g.D.flag k).map _).mul hfb, ?_⟩
  rw [((g.D.flag k).map _).tblock_mul hfb, tblock_map, g.D.ker k hk, Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  exact hb.t_eq

variable (g)

/-- Étale packet service. -/
abbrev service := g.D.rep r.H

abbrev read (M : Beacon.Model S.beacon p) : Reader g.service p :=
  fun a => readVec (g.T.coord (y := .gauss _ p) p a (S.gaussET (p := p) M))

abbrev CloudTable (l : ℕ) :=
  g.K.Arrow (.gauss _ p) → PX.XRoot p →
    Matrix S.indices S.indices (PX.BTGauss p l)

variable {l : ℕ} [NeZero l]

def toTable (P : g.CloudTable l) : Table g.service p l :=
  fun a xs => (P a xs).toBlocks₂₂ᵀ

omit [StiffGeometry] in
private lemma extract_entry {R : Type} [CommRing R] [Algebra ℚ R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R) (i j : ι) :
    (algebraMap ℤ _ ∘ Pi.single i 1) ⬝ᵥ (A *ᵥ (algebraMap ℚ _ ∘ Pi.single j 1)) =
      A i j := by
  rw [show algebraMap ℤ R ∘ Pi.single i 1 = Pi.single i 1 by
      ext x; by_cases h : x = i <;> simp [h],
    show algebraMap ℚ R ∘ Pi.single j 1 = Pi.single j 1 by
      ext x; by_cases h : x = j <;> simp [h]]
  simp

variable {g} {M : Beacon.Model S.beacon p} {P : g.CloudTable l}
    (h : g.Spots pp t X)
    (hp : VGood (p := p) pp g.T r.e M P)

include h hp in
theorem Spots.cloud_flag (a) (xs) : IsFlag (P a xs) := by
  obtain ⟨η⟩ := ((IsAIC.iff_isAlgClosed qbar).mpr inferInstance).cyclo p
  have entry (i j : S.indices)
      (e : ∀ A : Matrix S.indices S.indices (BDPlus p), IsFlag A → A i j = 0) :
      P a xs i j = 0 := by
    have k := hp.detect (Pi.single j 1) (Pi.single i 1) η 0 0
    simp only [extract_entry,map_zero,zero_mul] at k
    exact k (fun x hu hx b => e _ (h.closed hu hx b).1) _ _
  constructor
  · ext i j; exact entry _ _ (fun _ k => congrFun (congrFun k.u i) j)
  · ext i j; exact entry _ _ (fun _ k => congrFun (congrFun k.t i) j)

section

variable {U F T : Type} [Fintype U] [Fintype F] [Fintype T]

abbrev injectEnd {R : Type} [Zero R] (x : T → R) : U ⊕ F ⊕ T → R :=
  Sum.elim 0 (Sum.elim 0 x)

omit [StiffGeometry] in
private lemma extract_end {R : Type} [CommRing R] [Algebra ℚ R]
    (A : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R) (d : T → ℚ) (u : T → ℤ) :
    (algebraMap ℤ _ ∘ injectEnd u) ⬝ᵥ (A *ᵥ (algebraMap ℚ _ ∘ injectEnd d)) =
      (algebraMap ℚ _ ∘ d) ⬝ᵥ ((tblock A)ᵀ *ᵥ (algebraMap ℤ _ ∘ u)) := by
  rw [dotProduct_mulVec _ (tblock A)ᵀ, vecMul_transpose,dotProduct_comm (_ *ᵥ _)]
  simp [injectEnd,mulVec,dotProduct,Fintype.sum_sum_type,tblock]
  rfl

end

omit [StiffGeometry] in
private lemma sky_rat (ι : qbar →+* Qpbar p) {k I : Type} [CommRing k]
    [Algebra k (BDPlus p)] [Algebra k ℂ] [Subsingleton (k →+* ℂ)] (v : I → k) :
    sky ι ∘ (algebraMap k _ ∘ v) = algebraMap k ℂ ∘ v :=
  funext fun _ => DFunLike.congr_fun
    (Subsingleton.elim ((sky ι).comp (algebraMap k _)) (algebraMap k ℂ)) _

include h in
theorem Spots.closed_relation (d : S.T → ℚ) (u : S.T → ℤ)
    (η : Cyclo p qbar) (n : ℕ) (c : ℚ_[p])
    (hr : ∀ ι, (algebraMap ℚ ℂ ∘ d) ⬝ᵥ ((X.pp p ι).val *ᵥ (algebraMap ℤ ℂ ∘ u)) =
      pSlot ι c * tSlot η ι ^ n)
    (hu : UnramRoot p x) (hx : S.On x) (a : g.K.Arrow (closedPt x hx)) :
    (algebraMap ℤ _ ∘ injectEnd u) ⬝ᵥ
        (closedMatrix pp g.T r.e x hx a *ᵥ (algebraMap ℚ _ ∘ injectEnd d)) =
      algebraMap ℚ_[p] _ c * closedT η (g.K.inc a) ^ n := by
  apply sky_inj (g.K.inc a)
  have map (A : Matrix S.T S.T (BDPlus p)) v :
      sky (g.K.inc a) ∘ (A *ᵥ v) = A.map (sky (g.K.inc a)) *ᵥ (sky (g.K.inc a) ∘ v) :=
    funext fun _ => RingHom.map_mulVec ..
  rw [extract_end, RingHom.map_dotProduct, map, sky_rat, sky_rat,
    transpose_map, (h.closed hu hx a).2, transpose_transpose, hr, map_mul, map_pow]
  simp only [sky, pSlot, tSlot, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    closedT, BD.inc_t, AlgHom.map_algebraMap]

omit [StiffGeometry] in
private lemma pre_aux {U F T : Type} [Fintype U] [Fintype F] [Fintype T]
    [DecidableEq U] [DecidableEq F] [DecidableEq T]
    {R : Type} [CommRing R]
    {A : GL (U ⊕ F ⊕ T) R} (hf : IsFlag A.val)
    {P Q : Matrix (U ⊕ F ⊕ T) (U ⊕ F ⊕ T) R} (he : P = A.val * Q) :
    Q.toBlocks₂₂ᵀ = P.toBlocks₂₂ᵀ * hf.extGL.val := by
  have hq : Q = A⁻¹.val * P := by rw [he,← mul_assoc,Units.inv_mul,one_mul]
  rw [hq, toBlocks₂₂_mul_upper hf.gl_inv.u, transpose_mul]
  rfl

include h hp

theorem Spots.correct : Correct X (g.read M) (g.toTable P) where
  pre a k xs :=
    pre_aux ((g.D.flag k).gl_map _) (hp.pre a k xs)
  bound := by
    obtain ⟨c,hc⟩ := hp.bound
    exact ⟨c,fun _ _ _ _ => hc ..⟩
  lip := by
    obtain ⟨c,hc⟩ := hp.lip
    exact ⟨c,fun _ _ _ _ h _ _ => hc _ _ _ _ h _ _⟩
  gal σ hσ a xs := congrArg (transpose ∘ toBlocks₂₂) (hp.gal σ hσ a xs)
  pole := by
    obtain ⟨b,hb⟩ := hp.pole
    exact ⟨b,fun _ _ _ _ => hb ..⟩
  reader a xs := by
    have := congrArg readVec (hp.reader a xs)
    rw [(h.cloud_flag hp a xs).readVec_mulVec] at this
    rw [toTable, vecMul_transpose]
    exact this
  detect d u η n c _ hr a xs := by
    have := hp.detect _ _ η n c (fun _ => h.closed_relation d u η n c hr) a xs
    rw [extract_end] at this
    exact this

end Setup.RoutePack

theorem Skeleton.measures_b [MarkerDenom] {geo : GeoPred} (hs : Skeleton pp geo t)
    (hv : VerticalMatrix pp) :
    Measures geo t BAppend := by
  apply hs.measures
  intro p S r g X hf hs
  obtain ⟨M⟩ := hf.fortified.2
  refine ⟨r.decaying hf.fortified,g.service,g.read M,g.layers.packets M,fun l _ => ?_⟩
  obtain ⟨P,hP⟩ := hv g.T r.e M hf.fortified l
  exact ⟨_,hs.correct hP⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M
