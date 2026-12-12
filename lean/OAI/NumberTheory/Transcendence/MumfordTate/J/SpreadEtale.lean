module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.SpreadTransfer

/-!
# Étale maps between matrix groups

Test the infinitesimal lifting criterion on matrices. Apply to the
cover after spreading the power quasisection: on infinitesimal points,
N-th power is bijective, so the covering map induces a bijection too.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Groups Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {G : Model n} {c : Cover G}
variable {A R : Type} [CommRing A] [CommRing R]

local notation "GLm" => GeneralLinearGroup.map

open Function

section criterion

private lemma etale_of_lift {B D : Type} [CommRing B] [CommRing D] [Algebra R B] [Algebra R D]
    [Algebra.FinitePresentation R B] [Algebra.FinitePresentation R D]
    (φ : B →ₐ[R] D)
    (h : ∀ {S T : Type} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
      (π : S →ₐ[R] T), Surjective π → (RingHom.ker π)^2 = ⊥ →
      ∀ (x : B →ₐ[R] S) (v : D →ₐ[R] T), v.comp φ = π.comp x →
        ∃! y, π.comp y = v ∧ y.comp φ = x) :
    φ.toRingHom.Etale := by
  let := φ.toRingHom.toAlgebra
  have : IsScalarTower R B D := .of_algebraMap_eq fun x => (φ.commutes x).symm
  change Algebra.Etale B D
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_, (Cover.fp_algHom φ).1⟩
  intro S _ _ I hI
  let := Algebra.compHom S (algebraMap R B)
  have : IsScalarTower R B S := .of_algebraMap_eq' rfl
  rw [bijective_iff_existsUnique]
  intro v
  let x := IsScalarTower.toAlgHom R B S
  have eker : RingHom.ker (Ideal.Quotient.mkₐ R I) = I := Ideal.mk_ker
  obtain ⟨y, ⟨hy,hx⟩, unique⟩ := h (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ_surjective R I)
    (by rwa [eker]) x (v.restrictScalars R) (AlgHom.ext fun b => v.commutes b)
  let z : D →ₐ[B] S := { y.toRingHom with commutes' := AlgHom.congr_fun hx }
  refine ⟨z, AlgHom.ext fun t => AlgHom.congr_fun hy t, fun w hw =>
    AlgHom.ext fun t => AlgHom.congr_fun (unique (w.restrictScalars R)
      ⟨AlgHom.ext fun a => AlgHom.congr_fun hw a, AlgHom.ext fun b => w.commutes b⟩) t⟩

theorem Model.etale_of_correct
    {m : Type} [Fintype m] [DecidableEq m] {H : Model m}
    [Algebra.FormallySmooth R (H.Coord R)]
    (hg : G.ClosureIdeal R) (hh : H.ClosureIdeal R)
    (φ : G.Coord R →ₐ[R] H.Coord R)
    (q : ∀ (S : Type) [CommRing S] [Algebra R S], GL m S → GL n S)
    (hq : ∀ {S : Type} [CommRing S] [Algebra R S] (y : H.Coord R →ₐ[R] S),
      q S (GLm y.toRingHom hh.universal) = GLm (y.comp φ).toRingHom hg.universal)
    (correct : ∀ {S T : Type} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
      (π : S →ₐ[R] T), (RingHom.ker π)^2 = ⊥ →
      ∀ {x w}, x ∈ G.pts S → w ∈ H.pts S →
      GLm π.toRingHom (q S w) = GLm π.toRingHom x →
      ∃! y, y ∈ H.pts S ∧ GLm π.toRingHom y = GLm π.toRingHom w ∧ q S y = x) :
    φ.toRingHom.Etale := by
  have := G.coord_fp R
  have := H.coord_fp R
  apply etale_of_lift
  intro S T _ _ _ _ π surj hs x v e
  have nil : IsNilpotent (RingHom.ker π) := ⟨2, hs⟩
  let w := Algebra.FormallySmooth.liftOfSurjective v π surj nil
  have ew : π.comp w = v := AlgHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply v π surj nil)
  rw [← ew] at e ⊢
  have e' : GLm π.toRingHom (q S (GLm w.toRingHom hh.universal)) =
      GLm π.toRingHom (GLm x.toRingHom hg.universal) := by
    rw [hq]
    exact congrArg (fun f : G.Coord R →ₐ[R] T => GLm f.toRingHom hg.universal) e
  obtain ⟨y, ⟨hy,ey,qy⟩, unique⟩ := correct π hs (G.map_mem _ hg.universal_mem)
    (H.map_mem _ hh.universal_mem) e'
  refine ⟨evalPoint R hy, ⟨hh.hom_ext ?_, hg.hom_ext ?_⟩, fun z hz => hh.hom_ext ?_⟩
  · change GLm π.toRingHom (GLm (evalPoint R hy).toRingHom _) = _
    rw [hh.eval_universal]
    exact ey
  · rw [← hq, hh.eval_universal, qy]
  · rw [hh.eval_universal]
    refine unique _ ⟨H.map_mem _ hh.universal_mem, ?_, by rw [hq, hz.2]⟩
    exact congrArg (fun f : H.Coord R →ₐ[R] T => GLm f.toRingHom hh.universal) hz.1

end criterion

namespace Infinitesimal

variable {S T : Type} [CommRing S] [CommRing T]
    (π : S →+* T) (hs : (RingHom.ker π)^2 = ⊥)

include hs

private lemma product {a b : S} (ha : π a = 0) (hb : π b = 0) : a * b = 0 :=
  show a * b ∈ (⊥ : Ideal S) by
    rw [← hs, pow_two]
    exact Ideal.mul_mem_mul ha hb

private lemma add {x y : GL n S} (hx : GLm π x = 1) (hy : GLm π y = 1) :
    (x*y).val - 1 = (x.val - 1) + (y.val - 1) := by
  have ex : (x.val - 1).map π = 0 := by
    change π.mapMatrix _ = _
    rw [map_sub, map_one]
    exact sub_eq_zero.mpr (congrArg Units.val hx)
  have ey : (y.val - 1).map π = 0 := by
    change π.mapMatrix _ = _
    rw [map_sub, map_one]
    exact sub_eq_zero.mpr (congrArg Units.val hy)
  have h : (x.val - 1) * (y.val - 1) = 0 := Matrix.ext fun i j => by
    rw [mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun k _ => product π hs
      (congrFun (congrFun ex i) k) (congrFun (congrFun ey k) j)
  rw [sub_mul, mul_sub, mul_one, one_mul, sub_eq_zero, sub_eq_iff_eq_add] at h
  rw [Units.val_mul,h]
  abel

lemma val_pow (N : ℕ) {x : GL n S} (hx : GLm π x = 1) :
    (x^N).val - 1 = (N : S) • (x.val - 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, add π hs (by rw [map_pow, hx, one_pow]) hx,
      ih, Nat.cast_succ, add_smul, one_smul]

lemma of_pow {N : ℕ} (hN : IsUnit (N : S)) {x : GL n S}
    (hx : GLm π x = 1) (h : x^N = 1) : x = 1 := by
  have e := val_pow π hs N hx
  rw [h, Units.val_one, sub_self] at e
  exact Units.ext (sub_eq_zero.mp (hN.smul_eq_zero.mp e.symm))

private lemma affine {B : Type} [CommRing B] (f g : B →+* S) (e : ∀ b, π (f b) = π (g b))
    (t : S) :
    ∃ r : B →+* S, (∀ b, r b = f b + t * (g b - f b)) ∧ π.comp r = π.comp f := by
  let r : B →+* S :=
    { toFun := fun b => f b + t * (g b - f b)
      map_one' := by simp
      map_zero' := by simp
      map_add' a b := by rw [map_add,map_add]; ring
      map_mul' a b := by
        rw [map_mul,map_mul]
        have h : (g a - f a) * (g b - f b) = 0 :=
          product π hs (by simp [e]) (by simp [e])
        linear_combination (t - t*t)*h }
  exact ⟨r, fun _ => rfl, RingHom.ext fun b => by
    change π (f b + t * _) = π (f b)
    simp [e]⟩

private lemma root_generic {N : ℕ} (hN : IsUnit (N : S))
    {B : Type} [CommRing B] (f g : B →+* S) (e : ∀ b, π (f b) = π (g b))
    {u : GL n B} (hu : u ∈ G.pts B) (e₁ : GLm f u = 1) :
    ∃ z ∈ G.pts S, GLm π z = 1 ∧ z ^ N = GLm g u := by
  obtain ⟨t,ht⟩ := isUnit_iff_exists_inv.mp hN
  obtain ⟨r,hr,er⟩ := affine π hs f g e t
  let z := GLm r u
  have hz : GLm π z = 1 := by
    change GLm (π.comp r) u = 1
    rw [er]
    change GLm π (GLm f u) = 1
    rw [e₁, map_one]
  refine ⟨z, G.map_mem _ hu, hz, Units.ext (sub_left_injective (b := 1) ?_)⟩
  have eq : z.val = (GLm f u).val + t • ((GLm g u).val - (GLm f u).val) :=
    Matrix.ext fun _ _ => hr _
  change (z^N).val - 1 = _
  rw [val_pow π hs N hz, eq, e₁, Units.val_one, add_sub_cancel_left, smul_smul, ht, one_smul]

lemma root {N : ℕ} (hN : IsUnit (N : S)) (hg : G.ClosureIdeal S) (hm : G.IsGroup S)
    {x} (hx : x ∈ G.pts S) (ex : GLm π x = 1) :
    ∃ z ∈ G.pts S, GLm π z = 1 ∧ z ^ N = x := by
  let := π.toAlgebra
  let a := Algebra.ofId S T
  have e : a.comp (Model.evalPoint S hm.one_mem) = a.comp (Model.evalPoint S hx) :=
    hg.hom_ext (by
      change GLm π (GLm (Model.evalPoint S hm.one_mem).toRingHom _) =
        GLm π (GLm (Model.evalPoint S hx).toRingHom _)
      rw [hg.eval_universal, hg.eval_universal, map_one, ex])
  simpa only [hg.eval_universal] using root_generic π hs hN
    (Model.evalPoint S hm.one_mem).toRingHom (Model.evalPoint S hx).toRingHom
    (AlgHom.congr_fun e) hg.universal_mem (hg.eval_universal _)

end Infinitesimal

namespace Cover.PowerSpec

variable {N : ℕ} {a : c.PowerPoly A} {S T : Type} [CommRing S] [CommRing T]
    [Algebra A S] [Algebra A T] (π : S →ₐ[A] T)

private lemma congr (P : c.PowerSpec S N a) {x y} (hx : x ∈ G.pts S) (hy : y ∈ G.pts S)
    (h : GLm π.toRingHom x = GLm π.toRingHom y) :
    GLm π.toRingHom (P.eval hx) = GLm π.toRingHom (P.eval hy) := by
  apply inj_glEntries
  funext j
  rw [glEntries_map, glEntries_map, Function.comp_apply, Function.comp_apply, P.entries, P.entries]
  exact (aeval_glEntries_map π x _).symm.trans (by rw [h, aeval_glEntries_map]; rfl)

lemma kernel_pow (P : c.PowerSpec S N a) {v} (hv : v ∈ c.H.pts S) (hv' : c.q v = 1) :
    v ^ N = 1 := by
  rw [← P.eval_q hv]
  simpa only [hv'] using P.eval_one

lemma correct (P : c.PowerSpec S N a) (hg : G.ClosureIdeal S)
    (hs : (RingHom.ker π)^2 = ⊥) (hN : IsUnit (N : S))
    {x w} (hx : x ∈ G.pts S) (hw : w ∈ c.H.pts S)
    (e : GLm π.toRingHom (c.q w) = GLm π.toRingHom x) :
    ∃! y, y ∈ c.H.pts S ∧ GLm π.toRingHom y = GLm π.toRingHom w ∧ c.q y = x := by
  have g := P.hom.target
  have h := P.hom.source
  obtain ⟨z,hz,ez,eN⟩ := Infinitesimal.root π.toRingHom hs hN hg g
    (g.mul_mem (g.inv_mem (P.hom.q_mem hw)) hx) (by rw [map_mul,map_inv,e,inv_mul_cancel])
  let y := w * P.eval hz
  have hy : y ∈ c.H.pts S := h.mul_mem hw (P.eval_mem _)
  have qy : c.q y = x := by
    rw [P.hom.q_mul hw (P.eval_mem _), P.q_eval, eN, mul_inv_cancel_left]
  have ey : GLm π.toRingHom y = GLm π.toRingHom w := by
    rw [map_mul, congr π P hz g.one_mem (by rwa [map_one]), P.eval_one, map_one, mul_one]
  refine ⟨y, ⟨hy,ey,qy⟩, ?_⟩
  rintro y' ⟨hy',ey',qy'⟩
  apply inv_mul_eq_one.mp
  exact Infinitesimal.of_pow π.toRingHom hs hN (by rw [map_mul,map_inv,ey',ey,inv_mul_cancel])
    (P.kernel_pow (h.mul_mem (h.inv_mem hy') hy)
      (by rw [P.hom.q_mul (h.inv_mem hy') hy,P.hom.q_inv hy',qy',qy,inv_mul_cancel]))

end Cover.PowerSpec

namespace Cover

lemma coordMap_etale [Algebra A ℂ] [Algebra A R] (M : Submonoid ℤ) [IsLocalization M A]
    (hc : c.Isogeny ℂ)
    (hs : c.H.ClosureIdeal R) (hu : c.IsHom (c.H.Coord R)) (ht : G.ClosureIdeal R)
    [Algebra.FormallySmooth R (c.H.Coord R)]
    {N : ℕ} (hN : IsUnit (N : R)) {a : c.PowerPoly A} (ha : c.PowerCert N a) :
    (coordMap hs hu).toRingHom.Etale := by
  apply Model.etale_of_correct ht hs _ (fun _ => c.q)
  · intro S _ _ y
    rw [hu.q_map _ hs.universal_mem, ← coordMap_universal hs hu ht]
    rfl
  · intro S T _ _ _ _ π hπ x w hx hw e
    let := Algebra.compHom S (algebraMap A R)
    let := Algebra.compHom T (algebraMap A R)
    have : IsScalarTower A R S := .of_algebraMap_eq' rfl
    have : IsScalarTower A R T := .of_algebraMap_eq' rfl
    have hg := ht.map (algebraMap R S)
    have P := ha.spread M hc (hs.map (algebraMap R S)) hg
    exact P.correct (π.restrictScalars A) hg hπ
      (by simpa using hN.map (algebraMap R S)) hx hw e

end Cover
end OAI.NumberTheory.Transcendence.MumfordTate.J
