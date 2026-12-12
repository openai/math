module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.SheetLifts
import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.EtaleLemmas
import OAI.NumberTheory.Transcendence.Curves.Cover.BaseChange
import OAI.NumberTheory.Transcendence.MixedTate.BG.Ring
import OAI.NumberTheory.Transcendence.Deep.Frob.Localized

/-!
# Components of an affine pullback

A corner is characterized by the map back being étale,
commutation and generation. Consequently this condition composes.

This builds on the proof of the return bounds.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

open MarkedSystems

/-! ## A few pushouts -/

section
variable {W H Z X : Type} [CommRing W] [CommRing H] [CommRing Z] [CommRing X]

structure Weld (w : W →+* H) (f : W →+* Z) (h : H →+* X) (z : Z →+* X) : Prop where
  comm : h.comp w = z.comp f
  lift {T : Type} [CommRing T] (u : H →+* T) (v : Z →+* T) (e : u.comp w = v.comp f) :
    ∃ g : X →+* T, g.comp h = u ∧ g.comp z = v
  uniq {T : Type} [CommRing T] {a b : X →+* T}
    (l : a.comp h = b.comp h) (r : a.comp z = b.comp z) : a = b

open scoped TensorProduct
open Algebra.TensorProduct

lemma Weld.exists_etale {w : W →+* H} (hw : w.Etale) (f : W →+* Z) :
    ∃ (X : Type) (_ : CommRing X) (h : H →+* X) (z : Z →+* X),
      Weld w f h z ∧ z.Etale := by
  let := w.toAlgebra
  let := f.toAlgebra
  have : Algebra.Etale W H := hw
  refine ⟨H ⊗[W] Z, inferInstance, includeLeftRingHom, includeRight.toRingHom, ⟨?_, ?_, ringHom_ext⟩,
    etale_right W H Z⟩
  · exact (IsScalarTower.algebraMap_eq W H _).symm.trans includeRight.comp_algebraMap.symm
  · intro T _ u v e
    exact ⟨_, RingHom.tensorDesc_inl (R := W) e, RingHom.tensorDesc_inr e⟩

end

variable {W H Z Y : Hall} {L : IntermediateField ℚ ℂ}
variable {w : Hom H W} {f : Hom Z W}

lemma etale_comp {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    {f : A →+* B} {g : B →+* C} (hf : f.Etale) (hg : g.Etale) : (g.comp f).Etale :=
  RingHom.Etale.stableUnderComposition _ _ hf hg

lemma etale_nf (K : Type) [Field K] [CharZero K] [FiniteDimensional ℚ K] :
    (algebraMap ℚ K).Etale :=
  RingHom.etale_algebraMap.mpr Curves.Cover.finite_etale_extension

lemma Pull.exists_etale [FiniteDimensional ℚ L]
    (w : Hom H W) (hw : w.ψ.Etale) (f : Hom Z W)
    (l : H.E ≤ L) (r : Z.E ≤ L) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra L R)
      (h : H.A →+* R) (z : Z.A →+* R),
      Pull w f l r h z ∧ z.Etale := by
  obtain ⟨X, _, h,z,e,ez⟩ := Weld.exists_etale hw f.ψ
  -- Push out again over the tensor of the two fields of constants.
  obtain ⟨P, _, a,b,c,eb⟩ := Weld.exists_etale (etale_nf H.E) (algebraMap ℚ Z.E)
  obtain ⟨i,ia,ib⟩ := c.lift (IntermediateField.inclusion l).toRingHom
    (IntermediateField.inclusion r).toRingHom (Subsingleton.elim ..)
  have ei : i.Etale := by
    refine OAI.NumberTheory.Transcendence.MixedTate.BG.et_cancel (etale_comp (etale_nf Z.E) eb) ?_
    rw [Subsingleton.elim (i.comp _) (algebraMap ℚ L)]
    exact etale_nf L
  obtain ⟨j,ja,jb⟩ := c.lift (h.comp (algebraMap H.E H.A)) (z.comp (algebraMap Z.E Z.A))
    (Subsingleton.elim ..)
  obtain ⟨R, _, k,t,d,et⟩ := Weld.exists_etale ei j
  let := k.toAlgebra
  refine ⟨R, _, _, t.comp h,t.comp z,⟨⟨?_, ?_, ?_⟩, ?_⟩, etale_comp ez et⟩
  · apply RingHom.congr_fun (show ((t.comp h).comp _ = k.comp (IntermediateField.inclusion l).toRingHom) from ?_)
    rw [RingHom.comp_assoc, ← ja, ← RingHom.comp_assoc, ← d.comm, RingHom.comp_assoc, ia]
  · apply RingHom.congr_fun (show ((t.comp z).comp _ = k.comp (IntermediateField.inclusion r).toRingHom) from ?_)
    rw [RingHom.comp_assoc, ← jb, ← RingHom.comp_assoc, ← d.comm, RingHom.comp_assoc, ib]
  · rw [RingHom.comp_assoc, e.comm, RingHom.comp_assoc]
  · intro T _ _ u v huv
    obtain ⟨g,gh,gz⟩ := e.lift u v huv.comm
    have square : (algebraMap L T).comp i = g.comp j := by
      symm
      apply c.uniq
      · rw [RingHom.comp_assoc, RingHom.comp_assoc, ia, ja, ← RingHom.comp_assoc, gh]
        exact RingHom.ext huv.left
      · rw [RingHom.comp_assoc, RingHom.comp_assoc, ib, jb, ← RingHom.comp_assoc, gz]
        exact RingHom.ext huv.right
    obtain ⟨p,pk,pt⟩ := d.lift _ _ square
    have ph : p.comp (t.comp h) = u := by rw [← RingHom.comp_assoc, pt, gh]
    have pz : p.comp (t.comp z) = v := by rw [← RingHom.comp_assoc, pt, gz]
    refine ⟨⟨p,RingHom.congr_fun pk⟩,⟨ph,pz⟩,?_⟩
    rintro q ⟨qh,qz⟩
    apply AlgHom.coe_ringHom_injective
    exact d.uniq (q.comp_algebraMap.trans pk.symm) (e.uniq
      (by rw [RingHom.comp_assoc, RingHom.comp_assoc]; exact qh.trans ph.symm)
      (by rw [RingHom.comp_assoc, RingHom.comp_assoc]; exact qz.trans pz.symm))

namespace Pull

variable {l : H.E ≤ L} {r : Z.E ≤ L}
variable {R S : Type} [CommRing R] [Algebra L R] [CommRing S] [Algebra L S]
variable {h : H.A →+* R} {z : Z.A →+* R}
variable (p : Pull w f l r h z)
include p

lemma loop {a : R →ₐ[L] S} {b : S →ₐ[L] R} {i : H.A →+* S} {j : Z.A →+* S}
    (ah : a.toRingHom.comp h = i) (az : a.toRingHom.comp z = j)
    (bi : b.toRingHom.comp i = h) (bj : b.toRingHom.comp j = z) :
    b.comp a = AlgHom.id L R := by
  subst i
  subst j
  exact (p.universal _ _ p.square).unique ⟨bi,bj⟩ ⟨rfl,rfl⟩

lemma generates (s : Subring R)
    (hc : ∀ c, algebraMap L R c ∈ s) (hh : ∀ x, h x ∈ s) (hz : ∀ x, z x ∈ s)
    (x : R) : x ∈ s := by
  let T : Subalgebra L R := {s with algebraMap_mem' := hc}
  obtain ⟨a, ah, az⟩ := (p.universal (h.codRestrict T hh) (z.codRestrict T hz)
    ⟨fun _ => Subtype.ext (p.square.left _), fun _ => Subtype.ext (p.square.right _),
     RingHom.ext fun _ => Subtype.ext (RingHom.congr_fun p.square.comm _)⟩).exists
  have : a x = x := DFunLike.congr_fun (p.loop (b := T.val) ah az rfl rfl) x
  exact this ▸ (a x).property

lemma etale [FiniteDimensional ℚ L] (hw : w.ψ.Etale) : z.Etale := by
  obtain ⟨T, _, _, i,j,q,ej⟩ := exists_etale w hw f l r
  obtain ⟨a,ah,az⟩ := (p.universal _ _ q.square).exists
  obtain ⟨b,bi,bj⟩ := (q.universal _ _ p.square).exists
  rw [← bj]
  refine etale_comp ej (.of_bijective ⟨?_, ?_⟩)
  · exact Function.LeftInverse.injective (g := a) (DFunLike.congr_fun (q.loop bi bj ah az))
  · exact fun x => ⟨a x, DFunLike.congr_fun (p.loop ah az bi bj) x⟩

end Pull

namespace Corner

variable {u : Hom Y H} {b : Hom Y Z}

lemma etale (c : Corner w f u b) (hw : w.ψ.Etale) : b.ψ.Etale := by
  obtain ⟨R, _, _, h,z,p,a,-,az,cl⟩ := c.component
  rw [← az]
  exact etale_comp (a.etale hw) cl.etale

lemma back (c : Corner w f u b) (hw : w.ψ.Etale) :
    b.ψ.Etale ∧ Function.Injective b.ψ :=
  ⟨c.etale hw, etale_injective (c.etale hw)⟩

def Generates (u : Hom Y H) (b : Hom Y Z) : Prop :=
  ∀ s : Subring Y.A, (∀ x, algebraMap Y.E Y.A x ∈ s) →
    (∀ x, u.ψ x ∈ s) → (∀ x, b.ψ x ∈ s) → ∀ x, x ∈ s

lemma generates (c : Corner w f u b) : Generates u b := by
  obtain ⟨R, _, _, h,z,p,a,ah,az,cl⟩ := c.component
  intro s k l r x
  obtain ⟨y,rfl⟩ := cl.surj x
  rw [← ah] at l
  rw [← az] at r
  exact a.generates (s.comap p.toRingHom)
    (fun t => show p _ ∈ s by rw [p.commutes]; exact k _) l r y

lemma of_gen (hw : w.ψ.Etale) (e : w.comp u = f.comp b) (hb : b.ψ.Etale) (g : Generates u b) :
    Corner w f u b := by
  obtain ⟨R, _, _, h,z,a,ez⟩ := Pull.exists_etale w hw f u.le b.le
  obtain ⟨p,ah,az⟩ := (a.universal u.ψ b.ψ ⟨u.comm,b.comm,congrArg Hom.ψ e⟩).exists
  exact ⟨e,R,_,_,h,z,p,a,ah,az,Clopen.of_etale (OAI.NumberTheory.Transcendence.MixedTate.BG.et_cancel ez (by rwa [az]))
    (g p.range.toSubring p.range.algebraMap_mem
      (fun x => ⟨h x,RingHom.congr_fun ah x⟩)
      (fun x => ⟨z x,RingHom.congr_fun az x⟩))⟩

lemma hom_ext (c : Corner w f u b) {T : Type} [CommRing T] {g h : Y.A →+* T}
    (e : g.comp (algebraMap Y.E Y.A) = h.comp (algebraMap Y.E Y.A))
    (l : g.comp u.ψ = h.comp u.ψ) (r : g.comp b.ψ = h.comp b.ψ) : g = h :=
  RingHom.ext (c.generates (g.eqLocus h)
    (RingHom.congr_fun e) (RingHom.congr_fun l) (RingHom.congr_fun r))

lemma paste {J X : Hall} {v : Hom J H} {t : Hom X J} {a : Hom X Y}
    (c : Corner w f u b) (d : Corner v u t a) (hw : w.ψ.Etale) (hv : v.ψ.Etale) :
    Corner (w.comp v) f t (b.comp a) := by
  refine of_gen (etale_comp hw hv) ?_ (etale_comp (c.etale hw) (d.etale hv)) ?_
  · rw [Hom.comp_assoc, d.comm, ← Hom.comp_assoc, c.comm, Hom.comp_assoc]
  · intro s k l r
    refine d.generates s k l (c.generates (s.comap a.ψ) ?_ ?_ r)
    · exact fun _ => show a.ψ _ ∈ s by rw [a.comm]; exact k _
    · change ∀ x, (u.comp a).ψ x ∈ s
      rw [← d.comm]
      exact fun _ => l _

lemma trivial (f : Hom Z W) : Corner (.id _) f f (.id _) :=
  of_gen (.of_bijective Function.bijective_id) rfl (.of_bijective Function.bijective_id)
    fun _ _ _ r => r

end Corner

variable {σ : Type} [Fintype σ] {J : Hall}

lemma Port.Over.paste {x : Port W σ} {y : Port H σ} {z : Port J σ}
    {a : Pass J H} {b : Pass H W}
    (u : y.Over b x) (v : z.Over a y) : z.Over (b.comp a) x := by
  refine ⟨v.1.trans u.1, v.2.1.trans u.2.1, fun t ht => ?_⟩
  refine (congrArg b.lift (v.2.2 t ht)).trans (u.2.2 t ?_)
  rw [Port.disk, ← v.1, ← v.2.1]
  exact ht

noncomputable def Widen.paste (w : Widen H W) (v : Widen J H) : Widen J W :=
  ⟨w.toPass.comp v.toPass, w.pointed.comp v.pointed, etale_comp w.etale v.etale⟩

noncomputable def Widen.trivial (W : Hall) : Widen W W :=
  ⟨.id W, rfl, .of_bijective Function.bijective_id⟩

namespace Pair

section

variable {w : Widen H W} {v : Widen J H}
variable {p : Pair W σ} {q : Pair H σ} {r : Pair J σ}

lemma Above.paste {a : Pass r.Z q.Z} {b : Pass q.Z p.Z}
    (h : q.Above w p b) (k : r.Above v q a) :
    r.Above (w.paste v) p (b.comp a) := by
  refine ⟨h.corner.paste k.corner w.etale v.etale, ?_, h.fine.paste k.fine, h.coarse.paste k.coarse,
    fun t => (congrArg b.lift (k.path t)).trans (h.path t)⟩
  change w.toPass.comp (v.toPass.comp r.pass) = _
  rw [k.compat, ← Pass.comp_assoc, h.compat, Pass.comp_assoc]

lemma LiftOf.paste (h : q.LiftOf w p) (k : r.LiftOf v q) : r.LiftOf (w.paste v) p := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, k⟩ := k
  exact ⟨_, h.paste k⟩

end

lemma Above.trivial (p : Pair W σ) : p.Above (.trivial W) p (.id _) :=
  ⟨.trivial _, rfl, ⟨rfl,rfl,fun _ _ => rfl⟩, ⟨rfl,rfl,fun _ _ => rfl⟩, fun _ => rfl⟩

lemma LiftOf.trivial (p : Pair W σ) : p.LiftOf (.trivial W) p :=
  ⟨_, .trivial p⟩

end Pair

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
