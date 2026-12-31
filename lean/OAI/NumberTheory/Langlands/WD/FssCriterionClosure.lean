module

public import OAI.NumberTheory.Langlands.WD.FssCriterion
import OAI.NumberTheory.Langlands.WD.SplitOps
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.Jordan.NullityOp
import OAI.NumberTheory.Langlands.Jordan.Spectrum

/-!
# Proof and closure: adjoint criterion

Projection argument as P7. We observe that the center of the
endomorphisms of any Frobenius-semisimple WD pair has no nilpotent:
commutation with projections reduces to a single length; there the
levels cannot mix either (commute with the string extension of a
central Frobenius power on the primitive space).
Then the criterion applied to the adjoint shows the unipotent part
of the element in question is in this center, hence trivial.
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

namespace FssProof

open WeilDegree Module Module.End Function

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]
  {A B : WD k W}

/-- No nilpotents in the center of End(A). -/
def ReducedCenter (A : WD k W) : Prop :=
  ∀ f : A.Hom A, (∀ g : A.Hom A, Function.Commute f g) →
    IsNilpotent (f.toLinearMap : End k A) → ∀ x, f x = 0

omit [CharZero k] in
theorem nilpotent_pull {V Z : Type}
    [AddCommGroup V] [AddCommGroup Z] [Module k V] [Module k Z]
    {F : End k V} {G : End k Z} (i : V →ₗ[k] Z) (hi : Injective i)
    (h : Semiconj i F G) (hn : IsNilpotent G) : IsNilpotent F := by
  obtain ⟨n, hn⟩ := hn
  refine ⟨n, LinearMap.ext fun x => hi ?_⟩
  rw [LinearMap.zero_apply, map_zero, pow_apply, h.iterate_right, ← pow_apply, hn]
  rfl

theorem kill_retract (h : ReducedCenter A)
    (f : B.Hom B) (hc : ∀ g : B.Hom B, Function.Commute f g)
    (hn : IsNilpotent (f.toLinearMap : End k B))
    (i : A.Hom B) (p : B.Hom A) (hp : LeftInverse p i) (x : A) :
    f (i x) = 0 := by
  let g := p.comp (f.comp i)
  have hs : Semiconj i g f := by
    intro y
    change (i.comp p) (f (i y)) = _
    rw [← hc (i.comp p)]
    change f (i (p (i y))) = _
    rw [hp]
  have hg (z : A.Hom A) : Function.Commute g z := by
    intro y
    have he := hc (i.comp (z.comp p)) (i y)
    change f (i (z (p (i y)))) = i (z (g y)) at he
    rw [hp, ← hs] at he
    exact hp.injective he
  rw [← hs, h g hg (nilpotent_pull i.toLinearMap hp.injective hs hn), map_zero]

theorem reduced_iso (e : B.Iso A) (h : ReducedCenter A) : ReducedCenter B := by
  obtain ⟨e⟩ := e
  intro f hc hn x
  obtain ⟨x, rfl⟩ := e.symm.surjective x
  exact kill_retract h f hc hn e.symm.toHom e.toHom e.apply_symm_apply x

theorem reduced_pi {ι : Type} [Finite ι] (Z : ι → WD k W)
    (h : ∀ i, ReducedCenter (Z i)) : ReducedCenter (pi Z) := by
  classical
  let := Fintype.ofFinite ι
  intro f hc hn x
  rw [← sum_single x, map_sum]
  refine Finset.sum_eq_zero fun i _ =>
    kill_retract (h i) f hc hn (single Z i) (proj Z i) ?_ _
  exact single_apply_same Z i

omit [CharZero k] [TopologicalSpace W] [WeilDegree W] in
theorem reduced_weil {X : FRep k W} (h : X.Semisimple) (f : X.Hom X)
    (hc : ∀ g : X.Hom X, Function.Commute f g)
    (hn : IsNilpotent (f.toLinearMap : End k X)) (x : X) : f x = 0 := by
  let i := X.subtype f.ker
  obtain ⟨p, hp⟩ := h.exists_leftInverse i (X.subtype_injective _)
  have step (y : X) (hy : f (f y) = 0) : f y = 0 := by
    have hi : i (p (f y)) = f y :=
      congrArg i (hp ⟨f y, hy⟩)
    have hz : f (i (p y)) = 0 := (p y).property
    exact hi.symm.trans ((hc (i.comp p) y).symm.trans hz)
  obtain ⟨n, hn⟩ := hn
  have hx : f^[n] x = 0 := by
    change (f.toLinearMap : End k X)^[n] x = 0
    rw [← pow_apply, hn]
    rfl
  clear hn
  induction n generalizing x with
  | zero => rw [show x = 0 from hx, map_zero]
  | succ n ih => exact step x (ih _ hx)

/-- Central maps don't mix levels here: they commute with r(g) on the
string, but also with the extension from the head of the central power. -/
theorem central_gen {X : FRep k W} (hx : X.OpenKer) (m : ℕ)
    (f : (string X hx m).Hom (string X hx m))
    (hc : ∀ g : (string X hx m).Hom (string X hx m), Function.Commute f g)
    (x : X) (i : Fin (m+1)) (hi : i.val ≠ 0) :
    f (gen X hx m 0 x) i = 0 := by
  obtain ⟨n, hn, he⟩ := hx.exists_central_power
  let g := frob W ^ n
  let r : X.Hom X := ⟨X.ρ g, fun y => by dsimp [g]; rw [map_pow]; exact (he _ y).eq⟩
  have h₁ : f (gen X hx m 0 (X.ρ g x)) i = X.ρ g (f (gen X hx m 0 x) i) := by
    change f (gen X hx m 0 (r x)) i = _
    rw [← stringMap_gen hx hx m r, hc (stringMap hx hx m r), stringMap_apply]
    rfl
  have h₂ : f (gen X hx m 0 (X.ρ g x)) i =
      ((q W : k) ^ deg g) ^ i.val • X.ρ g (f (gen X hx m 0 x) i) := by
    have hz := f.r.isIntertwining _ _ g (gen X hx m 0 x)
    rw [ρ_gen, pow_zero, one_smul] at hz
    exact (congrFun hz i).trans (ρ_string ..)
  have hne : ((q W : k) ^ deg g) ^ i.val ≠ 1 := by
    simp only [g, deg_pow, deg_frob, mul_one, zpow_natCast]
    exact_mod_cast (one_lt_pow₀ (one_lt_pow₀ (one_lt_q (W := W)) hn.ne') hi).ne'
  have hz : X.ρ g (f (gen X hx m 0 x) i) = 0 := by
    apply (smul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr hne)
    rw [sub_smul, one_smul, ← h₂, h₁, sub_self]
  rw [← Representation.inv_self_apply X.ρ g (f (gen X hx m 0 x) i), hz, map_zero]

theorem reduced_string {X : FRep k W} (hx : X.OpenKer) (m : ℕ)
    (h : X.Semisimple) : ReducedCenter (string X hx m) := by
  intro f hc hn
  let i := head X hx m
  have hi : Injective i := gen_injective _ _ _ (Nat.zero_le m)
  let z := (projHead X hx m).comp (f.r.comp i)
  have hs : Semiconj i z f := by
    intro x
    funext j
    change gen X hx m 0 (f (i x) 0) j = _
    rw [gen_apply]
    split
    · have : j = 0 := Fin.ext (by assumption)
      rw [this]
    · exact (central_gen hx m f hc _ _ ‹_›).symm
  have hz (g : X.Hom X) : Function.Commute z g := by
    intro x
    have hg (y : X) : i (g y) = stringMap hx hx m g (i y) := (stringMap_gen ..).symm
    apply hi
    rw [hs, hg, hg, hc (stringMap hx hx m g), hs]
  have he := reduced_weil h z hz (nilpotent_pull i.toLinearMap hi hs hn)
  have hf : f = 0 := Hom.ext_string fun x => by
    change f (i x) = 0
    rw [← hs, he, map_zero]
  rw [hf]
  intro; rfl

theorem reduced (h : A.Fss) : ReducedCenter A := by
  refine reduced_iso (h.split.iso_model A.N_pow_dim) ?_
  unfold model
  exact reduced_pi _ fun _ => reduced_string _ _ (h.top _)

variable (D : WD k W)

theorem fixed (g : W) (h : Jordan.SemisimpleAt (A.ker.ρ g) 1)
    (x : A) (hx : A.N x = 0) (hs : Jordan.ss (A.r.ρ g) x = x) :
    A.r.ρ g x = x := by
  let y : A.ker := ⟨x, hx⟩
  let i : A.ker →ₗ[k] A := (A.r.subtype _).toLinearMap
  have hi : Injective i := Subtype.val_injective
  have he : Semiconj i (A.ker.ρ g) (A.r.ρ g) := fun _ => rfl
  have hy : y ∈ eigenspace (Jordan.ss (A.ker.ρ g)) 1 := by
    rw [mem_eigenspace_iff, one_smul]
    apply hi
    rw [Jordan.semiconj_ss i he]
    exact hs
  unfold Jordan.SemisimpleAt at h
  rw [Jordan.eigenspace_ss, h, mem_eigenspace_iff, one_smul] at hy
  exact congrArg i hy

theorem fixed' (e : A.fss = B) (g : W) (h : Jordan.SemisimpleAt (A.ker.ρ g) 1)
    {x : A} {y : B} (he : HEq x y) (hy : B.N y = 0) (hs : B.r.ρ g y = y) :
    A.r.ρ g x = x := by
  subst B
  have ex : x = y := eq_of_heq he
  subst x
  rw [ρ_fss] at hs
  exact fixed g h y hy hs

theorem fixed_iff (g : W) (f : End k D) :
    (D.linHom D).r.ρ g f = f ↔ Function.Commute f (D.r.ρ g) := by
  change (D.r.ρ g ∘ₗ f ∘ₗ D.r.ρ g⁻¹) = f ↔ _
  constructor
  · intro h x
    have he := LinearMap.congr_fun h (D.r.ρ g x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Representation.inv_self_apply] at he
    exact he.symm
  · intro h
    ext x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← h, Representation.self_inv_apply]

theorem N_zero (f : D.Hom D) : (D.linHom D).N f.toLinearMap = 0 := by
  change D.N ∘ₗ f.toLinearMap - f.toLinearMap ∘ₗ D.N = 0
  exact sub_eq_zero.mpr (LinearMap.ext fun x => (f.map_N x).symm)

variable {g : W}
  (h : Jordan.SemisimpleAt ((D.linHom D).ker.ρ g) 1)

include h in
theorem commute (f : D.fss.Hom D.fss) : Function.Commute f (D.r.ρ g) := by
  apply (fixed_iff D g f.toLinearMap).mp
  refine fixed' (D.fss_linHom D) g h ?_ (N_zero D.fss f)
    ((fixed_iff ..).mpr (f.r.isIntertwining _ _ g))
  exact HEq.refl (α := End k D) f.toLinearMap

theorem ReducedCenter.unipotent (hr : ReducedCenter A) (u : A.Hom A)
    (hc : ∀ f : A.Hom A, Function.Commute f u)
    (hn : IsNilpotent (u.toLinearMap - (1 : End k A))) :
    ∀ x, u x = x := by
  have he := hr (u - Hom.id A) (by
    intro f x
    change u (f x) - f x = f (u x - x)
    rw [map_sub, hc]) hn
  exact fun x => sub_eq_zero.mp (he x)

include h in
theorem semisimple : IsSemisimple (D.r.ρ g) := by
  let e := D.unipotent ^ deg g
  let u := e.toHom.fss
  have hc (f : D.fss.Hom D.fss) : Function.Commute f u := by
    have h₁ : Semiconj (show End k D from f.toLinearMap)
        (D.r.ρu g).val (D.r.ρu g).val := commute D h f
    have h₂ := Jordan.semiconj_U _ h₁
    rw [U_ρu] at h₂
    exact h₂
  have hn := Jordan.unipotent_U (D.r.ρu g)
  rw [U_ρu] at hn
  have he := (reduced D.fss_fss).unipotent u hc hn
  apply (Jordan.U_eq_one (A := D.r.ρu g)).mp
  rw [U_ρu]
  exact Units.ext (LinearMap.ext he)

omit [TopologicalSpace W] [WeilDegree W] [CharZero k] in
theorem congr {X Y : FRep k W} (h : X.Iso Y) :
    Jordan.SemisimpleAt (X.ρ g) 1 ↔ Jordan.SemisimpleAt (Y.ρ g) 1 := by
  obtain ⟨e⟩ := h
  exact Jordan.semisimpleAt_congr e.toLinearEquiv
    (e.toIntertwiningMap.isIntertwining _ _ _) _

omit [TopologicalSpace W] [WeilDegree W] [CharZero k] in
theorem dual (X : FRep k W) :
    Jordan.SemisimpleAt (X.dual.ρ g) 1 ↔ Jordan.SemisimpleAt (X.ρ g) 1 := by
  change Jordan.SemisimpleAt (X.ρ g⁻¹).dualMap 1 ↔ _
  rw [Jordan.semisimpleAt_dual,
    Jordan.semisimpleAt_inv (X.ρ g⁻¹) (X.ρ g) (by rw [← map_mul]; simp)
      (by rw [← map_mul]; simp), inv_one]

theorem ker (hg : deg g ≠ 0) :
    D.Fss ↔ Jordan.SemisimpleAt ((D.tensor D.dual).ker.ρ g) 1 := by
  rw [congr (((tensor_comm D D.dual).trans (dual_tensor_hom ..)).ker)]
  constructor
  · intro hf
    have ho := (D.linHom D).openKer_ker
    exact Jordan.semisimpleAt_of_semisimple ((ho.semisimple_ρ_iff g).mpr
      (.inr (ho.semisimple_iff.mp (hf.linHom hf).ker))) _
  · exact fun hs => (D.fss_iff hg).mpr (semisimple D hs)

theorem coinv (hg : deg g ≠ 0) :
    D.Fss ↔ Jordan.SemisimpleAt ((D.tensor D.dual).coinv.ρ g) 1 := by
  have e : (D.tensor D.dual).dual.Iso (D.tensor D.dual) :=
    (dual_tensor ..).trans (((Iso.refl _).tensor D.dual_dual).trans (tensor_comm ..))
  rw [← dual (D.tensor D.dual).coinv, ← congr (ker_dual _), congr e.ker, ← ker D hg]

end FssProof

public theorem fssCriterion : FssCriterion where
  fss_iff_ad_coinv := FssProof.coinv
  fss_iff_ad_ker := FssProof.ker

end OAI.NumberTheory.Langlands.WD
