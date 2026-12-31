module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Height
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Beta

/-!
# Laws for elliptic heights for metered readings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reading

open Filter Topology

variable {k L B C : Type} [Field k] [Ring L] [Algebra k L]
  [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]
  {m : Meter k L} {r : Reading k L B}

open CategoryTheory Forms

variable [Points k] [Points.HeightAPI k] [m.Regular] [m.Carries m.height]

namespace OK

variable (hr : r.OK m)
include hr

lemma q_price {p D} (h : Phi.Lift p D) :
    r.q m p = r.price m D := by
  rw [q, RatPSD.comp_apply, Trop.Price.q_lift _ hr.manyUnits (h.map r.toLocal)]
  exact hr.price_inc D

lemma q_lift {p D} (h : Phi.Lift p D) :
    r.q m p = r.beta m.height D :=
  (hr.q_price h).trans (hr.price_eq _)

lemma q_eq_price (h : Trop.ManyUnits k B) :
    r.q m = (r.price m).q (R := CommAlgCat.of k B) := by
  ext p
  obtain ⟨D, hD⟩ := Phi.exists_lift h.isFlatRing p
  rw [hr.q_price hD, Trop.Price.q_lift _ h hD]

lemma q_comp (f : C →ₐ[k] B) (p) :
    (r.comp f).q m p = r.q m (Phi.map (CommAlgCat.ofHom f) p) := by
  let F : (r.comp f).localAlg ⟶ r.localAlg := CommAlgCat.ofHom (r.mapLocal f)
  have e : (r.comp f).toLocal ≫ F = CommAlgCat.ofHom f ≫ r.toLocal := by
    ext x; exact mapLocal_inc f x
  have eq : (r.comp f).localize.price m = (r.localize.price m).comap F.hom := by
    ext
    rw [← localize_comp_mapLocal, hr.localize.price_comp]
    rfl
  rw [q, q, RatPSD.comp_apply, RatPSD.comp_apply, eq,
    Trop.Price.q_comap _ (hr.comp f).manyUnits hr.manyUnits F, ← Phi.map_comp, e, Phi.map_comp]

lemma q_inc (p) :
    r.localize.q m (Phi.map r.toLocal p) = r.q m p :=
  (hr.localize.q_comp r.inc p).symm.trans (by rw [localize_comp])

lemma q_extend (M : Submonoid B) (hM : M ≤ r.denom) (p) :
    (r.lift hM).q m (Phi.map
      (CommAlgCat.ofHom (Algebra.algHom k B (Localization M))) p) = r.q m p := by
  rw [← (hr.lift hM).q_comp, lift_comp]

end OK

lemma OK.q_hom {R S : CommAlgCat.{0} k} {r : Reading k L R}
    (hr : r.OK m) (f : S ⟶ R) (p : Phi S) :
    (r.comp f.hom).q m p = r.q m (Phi.map f p) :=
  hr.q_comp _ _

variable {L' : Type} [Ring L'] [Algebra k L']
  {m' : Meter k L'} {r' : Reading k L' B}
  [m'.Regular] [m'.Carries m'.height]

lemma Scales.q {c : ℝ} (hr : r.OK m) (hr' : r'.OK m')
    (h : r.Scales m.height r' m'.height c) (p) :
    r.q m p = c * r'.q m' p := by
  let M := r.denom ⊓ r'.denom
  rw [← hr.q_extend M inf_le_left, ← hr'.q_extend M inf_le_right]
  obtain ⟨D, hD⟩ := Phi.exists_lift (hr.manyUnits_joint hr').isFlatRing
    (Phi.map (CommAlgCat.ofHom (Algebra.algHom k B (Localization M))) p)
  rw [(hr.lift inf_le_left).q_lift hD, (hr'.lift inf_le_right).q_lift hD]
  exact h _

end OAI.NumberTheory.Langlands.FundamentalCurve.Reading
