module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Localization
public import OAI.NumberTheory.Transcendence.Deep.Tray.Compare

/-!
# Factoring U's map for a localization

Work at a fixed safe base and length. For a strict localization of
inputs P → Q, say inverting M ⊆ P, the induced map from U(P) to U(Q)
factors as

* strict (actual) localization of trays, at any submonoid lifting M;
* then a filtered quasi-isomorphism.

Indeed the localization with its natural structure over Q is still
a chart: its mapping problem reduces to the mapping problem over P by
the universal property of localization. We can then apply the general
comparison argument.
-/

public section

namespace OAI.NumberTheory.Transcendence

namespace PLRing.Hom

variable {P Q R : PLRing}

/-- Strict localization of pre-log rings. -/
structure IsStrictLoc (p : P.Hom Q) (M : Submonoid P.A) : Prop where
  localization : letI := p.ring.toAlgebra; IsLocalization M Q.A
  strict : p.log.IsStrict

namespace IsStrictLoc

variable {p : P.Hom Q} {M : Submonoid P.A} (hp : p.IsStrictLoc M)
include hp

lemma unit (s : M) : IsUnit (p.ring s) := by
  let := p.ring.toAlgebra
  have := hp.localization
  exact IsLocalization.map_units Q.A s

lemma exists_lift (hr : R.log.IsLog) (g : P.Hom R)
    (hu : ∀ s : M, IsUnit (g.ring s)) :
    ∃ k, comp k p = g := by
  let := p.ring.toAlgebra
  have := hp.localization
  exact ⟨_, desc_comp hp.strict hr g _ (IsLocalization.lift_comp hu)⟩

lemma cancel (hr : R.log.IsLog) {g k : Q.Hom R} (e : g.comp p = k.comp p) : g = k := by
  let := p.ring.toAlgebra
  have := hp.localization
  exact (strict_cancel hp.strict hr (IsLocalization.ringHom_ext M (congrArg ring e))).mp e

end IsStrictLoc
end PLRing.Hom

namespace Tray

universe u b v w v' w'

namespace UBase

variable {B A T D : Tray} {P Q : PLRing}
    {f : B.res.Hom P} {g : B.res.Hom Q}
    {p : P.Hom Q} (e : p.comp f = g)

/-- Restrict along p. -/
noncomputable abbrev restrictOver (d : UBase g A) (e : p.comp f = g) : UBase f A :=
  d.pull (.id B) p (by rw [e, Hom.id_res]; rfl)

lemma restrictOver_map (d : UBase g A) (φ : A.Hom T) :
    (d.map φ).restrictOver e = (d.restrictOver e).map φ := rfl

variable {M : Submonoid P.A} (hp : p.IsStrictLoc M)
include hp

lemma restrictOver_injective :
    Function.Injective (fun d : UBase g A => d.restrictOver e) := by
  intro d d' k
  have b := congrArg base k
  exact UBase.ext b (hp.cancel A.res_isLog (congrArg residue k))

variable {d : UBase f A} {S : Submonoid A.deg0}
  (hs : S.map A.red0 = M.map d.residue.ring)
include hs

lemma inverts_iff (φ : A.Hom T) :
    φ.Inverts S ↔ ∃ k : UBase g T, k.restrictOver e = d.map φ := by
  constructor
  · intro hu
    have hm (m : M) : IsUnit ((d.map φ).residue.ring m) := by
      obtain ⟨s, h, w⟩ : d.residue.ring m ∈ S.map A.red0 := by rw [hs]; exact ⟨_, m.property, rfl⟩
      change IsUnit (φ.res.ring (d.residue.ring m))
      rw [← w, φ.res_red_ring, T.isUnit_red_ring]
      exact hu ⟨s, h⟩
    obtain ⟨r, hr⟩ := hp.exists_lift T.res_isLog _ hm
    exact ⟨⟨(d.map φ).base, r, by
      rw [← e, ← PLRing.Hom.comp_assoc, hr, (d.map φ).comm]⟩, UBase.ext rfl hr⟩
  · rintro ⟨k, hk⟩ s
    obtain ⟨m, h, w⟩ : A.red0 s ∈ M.map d.residue.ring := by rw [← hs]; exact ⟨_, s.property, rfl⟩
    apply T.red_ring_isUnit
    rw [← φ.res_red_ring, ← w]
    change IsUnit ((d.map φ).residue.ring m)
    rw [← hk]
    exact (hp.unit ⟨m, h⟩).map k.residue.ring

variable {j : A.Hom D} (hj : j.IsLocTray S)
  {d' : UBase g D} (w : d'.restrictOver e = d.map j)
include hj w

lemma localized_exists_lift {φ : A.Hom T} {k : UBase g T}
    (h : d.map φ = k.restrictOver e) :
    ∃ a, Hom.comp a j = φ ∧ d'.map a = k := by
  obtain ⟨a, ha⟩ := hj.exists_lift φ ((inverts_iff e hp hs φ).mpr ⟨_, h.symm⟩)
  refine ⟨a, ha, restrictOver_injective e hp ?_⟩
  beta_reduce
  rw [restrictOver_map, w, ← map_comp, ha, h]

/-- A localized chart is still a chart for the localized input. -/
lemma Chart.localized {L} (hc : Chart.{u} d L) :
    Chart.{u} d' L := by
  intro T ha k ι V ka l hl q hq
  obtain ⟨φ, h, eq⟩ := hc ha (k.restrictOver e) ka l hl (fun i => (q i).comp j)
    (fun i => by rw [map_comp, ← w, ← restrictOver_map, hq, restrictOver_map])
  obtain ⟨a, ha', hak⟩ := localized_exists_lift e hp hs hj w h
  exact ⟨a, hak, fun i => hj.cancel (by rw [Hom.comp_assoc, ha', eq])⟩

end UBase

variable {B : Tray.{b}} {P : PLRing.{v, w}} {Q : PLRing.{v', w'}}
  {f : B.res.Hom P} {g : B.res.Hom Q} {p : P.Hom Q} {L : ℕ∞}
  [Poincare.{max b v w}] [Poincare.{max b v' w'}]

/-- Factorization theorem for a map of U (e.g., `U.map`). -/
lemma U.factor_loc (e : p.comp f = g) {M} (hp : p.IsStrictLoc M) (hb : B.Safe L)
    {S : Submonoid (B.U L f).deg0}
    (hs : S.map (B.U L f).red0 = M.map (residue L f).ring)
    {φ : (B.U L f).Hom (B.U L g)}
    (h : (under L f).map φ = (under L g).restrictOver e) :
    ∃ (D : Tray.{max b v w}) (j : (B.U L f).Hom D) (a : D.Hom (B.U L g)),
      j.IsLocTray S ∧ a.FQ ∧ a.comp j = φ := by
  have hu := (base L f).safe hb
  obtain ⟨D, j, hj⟩ := exists_isLocTray _ S hu (level L f)
  obtain ⟨d, w⟩ := (UBase.inverts_iff e hp (d := under L f) hs j).mp hj.inverts
  obtain ⟨a, ha, k⟩ := UBase.localized_exists_lift e hp hs hj w h
  refine ⟨D, j, a, hj, ?_, ha⟩
  exact ((chart L f).localized e hp hs hj w).compare_mixed
    (chart L g) (chart L g) (hj.at_level (level L f)) (level L g) (j.safe hu) k

end Tray
end OAI.NumberTheory.Transcendence
