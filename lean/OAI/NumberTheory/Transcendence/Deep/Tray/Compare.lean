module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Fil
public import OAI.NumberTheory.Transcendence.Deep.Tray.Chart

/-!
# Tray comparison theorem

Any morphism between charts induces an isomorphism on filtered
cohomology, independent of the choice of morphism. Applied to a tray
as a base, this immediately proves the filtered quasi-isomorphism with
its plus construction. Evaluation at any chart is therefore a filtered
quasi-isomorphism.

Here we reduce this comparison to constructing path objects for trays
at a given safe length. This last property is a separate assembly node
`Tray.Poincare`.
-/

public section
namespace OAI.NumberTheory.Transcendence.Tray

open Function
universe u v

/-- A pair of endpoints inducing the same map on filtered cohomology,
both retracting a fixed base. -/
structure Span (S : Tray.{u}) (L : ℕ∞) where
  obj : Tray.{u}
  level : obj.At L
  base : S.Hom obj
  p : Bool → obj.Hom S
  retract (b) : (p b).comp base = .id S
  same_H (i n) : ((p false).fil i).H n = ((p true).fil i).H n

@[expose] def Span.Reaches {S : Tray} {L} (P : Span S L) (x : S.J) : Prop :=
  ∃ y, (P.p false).j y = 0 ∧ (P.p true).j y = x

/-- Existence of a path span reaching all of J. -/
class Poincare : Prop where
  path {S : Tray.{u}} {L} (ha : S.At L) (hs : S.Safe L) :
    ∃ P : Span S L, ∀ x, P.Reaches x

variable {B : Tray} {Q : PLRing} {f : B.res.Hom Q} {L : ℕ∞}

lemma Span.p_base_j {S : Tray} (P : Span S L) (b x) :
    (P.p b).j (P.base.j x) = x :=
  Hom.congr_j (P.retract b) x

lemma Span.surjective {S : Tray} (P : Span S L) (h : ∀ x, P.Reaches x) :
    Surjective (fun y b => (P.p b).j y) := by
  intro g
  obtain ⟨y, h₀, h₁⟩ := h (g true - g false)
  refine ⟨y + P.base.j (g false), funext fun b => ?_⟩
  cases b <;> simp [p_base_j, h₀, h₁]

lemma Hom.comp_fil {T S A : Tray} (ψ : S.Hom A) (φ : T.Hom S) (i) :
    (ψ.comp φ).fil i = (ψ.fil i).comp (φ.fil i) := rfl

namespace UBase.Chart

section
variable {T : Tray.{v}} {S : Tray.{u}} {d : UBase f T}

/-- Maps out of a chart are unique on filtration cohomology. -/
lemma same_H [Poincare.{u}] (h : Chart.{u} d L)
    (ha : S.At L) (hs : S.Safe L)
    {φ ψ : T.Hom S} (e : d.map φ = d.map ψ) (i n) :
    (φ.fil i).H n = (ψ.fil i).H n := by
  obtain ⟨P, hP⟩ := Poincare.path ha hs
  let g (b : Bool) := cond b ψ φ
  have hg (b) : d.map (g b) = ((d.map φ).map P.base).map (P.p b) := by
    rw [← map_comp, P.retract, map_id]
    cases b
    · rfl
    · exact e.symm
  obtain ⟨k, -, hk⟩ := h P.level _ (V := fun _ => S) (fun _ => ha) P.p
    (P.surjective hP) g hg
  change ((g false).fil i).H n = ((g true).fil i).H n
  rw [← hk, ← hk, Hom.comp_fil, Hom.comp_fil, Cx.Hom.comp_H, Cx.Hom.comp_H, P.same_H]

lemma same_cx_H [Poincare.{u}] (h : Chart.{u} d L)
    (ha : S.At L) (hs : S.Safe L)
    {φ ψ : T.Hom S} (e : d.map φ = d.map ψ) (n) :
    φ.cx.H n = ψ.cx.H n := by
  have k (g : T.Hom S) :
      (g.cx.H n).comp ((T.fil 0).ι.H n) = ((S.fil 0).ι.H n).comp ((g.fil 0).H n) := by
    rw [← Cx.Hom.comp_H, ← Cx.Hom.comp_H]
    rfl
  have g := k φ
  rw [h.same_H ha hs e, ← k] at g
  ext y
  obtain ⟨x, rfl⟩ := (T.fil_zero_qiso n).surjective y
  exact DFunLike.congr_fun g x

lemma same_gr_H [Poincare.{u}] (h : Chart.{u} d L)
    (ha : S.At L) (hs : S.Safe L)
    {φ ψ : T.Hom S} (e : d.map φ = d.map ψ) (i n) :
    (φ.gr i).H n = (ψ.gr i).H n := by
  let K : ℕ∞ := i.succ
  have ha' : (S.trunc K).At (min L K) := by
    rcases le_total L K with le|le
    · rw [min_eq_left le]
      exact (toTrunc_isIso (ha.mono le)).at_iff.mp ha
    · rw [min_eq_right le]
      exact S.trunc_level K
  exact ((h.mono (min_le_left L K)).map_trunc (T.toTrunc_isTrunc K)
    (min_le_right ..)).same_H ha' ((S.toTrunc K).safe (hs.mono (min_le_left ..)))
    (φ := φ.truncMap le_rfl) (ψ := ψ.truncMap le_rfl)
    (by rw [← map_comp, Hom.truncMap_comp, ← map_comp, Hom.truncMap_comp, map_comp, e, map_comp])
    i n

lemma inverse_H [Poincare.{v}] (h : Chart.{v} d L)
    (ha : T.At L) (hs : T.Safe L)
    {φ : T.Hom S} {ψ : S.Hom T}
    (e : (d.map φ).map ψ = d) (i n) :
    LeftInverse ((ψ.fil i).H n) ((φ.fil i).H n) := by
  have k := h.same_H ha hs (φ := ψ.comp φ) (ψ := .id T) (by rw [map_comp, e, map_id]) i n
  rw [Hom.comp_fil, Cx.Hom.comp_H, show (Hom.id T).fil i = .id _ from rfl,
    Cx.Hom.id_H] at k
  exact DFunLike.congr_fun k

lemma self_fq [Poincare.{v}] (h : Chart.{v} d L)
    (ha : T.At L) (hs : T.Safe L)
    {φ : T.Hom T} (e : d.map φ = d) : φ.FQ := by
  intro i n
  rw [h.same_H ha hs (e.trans (map_id d).symm)]
  change Bijective ((Cx.Hom.id _).H n)
  rw [Cx.Hom.id_H]
  exact bijective_id

lemma compare_mixed [Poincare.{v}] [Poincare.{u}] {e : UBase f S}
    (h : Chart.{v} d L) (k : Chart.{u} e L) (k' : Chart.{v} e L)
    (ha : T.At L) (ka : S.At L) (hs : T.Safe L)
    {φ : T.Hom S} (he : d.map φ = e) : φ.FQ := by
  obtain ⟨ψ, hψ⟩ := k'.exists_map ha d
  intro i n
  exact ⟨(h.inverse_H ha hs ((congrArg (·.map ψ) he).trans hψ) i n).injective,
    RightInverse.surjective
      (k.inverse_H ka (φ.safe hs) ((congrArg (·.map φ) hψ).trans he) i n)⟩

end

/-- Any morphism between charts induces a filtered quasi-isomorphism,
at a safe level. -/
lemma compare [Poincare.{u}] {T S : Tray.{u}} {d : UBase f T} {e : UBase f S}
    (h : Chart.{u} d L) (k : Chart.{u} e L)
    (ha : T.At L) (ka : S.At L) (hs : T.Safe L)
    {φ : T.Hom S} (he : d.map φ = e) : φ.FQ :=
  h.compare_mixed k k ha ka hs he

end UBase.Chart

/-- Right leg of evaluation is a filtered quasi-isomorphism. -/
lemma plusBase_fq [Poincare.{u}] {T : Tray.{u}} (ha : T.At L) (hs : T.Safe L) :
    (T.plusBase L).FQ :=
  (UBase.chart_id T L).compare (U.chart L _) ha (T.plus_level _) hs
    (UBase.ext_id rfl)

universe w x y

section
variable {B : Tray.{w}} {Q : PLRing.{x,y}} {f : B.res.Hom Q}
variable {T : Tray.{u}} {d : UBase f T}
variable [Poincare.{max w x y}] [Poincare.{u}]

lemma U.compare (h : UBase.Chart.{u} d L) (h' : UBase.Chart.{max w x y} d L)
    (ha : T.At L) (hs : B.Safe L)
    {φ : (B.U L f).Hom T} (he : (under L f).map φ = d) : φ.FQ :=
  (chart L f).compare_mixed h h' (level L f) ha ((base L f).safe hs) he

lemma U.eval_fq_mixed (h : UBase.Chart.{u} d L) (h' : UBase.Chart.{max w x y} d L)
    (ha : T.At L) (hs : B.Safe L) : (eval L d).FQ := by
  obtain ⟨θ, hθ⟩ := plusBase_retract ha
  have ht : θ.FQ := by
    apply (plusBase_fq ha (d.base.safe hs)).cancel_right.mp
    change (θ.comp _).FQ
    rw [hθ]
    exact Frame.Hom.id_isoFrame.fq
  exact ht.cancel_left.mp (compare h h' ha hs (φ := θ.comp (eval L d))
    (by rw [UBase.map_comp, eval_under, ← UBase.map_comp, hθ, UBase.map_id]))

end

namespace U

variable {B : Tray.{w}} {Q : PLRing.{x,y}} {f : B.res.Hom Q}
variable {T : Tray.{max w x y}} {d : UBase f T}
variable [Poincare.{max w x y}]

/-- Evaluation at a chart is a filtered quasi-isomorphism. -/
lemma eval_fq (h : UBase.Chart.{max w x y} d L)
    (ha : T.At L) (hs : B.Safe L) : (eval L d).FQ :=
  eval_fq_mixed h h ha hs

lemma directEval_fq (h : UBase.Chart.{max w x y} d L)
    (ha : T.At L) (hs : B.Safe L) (hj : T.J = ⊥) :
    (directEval d ha hj).FQ :=
  compare h h ha hs (directEval_under d ha hj)

end U
end OAI.NumberTheory.Transcendence.Tray
