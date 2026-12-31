module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FlowLabel
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffClassification
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Torsor

/-!
# Classification and universality on central-flow quotients
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

variable {H G : Type} [Group H] [Group G] [TopologicalSpace G]

namespace FlowLift

/-- Two transports agreeing upstairs differ, on shifts, by automorphisms upstairs. -/
def compare {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (S : Deck D H)
    (B : TransLaw D K) (V W : TransLaw S.quot K)
    (v : ∀ {X Y : D.Test} (f : X ⟶ Y) (x), V.trans (S.incl.map f) x = B.trans f x)
    (w : ∀ {X Y : D.Test} (f : X ⟶ Y) (x), W.trans (S.incl.map f) x = B.trans f x)
    (t : H) : B.Hom B where
  val X := W.trans (S.shift t X) * (V.trans (S.shift t X))⁻¹
  natural {X Y} f x := by
    have nv := congrArg (fun a => V.trans a x) (S.natural t f)
    have nw := congrArg (fun a => W.trans a x) (S.natural t f)
    simp only [TransLaw.trans_comp, locMap_map, v, w] at nv nw
    rw [ContinuousMap.mul_apply, ContinuousMap.inv_apply, ContinuousMap.mul_apply,
      ContinuousMap.inv_apply, ← mul_assoc _ (W.trans _ _), nw, mul_assoc, mul_assoc]
    congr 1

    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← nv, mul_inv_cancel_right]

/-- Classify explicit extensions of a transport across the flow quotient.
Every such extension adds just an action of discrete time. -/
theorem classify {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MetrizableSpace K]
    (S : Deck D H) {T : TransLaw D G} (u : Universal T) (φ : G →ₜ* K)
    (V : TransLaw S.quot G) (W : TransLaw S.quot K)
    (v : ∀ {X Y : D.Test} (f : X ⟶ Y) (x), V.trans (S.incl.map f) x = T.trans f x)
    (w : ∀ {X Y : D.Test} (f : X ⟶ Y) (x), W.trans (S.incl.map f) x = φ (T.trans f x)) :
    ∃ c : H →* K, (∀ t g, c t * φ g = φ g * c t) ∧
      ∀ {X Y : S.quot.Test} (a : X ⟶ Y) (x),
        W.trans a x = c (S.tag a)⁻¹ * φ (V.trans a x) := by
  choose c hc using fun t : H => (u.conjugator
    (compare S (T.push φ) (V.push φ) W (by intros; simp [v]) w t)).exists
  have shift t X x :
      W.trans (S.shift t X) x = c t * φ (V.trans (S.shift t X) x) :=
    (mul_inv_eq_iff_eq_mul).mp ((hc t).2 X x)
  have eqn {X Y : D.Test} (a : S.incl.obj X ⟶ S.incl.obj Y) (x) :
      W.trans a x = c (S.tag a) * φ (V.trans a x) := by
    obtain ⟨f,e⟩ := S.factor _ a rfl
    rw [e]
    simp [shift, v, w, mul_assoc]

  obtain ⟨A,⟨x⟩⟩ := u.hasTest
  have one : c (1 : H)⁻¹ = 1 := by
    simpa using (eqn (𝟙 (S.incl.obj A)) x).symm
  have mul s t : c (s*t)⁻¹ = c s⁻¹ * c t⁻¹ := by
    have e := eqn (S.shift s⁻¹ A ≫ S.shift t⁻¹ _) x
    rw [S.tag_comp, S.tag_shift, S.tag_shift, W.trans_comp, V.trans_comp, map_mul, shift,
      shift, mul_assoc, ← mul_assoc (φ _), ← (hc _).1, mul_assoc (c t⁻¹),
      ← mul_assoc, mul_right_cancel_iff] at e
    rw [mul_inv_rev]
    exact e.symm
  exact ⟨⟨⟨fun t => c t⁻¹, one⟩, mul⟩, fun t => (hc _).1, by
    intro X Y a x
    change _ = c (S.tag a)⁻¹⁻¹ * _
    rw [inv_inv]
    exact eqn (X := S.up X) (Y := S.up Y) a x⟩


def extendHom {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (φ : G →ₜ* K) (c : H →* K) (comm : ∀ t g, c t * φ g = φ g * c t) :
    G × Disc H →ₜ* K where
  toFun a := c (Disc.of.symm a.2) * φ a.1
  map_one' := by simp
  map_mul' a b := by
    rw [Prod.snd_mul, Prod.fst_mul, map_mul, map_mul, map_mul,
      mul_assoc, ← mul_assoc (c (Disc.of.symm b.2)), comm, mul_assoc, mul_assoc]
  continuous_toFun :=
    ((continuous_of_discreteTopology :
      Continuous (fun t : Disc H => c (Disc.of.symm t))).comp continuous_snd).mul
        (φ.continuous.comp continuous_fst)

/-- Universality of product transport on time quotient. -/
theorem universal [IsSite D]
    (S : Deck D H) {T : TransLaw D G} (u : Universal T)
    (V : TransLaw S.quot (G × Disc H))
    (v : ∀ {X Y : D.Test} (f : X ⟶ Y) (x), V.trans (S.incl.map f) x = (T.trans f x, 1))
    (snd : ∀ {X Y : S.quot.Test} (a : X ⟶ Y) (x),
      (V.trans a x).2 = Disc.of (S.tag a)⁻¹) : Universal V where
  fixed A s := by
    let σ : T.Section (A.pull (.inl G (Disc H))) := {
      val X := s.val (S.incl.obj X)
      natural f x := by
        have e := s.natural (S.incl.map f) x
        rw [v, locMap_map] at e
        exact e
    }
    obtain ⟨m, ⟨hm,hσ⟩,-⟩ := u.fixed _ σ
    have val (X) x : s.val X x = m := hσ (S.up X) x

    obtain ⟨X,⟨x⟩⟩ := u.hasTest
    refine ⟨m, ⟨?_,val⟩, fun n h =>
      (h.2 (S.incl.obj X) x).symm.trans (val _ _)⟩
    intro g
    let a := S.shift (Disc.of.symm g.2)⁻¹ X
    have eq : g = (g.1 * (V.trans a x).1⁻¹, 1) * V.trans a x :=
      Prod.ext (by simp) (by simp [snd,a])
    have e := s.natural a x
    rw [val, val] at e
    rw [eq, A.ap_mul, e]
    exact hm _
  versal P := by
    obtain ⟨φ,⟨p⟩⟩ := u.versal (P.pull S.incl)
    let q X : P.obj X := p.val (S.up X)
    obtain ⟨c, hc, h⟩ := classify S u φ (V.push (.fst _ _)) (P.law q)
      (by intros; rw [TransLaw.push_trans,v]; rfl)
      (fun {X Y} f x => by
        have e : P.res (S.incl.map f) (q _) = P.act (q _) ((T.push φ).trans f) :=
          p.natural f
        change P.coord _ (P.res (S.incl.map f) (q _)) x = _
        rw [e, P.coord_act]; rfl)
    refine ⟨extendHom φ c hc, ⟨⟨q, ?_⟩⟩⟩
    intro X Y a
    rw [eq_comm, P.act_eq_iff]
    ext x
    change c (Disc.of.symm (V.trans a x).2) * _ = (P.law q).trans _ _
    rw [snd, MulEquiv.symm_apply_apply, h]
    rfl


end FlowLift

namespace Pseudo.Label

theorem Universal.flowLabel {C : Type} [SmallCategory C] {P : Pseudo k C}
    {A : C → Type} [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalGroup (A i)] {L : P.Label A} [∀ i, IsSite (P.obj i)]
    (u : L.Universal) (t : Flow C H) (s : L.Stable t) :
    (L.flowLabel t s).Universal :=
  fun i => FlowLift.universal (P.deck (t.time i)) (u i) _
    (L.flowLabel_incl t s) (L.flowLabel_snd t s)

end Pseudo.Label
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
