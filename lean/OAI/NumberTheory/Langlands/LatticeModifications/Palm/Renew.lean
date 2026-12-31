module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.CanPawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.Law
public import OAI.NumberTheory.Langlands.LatticeModifications.Royal

/-!
# Score by escalating fees
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palm

open Supply Emission PIT Wall Teller XP Lab

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
  {R : Roster} {S : Wall.Shape R}
  {G : Type*} {Q : G → Counter S F}
  {ι : Type}

namespace Pawn

variable (P : Pawn x U F m p) (i : ℕ)

theorem reg_hor (y : F → ℝ) :
    (P.path i).vec (duo y 0) = (P.Q i).hor y := by
  rw [← royal_vec, ← Route.comp_vec, P.rail, Counter.dir_old_vec]

theorem reg_yaw (e : (P.Q i).E) (v : e.val = P.v i) :
    (P.path i).vec (duo 0 (-1)) = (P.Q i).desk.v e := by
  suffices (P.path i).vec (qr (duo 0 1)) = -(P.Q i).desk.v e by
    rw [← neg_neg ((P.Q i).desk.v e), ← this, ← map_neg]
    simp
  rw [path, Route.ofRat_vec, rx_qr]
  change qr ((P.Q i).costs.pair (0, (1 : ℚ) • P.v i)) =
    -qr (- (P.Q i).costs.pair (0, e.val))
  rw [one_smul, map_neg, neg_neg, v]

end Pawn


variable [Serre.Available.{0}]
  (D : ∀ X, Deposit (m.station U F) (x.wide p m) (Q X))
  (mode : Seal.Mode) (wage : ((x.scene U F m).sec mode).C.Obj → ℂ)
  (reg : Regalia ι) (u : ι → F → ℝ) (maker : Prop) (r : ℚ) (k : ℝ)

/-- Display of the wage at a single depth. -/
def Renew (light : ℕ) (adm : ℕ+ → ∀ X, (Q X).E → Prop) (d : ℕ+) : Prop :=
  ∃ X, ∃ v w : (Q X).E, ∃ s : (Q X).desk.Script,
    adm d X v ∧
    v + w = (d:ℕ) • (Q X).costs.scalar ∧
    (D X).passbook.issue mode s = wage ∧
    (∃ t c, (Q X).dir.Cheap s t c ((Q X).hor F.cone.unit) ∧
      (tariff light).bill t c ≤ k) ∧
    (maker → (Q X).desk.Formula s [w]
      (reg.patch (fun i => (Q X).hor (u i)) ((Q X).desk.v v))) ∧
    (¬maker → (Q X).desk.Formula s [v]
      (r • reg.form (fun i => (Q X).hor (u i))))

theorem CanPawn.score [Law] {D mode wage reg u maker r k}
    {t : Narrow x} {a b n} {adm : ℕ+ → ∀ X, (Q X).E → Prop}
    (h : CanPawn (U := U) (m := m) (p := p) t a D b n adm)
    (issue : ∀ d, Renew (ι := ι) D mode wage reg u maker r k (F.light n) adm d)
    (z) :
    BP.Score mode (railPath F) (t.gadget U F a m z) (reg.spec u maker r) k wage := by
  classical
  choose X v w s adm' sum pay cost first second using issue
  obtain ⟨g,fits,win⟩ := h X v adm'
  let P := g.pawn t a D X v
  refine Law.score (exact := maker) (g := reg.code u maker r) fits ?_ z
  intro i
  let d := g.N i
  change Nonempty (P.Card i ..)
  refine ⟨⟨s d, pay d, ?_, v d, rfl, if maker then w d else v d, fun b => ite_eq_right b, ?_, ?_⟩⟩
  · rw [Counter.dir_old_vec]
    exact cost d
  · intro b
    rw [ite_eq_left b]
    refine ⟨(d:ℕ),?_,?_⟩
    · rw [Nat.cast_smul_eq_nsmul]
      exact sum d
    · push_cast
      exact win i
  · by_cases b : maker
    · rw [ite_eq_left b, Regalia.code, ite_eq_left b, Regalia.pushDir_patch, P.reg_yaw i (v d) rfl]
      simp only [Function.comp_def,P.reg_hor]
      exact first d b
    · rw [ite_eq_right b, Regalia.code, ite_eq_right b, map_rat_smul, Regalia.pushDir_form]
      simp only [Function.comp_def,P.reg_hor]
      exact second d b

end OAI.NumberTheory.Langlands.LatticeModifications.Palm
