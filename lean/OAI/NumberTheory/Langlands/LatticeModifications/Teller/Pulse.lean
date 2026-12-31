module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Shard
public import OAI.NumberTheory.Langlands.LatticeModifications.Backbeat
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Quay
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-!
# Periodic subquotients
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Teller

open scoped Ac

section

variable {C : Ac} [Abel C] {X Y X' Y' : C}

def Heartbeat (q : Sq X Y) (t : Mor X X) :=
  t.push q.hi = q.lo ∧ ∀ {x y}, q.has x y → t x = 0 → y = 0

variable {q : Sq X Y} {q' : Sq X' Y'} {t : Mor X X} {t' : Mor X' X'}
    {F : Mor X X'} {G : Mor X' X}
    {f : Mor Y Y'} {g : Mor Y' Y}

private def Cross (f : Mor Y Y') (g : Mor Y' Y) :=
  g.ker ≤ f.range ∧ g.range ≤ f.ker

private lemma pulsed
    (h : Heartbeat q t) (h' : Heartbeat q' t')
    (u : F ≫ₐ t' = t ≫ₐ F) (u' : G ≫ₐ F = t')
    (a : q.Square q' F f) (b : q'.Square q G g) :
    Cross f g := by
  constructor
  · intro y' e
    obtain ⟨x',r⟩ := q'.exists_has y'
    have e : g y' = 0 := e
    have : G x' ∈ q.lo := q.mem_lo.mpr (e ▸ b r)
    rw [← h.1] at this
    obtain ⟨x,hx,hx'⟩ := Mor.mem_push.mp this
    obtain ⟨y,s⟩ := q.mem_hi.mp hx
    refine ⟨y,sub_eq_zero.mp (h'.2 (q'.has_sub (a s) r) ?_)⟩
    rw [Mor.map_sub, ← Mor.seq_apply, u, Mor.seq_apply, hx', ← Mor.seq_apply, u', sub_self]
  · rintro _ ⟨y',rfl⟩
    obtain ⟨x',r⟩ := q'.exists_has y'
    change f (g y') = 0
    subst t'
    exact q'.uniq (a (b r)) (q'.mem_lo.mp (by
      rw [← h'.1]; exact Mor.mem_push.mpr ⟨x',q'.mem_hi.mpr ⟨y',r⟩,Mor.seq_apply ..⟩))

private lemma crossed {D : Ac} [Abel D] {L : AF C D}
    (h : L.SaturatedEmbedding) (k : Cross (L.map f) (L.map g)) : Cross f g := by
  unfold Cross at *
  rwa [← h.faithful.sub_le_sub, ← h.faithful.sub_le_sub (S := g.range),
    h.exact.sub_range, h.exact.sub_range, h.exact.sub_ker, h.exact.sub_ker]

private lemma Cross.both [Measured C] (k : Cross f g) (r : Y = Y' ∨ Cross g f) :
    ExactA f g ∧ ExactA g f := by
  rw [ExactA.iff_range,ExactA.iff_range]
  rcases r with rfl | e
  · have e := (len C).ker_add_rk g
    rw [← (len C).ker_add_rk f, add_comm ((len C).sb f.ker)] at e
    have eqs {a b c d : ℝ} (e : a+b=c+d) (u : a ≤ c) (v : b ≤ d) : a=c ∧ b=d :=
      ⟨u.eq_or_lt.resolve_right fun h => (add_lt_add_of_lt_of_le h v).ne e,
       v.eq_or_lt.resolve_right fun h => (add_lt_add_of_le_of_lt u h).ne e⟩
    obtain ⟨a,b⟩ := eqs e ((len C).sb_mono k.1) ((len C).sb_mono k.2)
    exact ⟨((len_faithful C).sb_eq k.1 a).symm, (len_faithful C).sb_eq k.2 b⟩
  · exact ⟨le_antisymm e.2 k.1,le_antisymm k.2 e.1⟩

end

namespace Deposit

open PIT _root_.CategoryTheory DG Wall Supply Emission
open scoped Ac

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {y : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {W : y.Wide}
    {Q : Counter S F}
    (D : Deposit (m.station U F) (y.wide W m) Q)
    {b : y.Buttons} {j : ℕ → ℕ}

def Lively : Prop :=
  ∀ {p}, Valuable D.layer.st D.layer.head p →
    ∀ e : D.office.Rules D.layer.st p,
      Heartbeat e.good.sq ((air D.layer.st D.office.lamp).depth _)

namespace Fits

variable [CastLaw] [DepositLaw] {D}
    (h : D.Fits b j) (t : D.Lively)
include h t

omit [CastLaw] in
private lemma read
    {p q} (x : Valuable D.layer.st D.layer.head p)
    (z : Valuable D.layer.st D.layer.head q)
    {f g} (r : D.office.Spin D.layer.st g f)
    (s : p = q ∨ D.office.Spin D.layer.st f g)
    (a : (D.office.lease D.layer.st).pass false p q f)
    (c : (D.office.lease D.layer.st).pass false q p g) :
    ExactA (D.paint.bill.reader.map p q f) (D.paint.bill.reader.map q p g) ∧
    ExactA (D.paint.bill.reader.map q p g) (D.paint.bill.reader.map p q f) := by
  have R := h.served.sent.laws.rules x
  have S := h.served.sent.laws.rules z
  have i := R.square S a
  have j := S.square R c
  apply Cross.both
  · exact crossed (light_sat ..)
      (pulsed (t x R) (t z S) (Fog.natural ..) r i j)
  rcases s with rfl | s
  · exact Or.inl rfl
  · exact Or.inr (crossed (light_sat ..)
      (pulsed (t z S) (t x R) (Fog.natural ..) s j i))

private lemma paidBackbeat : D.paint.bill.Backbeat (y.wide W m) := by
  intro v w f g p x z r s₀
  have H := h.served
  have s := H.on_.stocked.cast
  have a := s.pass H.sent.laws.valid.toAdmits f p x z
  have c := s.pass H.sent.laws.valid.toAdmits g p z x
  have X := H.valuable x
  have Z := H.valuable z
  exact read h t X Z r (s₀.imp_left (by rintro rfl; rfl)) a c

theorem lively_backbeat [LoginLaw] [DayLaw] : D.Backbeat := by
  refine ⟨paidBackbeat h t, ?_⟩
  obtain ⟨_,age⟩ := h.age
  have A := age.polished.toStocked
  obtain ⟨L⟩ := (LoginLaw.logins ..).dawn h.served.dawn
  let G := (y.viewer m).gate (m.station U F) F.plainHead
  let W' := D.office.gate (m.station U F) Q.ledger.heading
  intro v w f g p x z r s₀
  have X := A.lit x
  have Z := A.lit z
  have viz {q} (l : Lit (m.station U F) F.plainHead q) :
      Visit (R := (y.machine m).R) G W' 0 q (q.relabel 0) :=
    let x := l.valuable le_rfl A.basic.heading
    ⟨x, ⟨x.swarm,(h.welcome L).live _ _ x.live⟩,rfl⟩
  have i := viz X
  have j := viz Z
  let B := (y.stage U).bill F m
  have self {q q'} (l : Lit (m.station U F) F.plainHead q)
      (l' : Lit (m.station U F) F.plainHead q') (u : MX (y.machine m) q.box q'.box) :
      MX.TwinAt (R := (y.machine m).R) (m.station U F) u u :=
    ⟨rfl,rfl,l.1.choose_spec.toClear.holds,l'.1.choose_spec.toClear.holds,
      Filter.Eventually.of_forall fun _ _ _ _ => Car.Twin.refl _⟩
  have a := L.sync i j (self X Z (B.edgeMX f p)) trivial
  have c := L.sync j i (self Z X (B.edgeMX g p)) trivial
  obtain ⟨e,k⟩ := read h t i.right j.right r (s₀.imp_left (by rintro rfl; rfl)) a.1 c.1
  constructor
  · exact L.scales.faithful_one.of_map_exact
      (e.of_iso (L.iso i) (L.iso j) (L.iso i) a.2 c.2)
  · exact L.scales.faithful_one.of_map_exact
      (k.of_iso (L.iso j) (L.iso i) (L.iso j) c.2 a.2)

end Fits
end Deposit
end Teller
end OAI.NumberTheory.Langlands.LatticeModifications
