module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wallet
public import OAI.NumberTheory.Langlands.LatticeModifications.HarnessBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Wiring

/-!
# The standard harness

Desk reading on the full atlas. Wiring is compatible with the formulas
for T used in both worlds.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt Cable

namespace Harness

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  {X : Space k} {G : GD X} {A : CommAlgCat.{0} k} [PerfectRing A p]
  {s : BankSpec} {σ : Equiv.Perm s.Wire} (h : Harness p G s σ)

lemma T_turn (x : X A) (U y : s.Bank (Laurent p A))
    (h₁ : ∀ l, (h.lane l).T x = (y l)⁻¹ * (U l * Gauge.back σ 1 (y l)))
    (D : ℕ) : h.T D x = s.turn σ D U y := by
  have e : ∀ z : s.Bank (Laurent p A),
      s.spool σ 1 z = fun l => Gauge.back σ 1 (z l) := by
    intro z; rw [BankSpec.spool, pow_one]; rfl
  have h₁ : h.T 1 x = s.turn σ 1 U y := by
    rw [h.T_one, s.turn_one, e]; exact funext h₁
  induction D with
  | zero => rw [h.T_zero, s.turn_zero]
  | succ d ih => rw [h.T_succ, s.turn_succ, ih, h₁, e]

end Harness

namespace Wall.Shape

open Profile

variable {R : Roster} (S : Shape R) (i : R.I) {A : R.Alg} [PerfectRing A R.p]

def harness : ∀ {b} (_ : (S.profile i).Desk b),
    Harness R.p (S.gd ⊤) ((S.profile i).spec b) ((S.profile i).wind R.σ b)
  | none, d => ⟨fun
    | false => S.vertexCable i d.1
    | true => (S.vertexCable i d.2).dual⟩
  | some k, d => ⟨fun _ => if d then (S.auxCable i k).dual else 1⟩

def thickness : ℕ := 3 * (S.profile i).word.length + 2

variable {b : Option (S.profile i).Aux}

lemma narrow_harness (d : (S.profile i).Desk b) :
    (S.harness i d).Narrow (S.thickness i) := by
  unfold thickness
  cases b with
  | none =>
    rintro (_|_)
    · exact (S.narrow_vertex ..).mono (by omega)
    · exact (S.narrow_vertex ..).dual.mono (by omega)
  | some k =>
    intro _
    cases d
    · exact Cable.narrow_one.mono (Nat.zero_le _)
    · exact (S.narrow_aux ..).dual.mono (by omega)

variable (D : ℕ)

lemma T_harness (d : (S.profile i).Desk b) (x : S.atlas ⊤ A) :
    (S.harness i d).T D x = S.voucher i D d x := by
  refine (S.harness i d).T_turn x _ _ ?_ D
  have main (v) : (S.vertexCable i v).T x =
      ((S.detail i x).travel (fun _ => Laurent.pu ..) v)⁻¹ *
      (S.trip x i * Gauge.back R.σ 1 ((S.detail i x).travel (fun _ => Laurent.pu ..) v)) := by
    erw [vertexCable, T_place, T_pathPass, T_originCable, mul_assoc, detail]
  cases b with
  | none =>
    rintro (_|_)
    · exact main _
    · have := congrArg Gauge.contra (main d.2)
      rw [map_mul, map_inv, map_mul] at this
      exact this
  | some k =>
    intro _
    cases d
    · change (1 : Gauge _ Unit _) = 1⁻¹ * (1 * Gauge.back 1 1 1)
      simp
    · have := congrArg Gauge.contra
        (Cable.T_place (σ := (1 : Equiv.Perm Unit)) (D := 1) 1 (S.auxPass i k) x)
      rw [mul_assoc] at this
      change _ = Gauge.contra (_ * (1 * _)) at this
      rw [map_mul, map_inv, map_mul, map_one] at this
      exact this

lemma T_place_pull_harness (d : (S.profile i).Desk b)
    {Y : Space R.k} {H : GD Y} {f : Y ⟶ S.atlas ⊤}
    (u : H.Map (S.gd ⊤) f) {a : _ → Socket R.p H _ _}
    (v : ∀ l, Pass (((S.harness i d).pull u).socket l) (a l)) (y : Y A) :
    (((S.harness i d).pull u).place v).T D y =
      (S.profile i).transcript R.σ D (S.detail i (f.app y)) d (fun l => (v l).T y) := by
  funext l
  rw [Harness.T_place, Harness.T_pull, T_harness, transcript_eq]
  rfl

variable (hσ : R.σ ^ D = 1)
variable (d : (S.profile i).Desk b) {n : ℕ} (r : ((S.profile i).spec b).shelf (Fin n))

def machine (hσ : R.σ ^ D = 1) (d : (S.profile i).Desk b)
    (r : ((S.profile i).spec b).shelf (Fin n)) :
    Cable R.p (S.gd ⊤) n Unit 1 D :=
  (S.harness i d).pack D ((S.profile i).wind_pow _ _ D hσ) r

lemma narrow_machine :
    (S.machine i D hσ d r).Narrow (D * S.thickness i) :=
  (S.narrow_harness i d).pack ..

lemma T_machine (x : S.atlas ⊤ A) :
    (S.machine i D hσ d r).T x = r.pack (S.voucher i D d x) := by
  rw [machine, Harness.T_pack, T_harness]

end Wall.Shape
end OAI.NumberTheory.Langlands.LatticeModifications
